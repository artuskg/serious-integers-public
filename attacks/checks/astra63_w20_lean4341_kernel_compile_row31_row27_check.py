#!/usr/bin/env python3
"""Offline custody and receipt check for two conditional Lean reductions.

The Lean driver, original invocation script and kernel logs are embedded below.
Run with --bundles to check local raw captures as well. No network or cloud use.
Evidence integrity and kernel execution are separate operations.
"""
from __future__ import annotations

import argparse
import copy
from datetime import datetime
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tarfile

ROOT = Path(__file__).resolve().parents[2]
BASE = "7b75f51d37e1c7ebe15d09214b350894b2ca0278"
TREE = "8c3d5478ea29beb686fda26c93088e09b2f1e045"
UPSTREAM = "0a7d702ba75db81ba09de7600adeefcd637588c1"
LEAN_TREE = "3c4f656aec8dc5163e2d477d5c5267c50b92ab56"
MATHLIB = "d13f23b723b8a846827a245b89c10fc7d3f11612"
TOOLCHAIN = "5045d0056413266e57c625dcd7c365b10e377c52"
MANIFEST = "723d8d1e0fd8e11188454b8f9a281cf1aa343f9ca77464a35a37fc259e568b92"
TAR = "attacks/wave-15r/statements_only.tar"
TAR_SHA = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"
REPORT = "attacks/wave-20/astra63_w20_lean4341_kernel_compile_row31_row27.md"
CHECK = "attacks/checks/astra63_w20_lean4341_kernel_compile_row31_row27_check.py"
CARD = "wiki/inbox/20261213-093000_astra63-w20_lean4341-kernel-row31-row27_3127.md"
BUNDLES = ".lean-receipts/si-lean-3127-20261213"
ROWS = {
    "31": ("SkolemPositivity", "EffectiveVojta.SolverTheorems",
           "EffectiveVojta.Solvers.solve_correct", 12595, 163, 143303,
           "f8d14f45590a7df609a5cf977a224e237fbb79cee2c292f8e3a43e6eb7b24efd",
           "83ebc33c4a2a6598ad5d8916744f2b5ed4eee48deee31727e017311026c0d724"),
    "27": ("PolynomialValues", "Vojta.Main", "Vojta.truncated_height_inequality",
           12012, 134, 140441,
           "5ecdc1c2fb8f864b1da906ebafd31ea462056efcd0ffbfa7782cb14ae7428ea1",
           "bfaa2de52bc501fda17901f66b18f79be02a9bbd4567cc76bd34327634ca97ce"),
}
CLAUSES = {"classFormExists": "ClassFormExists", "classFormCount": "ClassFormCount",
           "simpleList": "simpleListDominant"}
SUFFIX = "_private.Mathlib.RingTheory.Spectrum.Prime.ChevalleyComplexity.0.ChevalleyThm.PolynomialC.statement"
AXIOMS = "[propext, Classical.choice, Quot.sound]"
STEPS = ("compile", "check", "recheck", "fresh")
FORBIDDEN = re.compile(
    r"\b(?:sorry|sorryAx|admit|axiom|axioms?\s+\w+\s*:|native_decide|unsafe|opaque|"
    r"implemented_by|ofReduceBool|ofReduceNat|trustCompiler|run_tac|run_cmd)\b|"
    r"(?:PolynomialValues|SkolemPositivity)\.statement\b")
DRIVER = r'''import Lean
import Lean.Replay
open Lean
def mustFind (env : Environment) (n : Name) : IO ConstantInfo := do
  let some ci := env.toKernelEnv.find? n | throw <| IO.userError s!"missing {n}"
  return ci
def zeroType (ci : ConstantInfo) : Expr :=
  ci.type.instantiateLevelParams ci.levelParams (ci.levelParams.map fun _ => .zero)
def main (args : List String) : IO Unit := do
  let mod :: mode :: ns :: others := args | throw <| IO.userError "args"
  let roots := (ns.splitOn ",").map String.toName
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := mod.toName}] {} 0 (loadExts := mode == "attr") (level := .private)
  IO.println s!"module={mod} imports={env.header.moduleNames.size} mode={mode}"
  let some root := roots.head? | throw <| IO.userError "empty roots"
  let c ← mustFind env root
  let [target, trusted] := others | throw <| IO.userError "target and import required"
  let t ← mustFind env target.toName
  let eq ← match Kernel.isDefEq env {} (zeroType c) (zeroType t) with
    | .ok b => pure b
    | .error _ => throw <| IO.userError "type comparison"
  IO.println s!"defeq {root} {target} {eq}"
  let mut body := zeroType c
  let mut hypotheses := 0
  while body.isForall do
    body := body.bindingBody!
    hypotheses := hypotheses + 1
  if body.hasLooseBVars then throw <| IO.userError "open conclusion"
  match Kernel.isDefEq env {} body (zeroType t) with
  | .ok b => IO.println s!"conclusion {root} after {hypotheses} hypotheses {target} {b}"
  | .error _ => throw <| IO.userError "conclusion comparison"
  for n in roots do
    let ci ← mustFind env n
    unless ci matches .thmInfo _ do throw <| IO.userError s!"not theorem {n}"
  if root == `Row31.fromTrusted then
    for (n,d) in [(`Row31.classFormExists, `SkolemPositivity.Arithmetic.Roth.Positivity.ClassFormExists),
                  (`Row31.classFormCount, `SkolemPositivity.Arithmetic.Roth.Positivity.ClassFormCount),
                  (`Row31.simpleList, `SkolemPositivity.Arithmetic.Roth.Positivity.simpleListDominant)] do
      let a ← mustFind env n
      let _ ← mustFind env d
      match Kernel.isDefEq env {} (zeroType a) (mkConst d) with
      | .ok b => IO.println s!"defeq {n} {d} {b}"
      | .error _ => throw <| IO.userError "clause comparison"
  let mut todo := roots
  let mut seen : Std.HashMap Name ConstantInfo := {}
  let mut violations := 0
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    let ci ← mustFind env n
    seen := seen.insert n ci
    if let .axiomInfo _ := ci then
      IO.println s!"axiom {n}"
      unless [`propext, `Classical.choice, `Quot.sound].contains n do violations := violations + 1
    if n.toString.endsWith ".statement" then IO.println s!"suffix {n}"
    if ci.isUnsafe || ci.isPartial || n == `sorryAx || n == `Lean.ofReduceBool || n == `Lean.trustCompiler || n == `Lean.ofReduceNat || (n.toString.endsWith ".statement" && !roots.contains n && n.toString != "_private.Mathlib.RingTheory.Spectrum.Prime.ChevalleyComplexity.0.ChevalleyThm.PolynomialC.statement") then
      IO.println s!"review {n} unsafe={ci.isUnsafe} partial={ci.isPartial}"
      violations := violations + 1
    if mode == "attr" then
      if let some alt := Compiler.getImplementedBy? env n then IO.println s!"implemented_by {n} {alt}"
    for dep in ci.getUsedConstantsAsSet do
      if !seen.contains dep then todo := dep :: todo
    if let .inductInfo ind := ci then todo := ind.all ++ todo
  IO.println s!"closure {seen.size} flagged {violations}"
  unless seen.contains trusted.toName && !(seen.contains target.toName) do
    throw <| IO.userError "unexpected boundary"
  IO.println s!"reachable {trusted} true archiveProof false"
  (← IO.getStdout).flush
  if violations != 0 then throw <| IO.userError "review required"
  if mode == "fresh" then
    let rebuilt ← (← mkEmptyEnvironment).toKernelEnv.replay seen
    for n in roots do
      unless (rebuilt.find? n).isSome do throw <| IO.userError s!"not replayed {n}"
    IO.println "fresh kernel replay passed"
  if mode == "recheck" then
    let rootName := roots.head!
    let some idx := env.getModuleIdxFor? rootName | throw <| IO.userError "no origin"
    let origin := env.header.moduleNames[idx.toNat]!
    let md := env.header.moduleData[idx.toNat]!
    let mut localDecls : Std.HashMap Name ConstantInfo := {}
    for n in md.constNames, ci in md.constants do localDecls := localDecls.insert n ci
    let prior ← importModules md.imports {} 0 (loadExts := false) (level := .private)
    for n in roots do
      unless localDecls.contains n && (prior.toKernelEnv.find? n).isNone do
        throw <| IO.userError s!"unexpected declaration origin {n}"
    let rebuilt ← prior.toKernelEnv.replay localDecls
    for n in roots do
      unless (rebuilt.find? n).isSome do throw <| IO.userError s!"missing after replay {n}"
    IO.println s!"target kernel replay passed {origin} {localDecls.size}"

'''
RUNNER = r'''#!/bin/bash
set -eu
source ../env.sh
mod=$1
case "$mod" in
  *Row31) t=SkolemPositivity.statement; dep=OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct; row=Row31 ;;
  *Row27) t=PolynomialValues.statement; dep=OAI.NumberTheory.Vojta.truncated_height_inequality; row=Row27 ;;
  *) exit 64 ;;
esac
roots=$row.fromTrusted
for n in $(awk '/^#print axioms Row/ { print $3 }' "$mod.lean"); do
  if [ "$n" != "$row.fromTrusted" ]; then roots=$roots,$n; fi
done
runrecord(){
  label=$1; shift
  printf '%s\n' "$*" > "$label.cmd"
  date -u +%FT%TZ > "$label.start"
  status=0
  "$@" > "$label.log" 2>&1 || status=$?
  date -u +%FT%TZ > "$label.stop"
  printf '%s\n' "$status" > "$label.exit"
  return "$status"
}
runrecord compile lean -DwarningAsError=true -o "$mod.olean" "$mod.lean"
sha256sum *.lean *.olean verify.sh > digest.txt
runrecord fresh lean -j2 --run AuditV5.lean "$mod" fresh "$roots" "$t" "$dep" &
a=$!
runrecord check leanchecker -v "$mod" &
b=$!
runrecord recheck lean -j2 --run AuditV5.lean "$mod" recheck "$roots" "$t" "$dep" &
c=$!
status=0
wait "$a" || status=1
wait "$b" || status=1
wait "$c" || status=1
echo "$status" > total.exit
date -u +%FT%TZ
'''
OBS = json.loads(r'''{
  "build": "lake build OAI.NumberTheory.Vojta.Main OAI.NumberTheory.EffectiveVojta.SolverTheorems",
  "bundles": {
    "compiled-deps.tar.gz": "a2e8c2197197a3e6bea0b7f7a1a87ec7f04a7a14c02a4b5409d23724854d6b4f",
    "results.tar.gz": "3a9bdd975c34768cc40e05a37757160be0790460b201a249338950842dceb209"
  },
  "exits": {
    "arch": 0,
    "cache": 0,
    "vojta": 0
  },
  "logs": {
    "arch.exit": "9a271f2a916b0b6ee6cecb2426f0b3206ef074578be55d9bc94f6f3fe3ab86aa",
    "arch.log": "97904405c5deeb10f29883437ccf7ec7caa040b90b081475c572efb2468a5d4e",
    "cache.exit": "9a271f2a916b0b6ee6cecb2426f0b3206ef074578be55d9bc94f6f3fe3ab86aa",
    "cache.log": "a4053e636f3ff4a564a6b8fd7775d7aea1f69442a98b5d77deab4b5a2d893533",
    "compiled-sources.sha256": "4245274f1529bc80219a5dcbfb18257993bd6eb2870cf13f60271de5c6b2ba9f",
    "oai.sha256": "d434b8f6b8710bdfc4fe6932651e5dd285cf02b79df83edad488021c2ef74afc",
    "pin.json": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
    "pin2.json": "14aee6b5af9883dfefaba3c0f06bb56c69b1e8d26560e20c8a8ab4a0ea859254",
    "prepare.log": "12e225ce5019638ae2e951d1f510de0827bc15bf67d9b0a28bceb3eb690e1d17",
    "source-audit.json": "9592db367b8d53f921cc35b41b680eee1a43c39588a1204287868af432e23165",
    "toolchain.log": "c3c88b24e45d568d425a446e18eb218458fd797fbecb9dfe8dd123b5f3dd8bba",
    "vojta.exit": "9a271f2a916b0b6ee6cecb2426f0b3206ef074578be55d9bc94f6f3fe3ab86aa",
    "vojta.log": "78ee46ddd51e67cc9ed2f2e1f2f9ecf4381f2ffc5a48d2ec9fb876858dbd29e4"
  },
  "members": {
    "statements_only/statements_only/AbcInequalityFields.lean": "6a7762e74cba930f011831e75bb0176ffcc625e4c64b9029047aaa6ad92db4c9",
    "statements_only/statements_only/AbcInequalityRationals.lean": "3272d992967acfe7799c9d401e6b77ae1fe6ff5dc43827cfd61ddfb9d7e8f1af",
    "statements_only/statements_only/AbcInequalityRelative.lean": "1f5db0c4b60c98dcf3234e2df9cbca36893712fb734c7824cb16da05e023b185",
    "statements_only/statements_only/ArtinHolomorphy.lean": "0f3662f92a496ac5a3160d0ab792dd4fe074c522c1ee615af0efd84c99349e84",
    "statements_only/statements_only/BogomolovMiyaokaYau.lean": "260297afd961e25a20b88d8ee1854883ba8a14603b644ff5f20339c8d7ba1f70",
    "statements_only/statements_only/BombieriLangConjecture.lean": "9ce019f156c1238c39ead5dfc1f3d694288314fb43ce786f49dcdb7d1b4f16be",
    "statements_only/statements_only/BombieriLangHeights.lean": "4d776d2ffe2acb5f7814491a84ed637f51b184c8d282365ca35504c0d821d61d",
    "statements_only/statements_only/BombieriLangHypersurface.lean": "656d1e474e1d75ad4d2750290beeb145f9e67e87819948add4e20e280a4d5e2b",
    "statements_only/statements_only/ClassGroupsAndFields.lean": "f9639ab93cd0eabaa42d1cdc0296d9b809e9c266a888864785048431947370af",
    "statements_only/statements_only/DedekindConjecture.lean": "80db17aecf9496427e1672ecf6c01e87902702bce0fa041bde4010b33d59dfd4",
    "statements_only/statements_only/EffectiveFaltings.lean": "ae802dc4960fcbc48abc505a0fdb9defbc25b37186034dfa04fb6fdc0ddf3d5e",
    "statements_only/statements_only/EffectiveFaltingsCosets.lean": "51fd4eed0ad55569f90d76bbef394f6541ec0a6194cb39dc4c743f999685a3cb",
    "statements_only/statements_only/EffectiveMordell.lean": "ce2d991133cb7bb241af7d03752acc94153e3a9bbf44dcb7d242ba00b6bf226a",
    "statements_only/statements_only/EffectiveMordellSharp.lean": "4f9466274fd650396006e1d18a877d755c09e73ea7d721bc511311e0a1590566",
    "statements_only/statements_only/EffectiveRidout.lean": "ce500f6345c95ab8eecc511ab8f7e1187b9ef841be0f943d21fb9b71f4e27a2d",
    "statements_only/statements_only/EffectiveRoth.lean": "c7f5da17aac794d893f722db38bf2534de79d57581eecdd2e53d6f3cf576f548",
    "statements_only/statements_only/EffectiveShafarevich.lean": "6db94726324e3b09d3a19411c5a3735c53e7ee6b5bfbd566e4d5012b16be32dd",
    "statements_only/statements_only/EffectiveSubspace.lean": "6d271723b79148490511871b0ed17a80e140cb0d3eb852500be2bca2546fc6a7",
    "statements_only/statements_only/ErdosSzemeredi.lean": "2d5088decf56c641885be63a178bd882cf7690d654696a39921437ce50d12384",
    "statements_only/statements_only/ExtendedRiemannHypothesis.lean": "babfb014ca22748a77c0146d93eb6f8bcc41b66f978052f0078a31bb8d8c477f",
    "statements_only/statements_only/FourTermEquation.lean": "d3f2dd28ba65e089b505f5f7b7d706464e4b41dcfa8828cb2b170cd33820ca2e",
    "statements_only/statements_only/FueterPolyaConjecture.lean": "6263827cc42b657f75d30de92c543551b585b21736f2eed80823429467f42a92",
    "statements_only/statements_only/FueterPolyaExplicit.lean": "86a32ddbafe5c734f6c135d3c512ee8f8b90f5101b6bbc52ee867118e7df6849",
    "statements_only/statements_only/HeightConjecture.lean": "0ae41a03687473843492c08245cd240257787bbc67f46e0eead8e643570f56a1",
    "statements_only/statements_only/LangSilvermanConjecture.lean": "2a090093480305844551f3e1e4eaef0bc8774b6fcbaf63c3359d900ed2c4abf1",
    "statements_only/statements_only/MordellPlaneCurves.lean": "c13055d5ae5ec9e3734edc6b80d12c4aab876976b381642a136bb65ffc3b9b47",
    "statements_only/statements_only/PolynomialValues.lean": "d354dfbd3fbecd32f074da5291bb9b642f463c50a55f3ad24ce0c7504d61107a",
    "statements_only/statements_only/SerreUniformityQuestion.lean": "3b3654d52d7d8096451c355c56aec2aa982cf050ce5f8dd8384aad0d6473f8cc",
    "statements_only/statements_only/ShafarevichVarieties.lean": "a753bc1bb1db405210164e92c3853bb2bdc9b36cba8c22ea7befaa2a34f4ca43",
    "statements_only/statements_only/SharpMordellConjecture.lean": "2b81a4347503fd0e9083b6356b85c414acc34b54995a08212b87ced7f29d9283",
    "statements_only/statements_only/SkolemPositivity.lean": "f161819761171e2896a388ac30e9165dc46c8e72fcbc70c5ffc856c143c32fe7",
    "statements_only/statements_only/SkolemProblem.lean": "5f819c7d08826e7ef3391ecaaf0547d56b1f05c4b093e170213f497bba86a19b",
    "statements_only/statements_only/SzpiroConjecture.lean": "5b263260bd27c4c5df723b5ad31f7bdfaf741e150e8454b59d168a8b76e0c77d",
    "statements_only/statements_only/SzpiroConjectureSharp.lean": "b70a5b2689a0cc40611d3385f46158032b4e5c8c126905b7c6dcf4f3c2863bd9",
    "statements_only/statements_only/TorsionConjecture.lean": "0fe297372b47e1874fa39ea69fc89ba00b86e05dd263e9aecac934272276f353",
    "statements_only/statements_only/UniformBombieriLang.lean": "67d4daeeba9253703487c9841615dcdecb04a47f4baf911fb9728593e371ede4",
    "statements_only/statements_only/UniformMordellCount.lean": "9bc7b753e1190f9dcc3cfccf39de4b6b8d20393c76bd3db34edeb5b2646d1166",
    "statements_only/statements_only/UniformMordellCountSharp.lean": "1db181196e4639ca695b149fec110603ae04a3df9f9116caba7b37e355166a19",
    "statements_only/statements_only/VojtaConjecture.lean": "85338fc1fa5666d25dfffaa21159c13a87d9a3db852a3f4a45e1ea6f7d69fcfd",
    "statements_only/statements_only/ZilberPinkConjecture.lean": "5f195ecbe9696f46b7e5f3d3a29296116d61c6ecaa4e0591ff724a464e274749",
    "statements_only/statements_only/ZilberPinkHeights.lean": "0afd981ec05554a46e72ee968bbe6fb37c12c1820c3668d79bf3634ffbb1bf66"
  },
  "pin": {
    "binaries": {
      "lake": "6f53827dab18010d6c690d14c8401cacabc1db958edb3552a877ed4cf1dd995d",
      "lean": "e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550",
      "leanchecker": "ccef1bfe9bfeecea65137d94a69033c1a89f360711f50fa3178e7ba3e696fcbe"
    },
    "built": {
      "EffectiveVojta/SolverTheorems": "696de8f68b7b3987a8640f8ec56de723090de50d1e49915f681b3d05874b4026",
      "Vojta/Main": "b93b9a10be21c835ecec2d916f542f9ea52a159692819ede0b39a238ec4234a0"
    },
    "count": 1566,
    "extra": [],
    "files": {
      "ComparatorChallenges/EffectiveVojta.json": "0f5f92b3d1c499f3b9526f224f9a1c94edc8b1147d54b1c8bb13646e9763e4f4",
      "ComparatorChallenges/EffectiveVojta.lean": "f3c3a370e897939a1dae4b1e94a5bf1e8880697d7e157c881eea801aa4ced60e",
      "ComparatorChallenges/TruncatedVojta.json": "73e557e0d4a07235ff04b48c1639108a8b93066cc15ebccb4f115a2d338e943a",
      "ComparatorChallenges/TruncatedVojta.lean": "40579f10fd952a2a24a3642dadcc10ccbeac8b6eb8e855a7f70341d2960b770b",
      "OAI/NumberTheory/EffectiveVojta/SolverTheorems.lean": "cabe0dec029782e45f1692036f313fb00fe6a5125a5968f0baf5385281a377b1",
      "OAI/NumberTheory/Vojta/Main.lean": "0b3d3687dddf4c5d506763cf2104154dab01bd68b9ef8382e338bb24972bccaa",
      "lake-manifest.json": "b0848e3682e0e50761a717d4ea92a40321db8d695a22d3790b3e8b8b13814168",
      "lakefile.lean": "ee45fe3b2f1ecf8fbdb0513b00fc6ed9195a612db9327cd76fc9b792de63190f",
      "lean-toolchain": "d5edba4e4b8faad9c1baeadb265716d20d03be4d1a2647dc5e35b0c0325bea7b"
    },
    "head": "0a7d702ba75db81ba09de7600adeefcd637588c1",
    "packages": {
      "AINTLIB": "160e446617a2168c34c95bbe7a76c4105b392434",
      "AbsorptionCutoff": "41c45c6d72e979419e46224bb7b4be5cee31f2b5",
      "BibtexQuery": "4d8616fd4870d0a3453d845770833eac7951fe1c",
      "ClassFieldTheory": "2eb22d6485af45f29c5219de6c49f196a61c4f49",
      "Cli": "e92c9f15fdfacc8536f31cfb3b7ad26c3c8cd204",
      "HexArith": "28ee623fae982665bc46301eaa50057c1ead224a",
      "HexBareiss": "fea7d537c14531b3a699530f5c7776f69f0ed9a9",
      "HexBareissMathlib": "cd1d120172a3476fdb43c4baf0d4e490a57d913a",
      "HexBasic": "38d0794d2a3dae4ca080b40e0694d212cc357f33",
      "HexDeterminant": "dedc6f2f05b28ebeb66bb74c6d50f8975a67fa2e",
      "HexDeterminantMathlib": "001818150bfeffc8699696e5ae8733723959292b",
      "HexGramSchmidt": "b429e7229f1af397373da1da5ad1b06c8f9a8287",
      "HexGramSchmidtMathlib": "c5c8f0561e94b06af7a05e2938ecdc07bc02d325",
      "HexLLL": "5676b60afa8401aea99c77091e94152d07e9c222",
      "HexLLLMathlib": "761108380d7bdae23181785d52703b4883388da1",
      "HexMatrix": "3ce0f3dcaf3b51a23af13aa15f8524f387aa015f",
      "HexMatrixMathlib": "60118ab8450fe128d4eb496ed27a83421081814a",
      "HexRowReduce": "e0457cf4a48eecc7c78922cef6f5f8616f0e9a42",
      "HexRowReduceMathlib": "22934275fd44d164042a961a7c181391eca57310",
      "LeanArchitect": "468e8f58fb4ad6e6ad672a08da6d0d0531e95a97",
      "LeanSearchClient": "ddf04cf3949fa556442341e87d47f9f6e6074707",
      "MD4Lean": "31907cc18f48a95384f99cee5582c00fb39e0f67",
      "PrimeCert": "0803c2f6bd289c09704c7d352bb8fcf770cbb9b2",
      "PrimeNumberTheoremAnd": "c39a751132c88b6e8080b74c74023fd95b3d8be0",
      "Qq": "6a489d9af5d0c47e5b259e2e8bcdfc1811b5a259",
      "SphereEversion": "9c53f91e2a281199163ecea04dc4976cb79e2076",
      "StrongPNT": "2f5835c322314f55f1026ec2f139d704b7c45c69",
      "TauCeti": "3bed7e37f3c504a99e8c07e9f309540812a7aa90",
      "UnicodeBasic": "0e569d08b6443ce0908d356884c765397253e2f0",
      "Zeta3Irrational": "e8785315a01c8fbcddaa0fc03b3c8b29a61bc1f1",
      "aesop": "355695d523e41d0554926416cba2a2b3544fbbc9",
      "batteries": "f2effa3d803fda822b1f97b806c47cf2adfbcbc2",
      "belyi": "9ce4d3f793d3bc831f2fc7214b7dbad90ea012d8",
      "carleson": "306ae5b29300771aece1aa39f0a939183cc59486",
      "checkdecls": "3d425859e73fcfbef85b9638c2a91708ef4a22d4",
      "complexitylib": "242879e6913ca3b29005f7c48536896983d2ad2f",
      "cslib": "254e30e6d4299c51323aaeaf5f51a4763b375d4a",
      "genl": "ea2846c877d1e16d8f0b911a5fed07f5ee69eaaf",
      "gromov": "8db79f13cf211b570e3116301d91379fbc01cf3e",
      "heights": "721496ca4c158e511d25d8ccf6bfe8503eda73c1",
      "importGraph": "e928b72544873815af278d38681b31c0293588e3",
      "iut": "d9465c111ec4073709f67e9fccec7e3eb374a816",
      "leancert": "7f91b6eb3567437f6cfac03ed279706603ee22f4",
      "leansqlite": "f9cdb9eacb5c8b8ecc02ee9fd9e568d7d28c1416",
      "lemmata": "a2dd430f283febd755a6ee6932d0b0fdabfb330c",
      "mathlib": "d13f23b723b8a846827a245b89c10fc7d3f11612",
      "oka": "75dcdc3faadd10b986afb9283e89902bcdddecd4",
      "pi1": "ca7def953193f861a462aa0831eec8f0a31ff69f",
      "plausible": "118aa17ee84656b8bd727fef7c458ee8c833385c",
      "proofwidgets": "106ff4fafc74ef4ac99d81dbf3ab399118f497a5",
      "\u00abdoc-gen4\u00bb": "953c8992d174b4e56955e01e101d46668c68f2bb",
      "\u00abelliptic-curves\u00bb": "bebec3fc9f2602e81c83e5236789572a541c85fb",
      "\u00abfixed-point-theorems\u00bb": "770940ddf9878cf61952ed53d910b92bca841838",
      "\u00abformal-schemes\u00bb": "51aa935079537bf4dc580751a6e70727fb23ca93",
      "\u00aborbicurve-cores\u00bb": "61616dcd77fbe45c083a8ebfa7cc80728f86e841",
      "\u00abrellich-kondrachov\u00bb": "70f85d4c1bf99c6e7d61e8be4daa6f3664d08d23",
      "\u00abschoenflies-lean\u00bb": "05a43d29cde026618777db3d4e4316204ccca237",
      "\u00abtate-curves-theta\u00bb": "ca6c2279d3cea0690cdb01328e727118d5485d68",
      "\u00abtempered-fundamental-groups\u00bb": "2006651f52b70ea2fe3388238c7d9db14d21748f"
    },
    "sources": "d434b8f6b8710bdfc4fe6932651e5dd285cf02b79df83edad488021c2ef74afc",
    "tree": "3c4f656aec8dc5163e2d477d5c5267c50b92ab56",
    "versions": {
      "lake": "Lake version 5.0.0-src+5045d00 (Lean version 4.34.1)",
      "lean": "Lean (version 4.34.1, x86_64-unknown-linux-gnu, commit 5045d0056413266e57c625dcd7c365b10e377c52, Release)"
    }
  },
  "rows": {
    "27": {
      "check": {
        "cmd": "leanchecker -v DirectArrow_Tier1_PolynomialValues_Row27",
        "exit": 0,
        "log": "replaying DirectArrow_Tier1_PolynomialValues_Row27\n",
        "sha256": "e598afe84464fdee21550cd4f6b1c862f6cb5f201682afb6acaaab06e72a36e4",
        "start": "2026-12-13T03:07:50Z",
        "stop": "2026-12-13T03:08:08Z"
      },
      "compile": {
        "cmd": "lean -DwarningAsError=true -o DirectArrow_Tier1_PolynomialValues_Row27.olean DirectArrow_Tier1_PolynomialValues_Row27.lean",
        "exit": 0,
        "log": "'Row27.rays_proved' depends on axioms: [propext, Classical.choice, Quot.sound]\n'Row27.affine_proved' depends on axioms: [propext, Classical.choice, Quot.sound]\n'Row27.excludeLow_proved' depends on axioms: [propext, Classical.choice, Quot.sound]\n'Row27.reindexSlope' depends on axioms: [propext, Classical.choice, Quot.sound]\n'Row27.fewOfNonnegative' depends on axioms: [propext, Classical.choice, Quot.sound]\n'Row27.fromTrusted' depends on axioms: [propext, Classical.choice, Quot.sound]\n'OAI.NumberTheory.Vojta.truncated_height_inequality' depends on axioms: [propext, Classical.choice, Quot.sound]\n'Row27.rational_on_cone' depends on axioms: [propext, Classical.choice, Quot.sound]\n'Row27.integer_on_lattice' depends on axioms: [propext, Classical.choice, Quot.sound]\n'Row27.single_parameter_few' depends on axioms: [propext, Classical.choice, Quot.sound]\n'Row27.far_iff' depends on axioms: [propext, Classical.choice, Quot.sound]\n'Row27.far_of_small_witnesses' depends on axioms: [propext, Classical.choice, Quot.sound]\n'Row27.missing_natural' depends on axioms: [propext, Classical.choice, Quot.sound]\n'Row27.determinant_zero' depends on axioms: [propext, Classical.choice, Quot.sound]\n'Row27.triangle_count' depends on axioms: [propext, Classical.choice, Quot.sound]\n'Row27.packing_density' depends on axioms: [propext, Classical.choice, Quot.sound]\n'Row27.quadraticSlope_proved' depends on axioms: [propext, Classical.choice, Quot.sound]\n'Row27.no_section' depends on axioms: [propext, Classical.choice, Quot.sound]\n'Row27.transfer_landau' depends on axioms: [propext, Classical.choice, Quot.sound]\n'Row27.high_of_descent' depends on axioms: [propext, Classical.choice, Quot.sound]\n'Row27.exists_nontrivial_satisfier' depends on axioms: [propext, Classical.choice, Quot.sound]\n'Row27.exists_counterexample_without_key_hyp' depends on axioms: [propext, Classical.choice, Quot.sound]\n",
        "sha256": "9bbb22c7ca7f5ff780ca101b4a6877556b0401d6a0513158215654304c06b285",
        "start": "2026-12-13T03:07:38Z",
        "stop": "2026-12-13T03:07:50Z"
      },
      "fresh": {
        "cmd": "lean -j2 --run AuditV5.lean DirectArrow_Tier1_PolynomialValues_Row27 fresh Row27.fromTrusted,Row27.rays_proved,Row27.affine_proved,Row27.excludeLow_proved,Row27.reindexSlope,Row27.fewOfNonnegative,Row27.rational_on_cone,Row27.integer_on_lattice,Row27.single_parameter_few,Row27.far_iff,Row27.far_of_small_witnesses,Row27.missing_natural,Row27.determinant_zero,Row27.triangle_count,Row27.packing_density,Row27.quadraticSlope_proved,Row27.no_section,Row27.transfer_landau,Row27.high_of_descent,Row27.exists_nontrivial_satisfier,Row27.exists_counterexample_without_key_hyp PolynomialValues.statement OAI.NumberTheory.Vojta.truncated_height_inequality",
        "exit": 0,
        "log": "module=DirectArrow_Tier1_PolynomialValues_Row27 imports=12012 mode=fresh\ndefeq Row27.fromTrusted PolynomialValues.statement false\nconclusion Row27.fromTrusted after 2 hypotheses PolynomialValues.statement true\naxiom propext\naxiom Quot.sound\naxiom Classical.choice\nsuffix _private.Mathlib.RingTheory.Spectrum.Prime.ChevalleyComplexity.0.ChevalleyThm.PolynomialC.statement\nclosure 140441 flagged 0\nreachable OAI.NumberTheory.Vojta.truncated_height_inequality true archiveProof false\nfresh kernel replay passed\n",
        "sha256": "7349d984660563d81b32c8051f04c4222d03252129cfe1336a5aca2e0ae31767",
        "start": "2026-12-13T03:07:50Z",
        "stop": "2026-12-13T03:14:36Z"
      },
      "object": "bfaa2de52bc501fda17901f66b18f79be02a9bbd4567cc76bd34327634ca97ce",
      "recheck": {
        "cmd": "lean -j2 --run AuditV5.lean DirectArrow_Tier1_PolynomialValues_Row27 recheck Row27.fromTrusted,Row27.rays_proved,Row27.affine_proved,Row27.excludeLow_proved,Row27.reindexSlope,Row27.fewOfNonnegative,Row27.rational_on_cone,Row27.integer_on_lattice,Row27.single_parameter_few,Row27.far_iff,Row27.far_of_small_witnesses,Row27.missing_natural,Row27.determinant_zero,Row27.triangle_count,Row27.packing_density,Row27.quadraticSlope_proved,Row27.no_section,Row27.transfer_landau,Row27.high_of_descent,Row27.exists_nontrivial_satisfier,Row27.exists_counterexample_without_key_hyp PolynomialValues.statement OAI.NumberTheory.Vojta.truncated_height_inequality",
        "exit": 0,
        "log": "module=DirectArrow_Tier1_PolynomialValues_Row27 imports=12012 mode=recheck\ndefeq Row27.fromTrusted PolynomialValues.statement false\nconclusion Row27.fromTrusted after 2 hypotheses PolynomialValues.statement true\naxiom propext\naxiom Quot.sound\naxiom Classical.choice\nsuffix _private.Mathlib.RingTheory.Spectrum.Prime.ChevalleyComplexity.0.ChevalleyThm.PolynomialC.statement\nclosure 140441 flagged 0\nreachable OAI.NumberTheory.Vojta.truncated_height_inequality true archiveProof false\ntarget kernel replay passed DirectArrow_Tier1_PolynomialValues_Row27 134\n",
        "sha256": "d0ffbf483919c6158be025f3f35d0fd5c0c909f778a6f0b8889f46d9bec31c07",
        "start": "2026-12-13T03:07:50Z",
        "stop": "2026-12-13T03:08:21Z"
      },
      "source": "5ecdc1c2fb8f864b1da906ebafd31ea462056efcd0ffbfa7782cb14ae7428ea1",
      "total": 0
    },
    "31": {
      "check": {
        "cmd": "leanchecker -v DirectArrow_Tier1_SkolemPositivity_Row31",
        "exit": 0,
        "log": "replaying DirectArrow_Tier1_SkolemPositivity_Row31\n",
        "sha256": "28e71fd6e25162aa6884f70ed4403b10793b3f5d408400fdf39ccdb7d4dc9d11",
        "start": "2026-12-13T02:51:45Z",
        "stop": "2026-12-13T02:52:03Z"
      },
      "compile": {
        "cmd": "lean -DwarningAsError=true -o DirectArrow_Tier1_SkolemPositivity_Row31.olean DirectArrow_Tier1_SkolemPositivity_Row31.lean",
        "exit": 0,
        "log": "'Row31.forms_proved' depends on axioms: [propext, Classical.choice, Quot.sound]\n'Row31.classFormExists' depends on axioms: [propext, Classical.choice, Quot.sound]\n'Row31.classFormCount' depends on axioms: [propext, Classical.choice, Quot.sound]\n'Row31.simpleList' depends on axioms: [propext, Classical.choice, Quot.sound]\n'Row31.fromTrusted' depends on axioms: [propext, Classical.choice, Quot.sound]\n'OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct' depends on axioms: [propext, Classical.choice, Quot.sound]\n'Row31.dominant_real' depends on axioms: [propext, Classical.choice, Quot.sound]\n'Row31.negative_returns' depends on axioms: [propext, Classical.choice, Quot.sound]\n'Row31.oscillating_negative' depends on axioms: [propext, Classical.choice, Quot.sound]\n",
        "sha256": "4ce5889d464d12c4ecef2208bde37b3bd6ba17e039a27aefeddb8b76a3bb542f",
        "start": "2026-12-13T02:51:37Z",
        "stop": "2026-12-13T02:51:45Z"
      },
      "fresh": {
        "cmd": "lean -j2 --run AuditV5.lean DirectArrow_Tier1_SkolemPositivity_Row31 fresh Row31.fromTrusted,Row31.forms_proved,Row31.classFormExists,Row31.classFormCount,Row31.simpleList,Row31.dominant_real,Row31.negative_returns,Row31.oscillating_negative SkolemPositivity.statement OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct",
        "exit": 0,
        "log": "module=DirectArrow_Tier1_SkolemPositivity_Row31 imports=12595 mode=fresh\ndefeq Row31.fromTrusted SkolemPositivity.statement false\nconclusion Row31.fromTrusted after 2 hypotheses SkolemPositivity.statement true\ndefeq Row31.classFormExists SkolemPositivity.Arithmetic.Roth.Positivity.ClassFormExists true\ndefeq Row31.classFormCount SkolemPositivity.Arithmetic.Roth.Positivity.ClassFormCount true\ndefeq Row31.simpleList SkolemPositivity.Arithmetic.Roth.Positivity.simpleListDominant true\naxiom propext\naxiom Quot.sound\naxiom Classical.choice\nsuffix _private.Mathlib.RingTheory.Spectrum.Prime.ChevalleyComplexity.0.ChevalleyThm.PolynomialC.statement\nclosure 143303 flagged 0\nreachable OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct true archiveProof false\nfresh kernel replay passed\n",
        "sha256": "370223d82c767869fe47b04b8363b7b204755641f2ae665b281f6ae0d7d95afd",
        "start": "2026-12-13T02:51:45Z",
        "stop": "2026-12-13T02:58:39Z"
      },
      "object": "83ebc33c4a2a6598ad5d8916744f2b5ed4eee48deee31727e017311026c0d724",
      "recheck": {
        "cmd": "lean -j2 --run AuditV5.lean DirectArrow_Tier1_SkolemPositivity_Row31 recheck Row31.fromTrusted,Row31.forms_proved,Row31.classFormExists,Row31.classFormCount,Row31.simpleList,Row31.dominant_real,Row31.negative_returns,Row31.oscillating_negative SkolemPositivity.statement OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct",
        "exit": 0,
        "log": "module=DirectArrow_Tier1_SkolemPositivity_Row31 imports=12595 mode=recheck\ndefeq Row31.fromTrusted SkolemPositivity.statement false\nconclusion Row31.fromTrusted after 2 hypotheses SkolemPositivity.statement true\ndefeq Row31.classFormExists SkolemPositivity.Arithmetic.Roth.Positivity.ClassFormExists true\ndefeq Row31.classFormCount SkolemPositivity.Arithmetic.Roth.Positivity.ClassFormCount true\ndefeq Row31.simpleList SkolemPositivity.Arithmetic.Roth.Positivity.simpleListDominant true\naxiom propext\naxiom Quot.sound\naxiom Classical.choice\nsuffix _private.Mathlib.RingTheory.Spectrum.Prime.ChevalleyComplexity.0.ChevalleyThm.PolynomialC.statement\nclosure 143303 flagged 0\nreachable OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct true archiveProof false\ntarget kernel replay passed DirectArrow_Tier1_SkolemPositivity_Row31 163\n",
        "sha256": "f679a2b2687d3d27e049e5c42ce27ad31a11eab146bab8cebc451d3d5cc77583",
        "start": "2026-12-13T02:51:45Z",
        "stop": "2026-12-13T02:52:17Z"
      },
      "source": "f8d14f45590a7df609a5cf977a224e237fbb79cee2c292f8e3a43e6eb7b24efd",
      "total": 0
    }
  },
  "sources": "4245274f1529bc80219a5dcbfb18257993bd6eb2870cf13f60271de5c6b2ba9f",
  "spot": {
    "az": "us-west-2c",
    "delete_on_termination": true,
    "encrypted": true,
    "id_sha256": "dce289f0ce7aa7a3c7b00170af053cc56b6aa6dd016929b0abab389061a2abe2",
    "launch": "2026-12-13T02:25:30+00:00",
    "lifecycle": "spot",
    "mappings": [],
    "reason": "Client.UserInitiatedShutdown",
    "receipt": "ff86e4d1da61ebe33a8c0c62de28104b227d14cfa313de6f09abdf61d419a230",
    "requested": "2026-12-13T03:15:08Z",
    "root_volumes_after": [],
    "size_gib": 180,
    "state": "terminated",
    "transition": "shutting-down",
    "type": "r6i.8xlarge",
    "verified": "2026-12-13T03:16:00Z"
  }
}''')
OBS_SHA = "ef9697ce64ec59aab43d432bd6d1328583abca7147cdebd18b6ca6c854a37b00"
DOC_PINS = {"inbox": "02eb8d5a817a463b8c84795835707d2a7e716a9bf1d3d1798d7f7e9c4a917c24", "report": "acb62caad36f70426b9844c2da6494911a289df69ba37478423f8378e0a6f883"}


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def canonical(obj):
    return json.dumps(obj, ensure_ascii=True, sort_keys=True, separators=(",", ":")).encode()


def git(root, *args):
    return subprocess.check_output(["git", "--no-optional-locks", "-C", str(root), *args])


def file(root, name):
    path = root / name
    require(path.is_file() and not path.is_symlink(), "missing or redirected " + name)
    return path.read_bytes()


def members_equal(a, b, c, name):
    require(a == b == c, "member mismatch " + name)


def custody(root, obs):
    require(sha(file(root, TAR)) == TAR_SHA, "TAR digest")
    current = git(root, "rev-parse", "HEAD").decode().strip()
    for commit in (BASE, current):
        tree = git(root, "rev-parse", commit + ":statements_only/statements_only")
        require(tree.decode().strip() == TREE, "statements tree at " + commit)
    seen, total = {}, 0
    with tarfile.open(root / TAR, "r:") as tar:
        for entry in tar:
            if entry.isdir() and entry.name == "statements_only":
                continue
            require(entry.isfile() and re.fullmatch(r"statements_only/[A-Za-z0-9_]+\.lean", entry.name),
                    "unexpected TAR member " + entry.name)
            name = "statements_only/" + entry.name
            require(name not in seen, "duplicate " + name)
            data = tar.extractfile(entry).read()
            members_equal(data, file(root, name), git(root, "show", BASE + ":" + name), name)
            seen[name] = sha(data)
            total += len(data)
    actual = {p.relative_to(root).as_posix() for p in (root / "statements_only/statements_only").glob("*.lean")}
    require(len(seen) == 41 and total == 314896 and actual == set(seen) and seen == obs["members"],
            "archive inventory")
    mf = file(root, "trusted_imports/MANIFEST.json")
    require(sha(mf) == MANIFEST, "trusted manifest")
    frozen = json.loads(mf)["files"]
    for name, hx in obs["pin"]["files"].items():
        if name.startswith("ComparatorChallenges/"):
            relative = "openai_math_0a7d702b/" + name
            data = file(root, "trusted_imports/" + relative)
            require(sha(data) == hx == frozen[relative]["sha256"], "comparator " + name)
            if name.endswith(".json"):
                spec = json.loads(data)
                row = "31" if "Effective" in name else "27"
                require(spec["solution_module"] == "OAI.NumberTheory." + ROWS[row][1] and
                        "OAI.NumberTheory." + ROWS[row][2] in spec["theorem_names"] and
                        spec["permitted_axioms"] == ["propext", "Classical.choice", "Quot.sound"],
                        "frozen solution map " + row)
    return current


def check_pin(obs):
    p = obs["pin"]
    require((p["head"], p["tree"]) == (UPSTREAM, LEAN_TREE), "upstream revision")
    require(p["versions"] == {
        "lean": f"Lean (version 4.34.1, x86_64-unknown-linux-gnu, commit {TOOLCHAIN}, Release)",
        "lake": "Lake version 5.0.0-src+5045d00 (Lean version 4.34.1)"}, "versions")
    require(len(p["packages"]) == 59 and p["packages"]["mathlib"] == MATHLIB, "package resolution")
    require(p["count"] == 1566 and p["extra"] == [] and set(p["built"]) ==
            {"Vojta/Main", "EffectiveVojta/SolverTheorems"}, "build scope")
    require(obs["build"] == "lake build OAI.NumberTheory.Vojta.Main OAI.NumberTheory.EffectiveVojta.SolverTheorems",
            "build command")
    require(obs["exits"] == {"arch": 0, "cache": 0, "vojta": 0}, "prerequisite exits")
    cloud = obs["spot"]
    require((cloud["lifecycle"], cloud["type"], cloud["az"], cloud["state"], cloud["mappings"]) ==
            ("spot", "r6i.8xlarge", "us-west-2c", "terminated", []), "termination")
    require(cloud["transition"] == "shutting-down" and cloud["root_volumes_after"] == [] and
            cloud["reason"] == "Client.UserInitiatedShutdown", "recovery state")
    require(cloud["delete_on_termination"] is True and cloud["encrypted"] is True and
            cloud["size_gib"] == 180, "storage")
    require(sha(DRIVER.encode()) == "df9c32b69f97255518636d747bbceed4e78a0b1a15ee74f83e50f2cab11f5ff2",
            "audit driver")
    require(sha(RUNNER.encode()) == "0b3dcce208fadf89ecc0b60d44fa1df32731f661ceca41ab4e03ec222ec5792f",
            "invocation script")


def module(row):
    return "DirectArrow_Tier1_" + ROWS[row][0] + "_Row" + row


def check_source(row, data):
    text = data.decode()
    target, imp, dep, *_ = ROWS[row]
    require(not FORBIDDEN.search(text), "disallowed proof token " + row)
    require(re.findall(r"^import (.+)$", text, re.M) ==
            ["Mathlib", "OAI.NumberTheory." + imp, target], "imports " + row)
    require(sha(data) == ROWS[row][6], "adapter digest " + row)
    names = re.findall(r"^#print axioms (\S+)$", text, re.M)
    require(len(set(names)) == len(names) == {"31": 9, "27": 22}[row] and
            "OAI.NumberTheory." + dep in names, "print inventory " + row)
    return names


def check_row(row, names, r):
    target, _, imported, imports, count, closure, src, obj = ROWS[row]
    root = "Row" + row + ".fromTrusted"
    trusted = "OAI.NumberTheory." + imported
    theorem = target + ".statement"
    mod = module(row)
    roots = ",".join([root] + [n for n in names if n not in (root, trusted)])
    require(r["source"] == src and r["object"] == obj, "compiled artifacts " + row)
    require(r["total"] == 0, "run failed " + row)
    cmds = {"compile": f"lean -DwarningAsError=true -o {mod}.olean {mod}.lean",
            "check": f"leanchecker -v {mod}"}
    outputs = {"compile": "".join(f"'{n}' depends on axioms: {AXIOMS}\n" for n in names),
               "check": f"replaying {mod}\n"}
    for mode in ("recheck", "fresh"):
        cmds[mode] = f"lean -j2 --run AuditV5.lean {mod} {mode} {roots} {theorem} {trusted}"
        lines = [f"module={mod} imports={imports} mode={mode}", f"defeq {root} {theorem} false",
                 f"conclusion {root} after 2 hypotheses {theorem} true"]
        if row == "31":
            lines += [f"defeq Row31.{a} SkolemPositivity.Arithmetic.Roth.Positivity.{b} true"
                      for a, b in CLAUSES.items()]
        lines += ["axiom propext", "axiom Quot.sound", "axiom Classical.choice", "suffix " + SUFFIX,
                  f"closure {closure} flagged 0", f"reachable {trusted} true archiveProof false",
                  "fresh kernel replay passed" if mode == "fresh" else
                  f"target kernel replay passed {mod} {count}"]
        outputs[mode] = "\n".join(lines) + "\n"
    for step in STEPS:
        item = r[step]
        require(item["exit"] == 0 and item["cmd"] == cmds[step], "command or exit " + step + row)
        require(item["log"] == outputs[step], "transcript " + step + row)
        require(item["sha256"] == sha(item["log"].encode()), "log digest " + step + row)
        begin, end = (datetime.strptime(item[k], "%Y-%m-%dT%H:%M:%SZ") for k in ("start", "stop"))
        require(begin <= end and r["compile"]["start"] <= item["start"], "timing " + step + row)


def documents(report, inbox, checker, obs):
    files = {"report": REPORT, "verifier": CHECK, "inbox": CARD}
    raw = {"report": report, "inbox": inbox}
    seals = {"verifier": sha(checker)}
    tokens = {}
    for key, buf in raw.items():
        normalized = buf
        tokens[key] = {}
        for name, path in files.items():
            rx = rb'(?m)^    ' + name.encode() + rb': "' + re.escape(path.encode()) + rb' ([0-9a-f]{64})"$'
            entries = re.findall(rx, normalized)
            require(len(entries) == 1, "seal field " + name)
            actual = entries[0]
            tokens[key][name] = actual.decode()
            if name != "verifier":
                normalized = normalized.replace(path.encode() + b" " + actual,
                                                path.encode() + b" " + b"0"*64)
        seals[key] = sha(normalized)
        require(sha(normalized.replace(CHECK.encode() + b" " + tokens[key]["verifier"].encode(),
                                       CHECK.encode() + b" " + b"0"*64)) == DOC_PINS[key], "body " + key)
    require(tokens["report"] == seals == tokens["inbox"], "document seals")
    for row, r in obs["rows"].items():
        for step in STEPS:
            require(report.count(r[step]["log"].encode()) == 1, "report transcript " + row + step)
        require(r["source"].encode() in report and r["object"].encode() in report, "report hashes")
    require(OBS_SHA.encode() in report, "observations omitted")
    require(obs["spot"]["receipt"].encode() in report, "lifecycle digest omitted")


def check_bundles(where, obs):
    data = (where / "lifecycle.json").read_bytes()
    require(sha(data) == obs["spot"]["receipt"], "lifecycle capture")
    life = json.loads(data)
    entry, = life["terminated.json"]
    request, = life["terminate.json"]["TerminatingInstances"]
    storage, = life["storage-before.json"]
    attachment, = storage["Attachments"]
    require(sha(entry["ID"].encode()) == obs["spot"]["id_sha256"] and
            entry["ID"] == request["InstanceId"] == attachment["ID"] and
            request["CurrentState"]["Name"] == "shutting-down" and
            entry["State"] == "terminated" and entry["Disk"] == life["storage-after.json"] == [] and
            entry["Life"] == "spot" and attachment["DeleteOnTermination"], "resource binding")
    for filename, digest in obs["bundles"].items():
        p = where / filename
        require(sha(p.read_bytes()) == digest, "capture " + filename)
        with tarfile.open(p, "r:gz") as tar:
            def read(path):
                return tar.extractfile(path).read()
            if filename == "compiled-deps.tar.gz":
                require(json.loads(read("logs/pin2.json")) == obs["pin"], "pin capture")
                for path, hx in obs["pin"]["files"].items():
                    require(sha(read("math/lean/" + path)) == hx, "upstream " + path)
                sums = read("logs/compiled-sources.sha256")
                require(len(sums.splitlines()) == 10492 and sha(sums) == obs["sources"], "dependency list")
                for entry in sums.decode().splitlines():
                    hx, name = entry.split("  ", 1)
                    require(sha(read(name)) == hx, "dependency " + name)
                continue
            for name, hx in obs["logs"].items():
                require(sha(read("logs/" + name)) == hx, "build file " + name)
            require(read("logs/vojta.log").endswith(b"Build completed successfully (10489 jobs).\n"),
                    "build transcript")
            for row, r in obs["rows"].items():
                target = ROWS[row][0] + ".lean"
                require(sha(read("arc/" + target)) == obs["members"]["statements_only/statements_only/" + target],
                        "remote archive " + row)
                prefix = "seal" + row + "/"
                for ext, field in (("lean", "source"), ("olean", "object")):
                    require(sha(read(prefix + module(row) + "." + ext)) == r[field], field)
                require(read(prefix + "AuditV5.lean") == DRIVER.encode(), "driver copy")
                require(read(prefix + "verify.sh") == RUNNER.encode(), "script copy")
                for step in STEPS:
                    for field in ("log", "exit", "cmd", "start", "stop"):
                        text = read(prefix + step + "." + field).decode()
                        require(text == str(r[step][field]) + ("" if field == "log" else "\n"), "raw " + field)


def mutations(sources, names, docs):
    """Exercise the semantic checks directly, independent of the outer receipt hash."""
    labels, survivors = [], []

    def reject(label, fun, *args):
        labels.append(label)
        try:
            fun(*args)
        except ValueError:
            return
        survivors.append(label)

    for row, src in sources.items():
        for i, suffix in enumerate((
            "theorem fake : True := by sorry", "axiom fake : False", "example : True := by native_decide",
            "#check Lean.ofReduceBool", "#check Lean.trustCompiler", "#check Lean.ofReduceNat",
            "#check sorryAx", "#check " + ROWS[row][0] + ".statement", "import Other", "-- extra bytes")):
            reject(row + "-source-" + str(i), check_source, row, src + (suffix + "\n").encode())
        r = OBS["rows"][row]
        for step in STEPS:
            for field, wrong in (("exit", 1), ("cmd", r[step]["cmd"] + " Changed"),
                                 ("log", r[step]["log"][:-3])):
                x = copy.deepcopy(r)
                x[step][field] = wrong
                if field == "log":
                    x[step]["sha256"] = sha(wrong.encode())
                reject(row + "-" + step + "-" + field, check_row, row, names[row], x)
        for idx, (step, old, new) in enumerate((
            ("fresh", ".statement false", ".statement true"),
            ("fresh", "after 2 hypotheses", "after 0 hypotheses"),
            ("fresh", "flagged 0", "flagged 1"),
            ("fresh", "archiveProof false", "archiveProof true"),
            ("fresh", "fresh kernel replay passed", ""),
            ("fresh", "axiom propext", "axiom sorryAx"),
            ("recheck", f" {ROWS[row][4]}\n", " 999\n"),
            ("compile", "Quot.sound", "Lean.trustCompiler"),
            ("check", "replaying", "skipping"))):
            x = copy.deepcopy(r)
            require(old in x[step]["log"], "inactive mutation")
            x[step]["log"] = x[step]["log"].replace(old, new, 1)
            x[step]["sha256"] = sha(x[step]["log"].encode())
            reject(row + "-log-" + str(idx), check_row, row, names[row], x)
        for field in ("source", "object"):
            reject(row + "-" + field, check_row, row, names[row], dict(r, **{field: "0"*64}))
    for name in CLAUSES.values():
        r = copy.deepcopy(OBS["rows"]["31"])
        r["fresh"]["log"] = r["fresh"]["log"].replace("." + name + " true", "." + name + " false")
        r["fresh"]["sha256"] = sha(r["fresh"]["log"].encode())
        reject(name, check_row, "31", names["31"], r)
    for key, field, bad in (("pin", "head", "0"*40), ("pin", "tree", "0"*40),
                            ("spot", "state", "running"), ("spot", "lifecycle", "on-demand"),
                            ("exits", "vojta", 1), ("pin", "count", 0)):
        x = copy.deepcopy(OBS)
        x[key][field] = bad
        reject(key + field, check_pin, x)
    for i in range(3):
        values = [b"lean"] * 3
        values[i] += b"!"
        reject("member-" + str(i), members_equal, *values, "plant")
        new = list(docs)
        new[i] += b"\n"
        reject("document-" + str(i), documents, *new, OBS)
    require(not survivors, "survived " + str(survivors))
    return {"planted": len(labels), "rejected": len(labels), "survivors": len(survivors)}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--root", type=Path, default=ROOT)
    ap.add_argument("--bundles", action="store_true", help="verify local compressed evidence")
    ap.add_argument("--driver", action="store_true", help="emit AuditV5.lean")
    ap.add_argument("--runner", action="store_true", help="emit the invocation script")
    ap.add_argument("--receipts", action="store_true", help="print the archived observation JSON")
    args = ap.parse_args()
    if args.driver or args.runner:
        sys.stdout.write(DRIVER if args.driver else RUNNER)
        return
    require(sha(canonical(OBS)) == OBS_SHA, "observation digest")
    check_pin(OBS)
    if args.receipts:
        print(json.dumps(OBS, sort_keys=True, indent=2))
        return
    root = args.root.resolve()
    current = custody(root, OBS)
    sources, names = {}, {}
    for row in ROWS:
        sources[row] = file(root, "attacks/lean_direct/" + module(row) + ".lean")
        names[row] = check_source(row, sources[row])
        check_row(row, names[row], OBS["rows"][row])
    card_path = CARD if (root / CARD).exists() else CARD.replace("/inbox/", "/archive_inbox/")
    docs = (file(root, REPORT), file(root, card_path), file(root, CHECK))
    documents(*docs, OBS)
    if args.bundles:
        check_bundles(root / BUNDLES, OBS)
    print(json.dumps({"scope": "offline receipt and source verification", "base": BASE,
                      "checkout": current, "members": 41, "tar_sha256": TAR_SHA,
                      "observations_sha256": OBS_SHA, "raw_captures_checked": args.bundles,
                      "rows": {row: {"module": module(row), "declarations": p[4], "closure": p[5],
                                     "axiom_queries": len(names[row]), "leanchecker_exit": 0,
                                     "fresh_exit": 0, "whole_defeq": False, "hypotheses": 2}
                               for row, p in ROWS.items()},
                      "direct_clauses_31": list(CLAUSES.values()), "whole_files_added": 0,
                      "spot": OBS["spot"]["state"], "mutations": mutations(sources, names, docs)},
                     indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
