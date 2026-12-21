import R09Strip72Freeze
import R09Strip72
import R09Strip72Apply
set_option maxHeartbeats 4000000
namespace R09Strip72

/-- Test the strongest interface with equality at the actual supremum. -/
theorem atSup (μ r θ t : ℝ) (p : Strip μ r) (q : Rect μ θ t) :
    B μ r θ t = Epl μ r ↔ θ = theta0 r ∧ t = 0 := by
  obtain ⟨_, _, u, g, _, _⟩ := complete μ r p
  have h : Epl μ r = B μ r (theta0 r) 0 := g.csSup_eq
  rw [h]
  exact (u θ t q).2

end R09Strip72

open Real Set R09Strip72
#check (@R09Strip72.consumer : ∀ (_h : Target) (μ r : ℝ) (_p : Strip μ r), IsGreatest (values μ r) (B μ r (theta0 r) 0) ∧
    Epl μ r = r + r * C ((2 * μ - theta0 r) / (2 * μ + theta0 r)) ∧
    Xi μ r = branches μ r)
#check (@R09Strip72.C_zero : C 0 = 0)
#check (@R09Strip72.entropy_pos : ∀ {x : ℝ} (_hx : 0 < x) (_hu : x ≤ 3 / 5), 0 < C x)
#check (@R09Strip72.anchor : 4009 / 10000 < K0 ∧ K0 < 41 / 100)
#check (@R09Strip72.legal : Strip (1/4) (23/100) ∧ Rect (1/4) (1/6) 0 ∧
    nb (1/6) + 0 < delta (23/100) ∧ s (1/4) (1/6) 0 = 1/2 ∧
    B (1/4) (23/100) (1/6) 0 = 2 * (23/100) * K0 ∧
    B (1/4) (23/100) (1/6) 0 < 23/100)
#check (@R09Strip72.saturated : Strip (1/4) (139/500) ∧ Rect (1/4) (1/3) 0 ∧ Rect (1/4) (1/2) 0 ∧
    delta (139/500) < nb (1/3) + 0 ∧ delta (139/500) < nb (1/2) + 0 ∧
    B (1/4) (139/500) (1/2) 0 = 139/500 ∧
    B (1/4) (139/500) (1/2) 0 < B (1/4) (139/500) (1/3) 0)
#check (@R09Strip72.threshold : Strip (3/10) (23/100) ∧ Rect (3/10) (theta0 (23/100)) 0 ∧
    3/10 < theta0 (23/100) ∧ theta0 (23/100) < 1/3 ∧
    nb (theta0 (23/100)) + 0 = delta (23/100) ∧
    nb (theta0 (23/100)) + 0 + (23/100) * K0 = 23/100)
#check (@R09Strip72.seam : Strip (3/10) (139/500) ∧ Rect (3/10) (1/5) (1/5) ∧
    Rect (3/10) (1/5) (3/10) ∧ raw (3/10) (1/5) (1/5) = 0 ∧
    s (3/10) (1/5) (1/5) = 0 ∧ raw (3/10) (1/5) (3/10) < 0 ∧
    s (3/10) (1/5) (3/10) = 0 ∧ C (s (3/10) (1/5) (1/5)) = 0)
#check (@R09Strip72.near : ¬ Strip (3/10) (1/5) ∧ theta0 (1/5) < 3/10 ∧
    Rect (3/10) (theta0 (1/5)) 0 ∧ Rect (3/10) (theta0 (1/5) - 1/100) (1/100) ∧
    nb (theta0 (1/5)) + 0 = delta (1/5) ∧
    nb (theta0 (1/5) - 1/100) + 1/100 = delta (1/5) ∧
    s (3/10) (theta0 (1/5)) 0 < s (3/10) (theta0 (1/5) - 1/100) (1/100))
#check (@R09Strip72.sigma_facts : ∀ {x : ℝ} (_hx : 0 < x) (_hu : x ≤ 3/5), 0 < sigma x ∧ sigma x ^ 2 = 1 - x ^ 2 ∧ 4/5 ≤ sigma x ∧ sigma x < 1)
#check (@R09Strip72.coeffs : ∀ {x : ℝ} (_hx : 0 < x) (_hu : x ≤ 3/5), 0 < A0 x ∧ 0 < B0 x ∧ A0 x * B0 x = x^2 / (4 * sigma x ^ 2) ∧
    2 < L x)
#check (@R09Strip72.sigma_deriv : ∀ {x : ℝ} (_hx : 0 < x) (_hu : x ≤ 3/5), HasDerivAt sigma (-x / sigma x) x)
#check (@R09Strip72.A_deriv : ∀ {x : ℝ} (_hx : 0 < x) (_hu : x ≤ 3/5), HasDerivAt A0 (x / (2 * sigma x ^ 3)) x)
#check (@R09Strip72.L_deriv : ∀ {x : ℝ} (_hx : 0 < x) (_hu : x ≤ 3/5), HasDerivAt L (-2 / (sigma x * x)) x)
#check (@R09Strip72.entropy_deriv : ∀ {x : ℝ} (_hx : 0 < x) (_hu : x ≤ 3/5), HasDerivAt C (G x / (1 - x^2)) x)
#check (@R09Strip72.G_deriv : ∀ {x : ℝ} (_hx : 0 < x) (_hu : x ≤ 3/5), HasDerivAt G ((L x - 2 * sigma x) / (2 * sigma x ^ 3 * log 2)) x)
#check (@R09Strip72.G_strict : StrictMonoOn G (Ioc 0 (3/5)))
#check (@R09Strip72.entropy_strict : StrictMonoOn C (Icc 0 (3/5)))
#check (@R09Strip72.G_end : G (3/5) = 3 * log 3 / (4 * log 2))
#check (@R09Strip72.slope_budget : ∀ {r x : ℝ} (_hr : 23/100 ≤ r) (_ru : r ≤ 139/500)
    (_hx : 0 < x) (_hu : x ≤ 3/5), r * G x < 1/3)
#check (@R09Strip72.score_deriv : ∀ (d r : ℝ) {x : ℝ} (_hx : 0 < x) (_hu : x ≤ 3/5), HasDerivAt (score d r) ((r * G x - 2 * angle d x) / (1 - x^2)) x)
#check (@R09Strip72.score_decreases : ∀ {d r a b : ℝ} (_hr : 23/100 ≤ r) (_ru : r ≤ 139/500)
    (_ha : 0 < a) (_hu : b ≤ 3/5) (_hab : a < b) (_hd : 0 ≤ d)
    (_hb : 1/6 ≤ angle d b), score d r b < score d r a)
#check (@R09Strip72.strip_bounds : ∀ {μ r : ℝ} (_p : Strip μ r), 0 < delta r ∧ delta r < 1/6 ∧ μ < theta0 r ∧ theta0 r < 1/3 ∧
    Rect μ (theta0 r) 0)
#check (@R09Strip72.den_pos : ∀ {μ θ t : ℝ} (_q : Rect μ θ t), 0 < 2*μ - 2*t + θ)
#check (@R09Strip72.cosine_range : ∀ {μ r θ t : ℝ} (_p : Strip μ r) (_q : Rect μ θ t), s μ θ t ∈ Icc (0:ℝ) (3/5))
#check (@R09Strip72.boundary_den : ∀ {μ r t : ℝ} (_p : Strip μ r) (_ht : t ≤ delta r), 1/3 ≤ 2*μ + theta0 r - 3*t)
#check (@R09Strip72.boundary_ratio : ∀ {μ h u v : ℝ} (_hm : μ < h) (_uv : u < v)
    (_dv : 0 < 2*μ + h - 3*v), raw μ (h-v) v < raw μ (h-u) u ∧ s μ (h-v) v ≤ s μ (h-u) u)
#check (@R09Strip72.boundary_strip : ∀ {μ r : ℝ} (_p : Strip μ r), StrictAntiOn (fun t => raw μ (theta0 r - t) t) (Icc 0 (delta r)) ∧
    AntitoneOn (fun t => s μ (theta0 r - t) t) (Icc 0 (delta r)))
#check (@R09Strip72.nb_left : ∀ {θ : ℝ} (_ht : θ ≤ 1/3), nb θ = θ - 1/6)
#check (@R09Strip72.saturation_iff : ∀ {μ r θ t : ℝ} (_p : Strip μ r) (_q : Rect μ θ t), delta r ≤ nb θ + t ↔ theta0 r ≤ θ + t)
#check (@R09Strip72.time_anti : ∀ {μ θ t u : ℝ} (_q : Rect μ θ t) (_le : u ≤ t), s μ θ t ≤ s μ θ u)
#check (@R09Strip72.saturated_cosine : ∀ {μ r θ t : ℝ} (_p : Strip μ r) (_q : Rect μ θ t)
    (_sat : delta r ≤ nb θ + t), s μ θ t ≤ s μ (theta0 r) 0)
#check (@R09Strip72.optimum_cosine : ∀ {μ r : ℝ} (_p : Strip μ r), 0 < s μ (theta0 r) 0 ∧
    s μ (theta0 r) 0 = (2*μ - theta0 r) / (2*μ + theta0 r))
#check (@R09Strip72.saturated_value : ∀ {μ r θ t : ℝ} (_sat : delta r ≤ nb θ + t), B μ r θ t = r + r * C (s μ θ t))
#check (@R09Strip72.attaining : ∀ {μ r : ℝ} (_p : Strip μ r), B μ r (theta0 r) 0 = r + r * C (s μ (theta0 r) 0))
#check (@R09Strip72.recover_angle : ∀ {μ θ t : ℝ} (_q : Rect μ θ t) (_hp : 0 < s μ θ t), angle (2*μ - 2*t) (s μ θ t) = θ)
#check (@R09Strip72.shift_angle : ∀ {μ r t : ℝ} (_p : Strip μ r) (_ht : 0 ≤ t), angle (2*μ - 2*t) (s μ (theta0 r) 0) + t ≤ theta0 r)
#check (@R09Strip72.unsaturated_strict : ∀ {μ r θ t : ℝ} (_p : Strip μ r) (_q : Rect μ θ t)
    (_unsat : nb θ + t < delta r), B μ r θ t < B μ r (theta0 r) 0)
#check (@R09Strip72.saturated_bound : ∀ {μ r θ t : ℝ} (_p : Strip μ r) (_q : Rect μ θ t)
    (_sat : delta r ≤ nb θ + t), B μ r θ t ≤ B μ r (theta0 r) 0)
#check (@R09Strip72.optimizer : Target)
#check (@R09Strip72.equality_iff : ∀ {μ r θ t : ℝ} (_p : Strip μ r) (_q : Rect μ θ t), B μ r θ t = B μ r (theta0 r) 0 ↔ θ = theta0 r ∧ t = 0)
#check (@R09Strip72.application : ∀ (μ r : ℝ) (_p : Strip μ r), IsGreatest (values μ r) (B μ r (theta0 r) 0) ∧
    Epl μ r = r + r * C ((2 * μ - theta0 r) / (2 * μ + theta0 r)) ∧
    Xi μ r = branches μ r)
#check (@R09Strip72.complete : ∀ (μ r : ℝ) (_p : Strip μ r), Rect μ (theta0 r) 0 ∧
    B μ r (theta0 r) 0 = r + r * C ((2*μ - theta0 r) / (2*μ + theta0 r)) ∧
    (∀ θ t : ℝ, Rect μ θ t → B μ r θ t ≤ B μ r (theta0 r) 0 ∧
      (B μ r θ t = B μ r (theta0 r) 0 ↔ θ = theta0 r ∧ t = 0)) ∧
    IsGreatest (values μ r) (B μ r (theta0 r) 0) ∧
    Epl μ r = r + r * C ((2*μ - theta0 r) / (2*μ + theta0 r)) ∧
    Xi μ r = min (r - nu μ - phi μ)
      (r - nu μ - r * C ((2*μ - theta0 r) / (2*μ + theta0 r))))
#check (@R09Strip72.atSup : ∀ (μ r θ t : ℝ) (_p : Strip μ r) (_q : Rect μ θ t), B μ r θ t = Epl μ r ↔ θ = theta0 r ∧ t = 0)
#print axioms R09Strip72.atSup
open Lean in
#eval show CoreM Unit from do
  let some (.thmInfo _) := (← getEnv).find? `R09Strip72.atSup | throwError "MISSING_LOCAL_HEAD"
  let axs ← Lean.collectAxioms `R09Strip72.atSup
  for ax in axs do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "UNEXPECTED_LOCAL_AXIOM {ax}"
  IO.println s!"LOCAL_HEAD R09Strip72.atSup {axs}"
open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let expected : List Name := [`R09Strip72Freeze, `R09Strip72, `R09Strip72Apply]
  let registry : List (Name × List Name) := [
    (`R09Strip72Freeze, [`R09Strip72.consumer, `R09Strip72.C_zero, `R09Strip72.entropy_pos, `R09Strip72.anchor, `R09Strip72.legal, `R09Strip72.saturated, `R09Strip72.threshold, `R09Strip72.seam, `R09Strip72.near]),
    (`R09Strip72, [`R09Strip72.sigma_facts, `R09Strip72.coeffs, `R09Strip72.sigma_deriv, `R09Strip72.A_deriv, `R09Strip72.L_deriv, `R09Strip72.entropy_deriv, `R09Strip72.G_deriv, `R09Strip72.G_strict, `R09Strip72.entropy_strict, `R09Strip72.G_end, `R09Strip72.slope_budget, `R09Strip72.score_deriv, `R09Strip72.score_decreases, `R09Strip72.strip_bounds, `R09Strip72.den_pos, `R09Strip72.cosine_range, `R09Strip72.boundary_den, `R09Strip72.boundary_ratio, `R09Strip72.boundary_strip, `R09Strip72.nb_left, `R09Strip72.saturation_iff, `R09Strip72.time_anti, `R09Strip72.saturated_cosine, `R09Strip72.optimum_cosine, `R09Strip72.saturated_value, `R09Strip72.attaining, `R09Strip72.recover_angle, `R09Strip72.shift_angle, `R09Strip72.unsaturated_strict, `R09Strip72.saturated_bound, `R09Strip72.optimizer, `R09Strip72.equality_iff]),
    (`R09Strip72Apply, [`R09Strip72.application, `R09Strip72.complete])]
  let direct := env.header.imports.toList.map (·.module)
  let hds := registry.flatMap Prod.snd
  unless expected == expected.eraseDups && registry.map Prod.fst == expected do
    throwError "MODULE_LIST_MISMATCH"
  unless hds == hds.eraseDups do throwError "DUPLICATE_HEAD"
  unless (env.getModuleIdx? `Mathlib).isSome do throwError "MISSING_MATHLIB"
  let mut roots : Array Name := #[]
  let mut resolved := 0
  let mut nheads := 0
  for (m, heads) in registry do
    unless direct.count m == 1 do throwError "MISSING_OR_DUPLICATE_IMPORT {m}"
    let some i := env.getModuleIdx? m | throwError "MISSING_MODULE {m}"
    unless env.header.modules[i]!.module == m do throwError "UNRESOLVED_INDEX {m}"
    let data := env.header.moduleData[i]!
    let names := data.constNames
    if heads.isEmpty || names.isEmpty then throwError "EMPTY_MODULE {m}"
    unless names == data.constants.map (·.name) && names.toList.eraseDups.length == names.size do
      throwError "MALFORMED_MODULE {m}"
    for h in heads do
      unless names.contains h && env.getModuleIdxFor? h == some i do
        throwError "MISSING_OR_WRONG_OWNER {m} {h}"
      let some (.thmInfo _) := env.find? h | throwError "NOT_THEOREM {h}"
      nheads := nheads + 1
    for n in names do
      unless env.getModuleIdxFor? n == some i do throwError "UNRESOLVED_OWNER {n}"
      let some info := env.find? n | throwError "UNRESOLVED_DECL {n}"
      if info.isUnsafe then throwError "UNSAFE_DECL {n}"
      if let .axiomInfo _ := info then throwError "NEW_AXIOM {n}"
      let axs ← Lean.collectAxioms n
      IO.println s!"BASE {m} {n} {axs}"
      for ax in axs do
        unless allowed.contains ax do throwError "UNEXPECTED_AXIOM {n} {ax}"
      roots := roots.push n
    IO.println s!"MODULE {m} INDEX={i} DECLS={names.size} HEADS={heads.length}"
    resolved := resolved + 1
  unless resolved == expected.length && nheads == 43 do
    throwError "INCOMPLETE_COVERAGE"
  let mut todo := roots
  let mut seen : Std.HashSet Name := {}
  let mut seenAx : Std.HashSet Name := {}
  let mut deps : Std.HashMap Name Nat := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some info := env.find? n | throwError "UNKNOWN_DEP {n}"
    let some idx := env.getModuleIdxFor? n | throwError "UNINDEXED_DEP {n}"
    let m := env.header.modules[idx]!.module
    unless env.getModuleIdx? m == some idx do throwError "BAD_DEP_MODULE {n}"
    deps := deps.insert m (deps.getD m 0 + 1)
    if n == `SkolemPositivity.statement || n == `sorryAx then throwError "FORBIDDEN_DEP {n}"
    if let .axiomInfo _ := info then
      unless allowed.contains n do throwError "UNEXPECTED_AXIOM {n}"
      seenAx := seenAx.insert n
    for a in info.getUsedConstantsAsSet do
      unless seen.contains a do todo := todo.push a
  for (m,count) in deps.toList do
    IO.println s!"DEPENDENCY_MODULE {m} REACHED={count}"
  IO.println s!"REACHED={seen.size} DEPENDENCY_MODULES={deps.size} ACTUAL_AXIOMS={seenAx.toList}"
  IO.println s!"RESOLVED_CORE=0/0 RESOLVED_NEW={resolved}/{expected.length} BASES={roots.size} HEADS={nheads}/{hds.length} BAD_AXIOMS=0"
