import Mathlib

/- Exact Gaussian numerators, LSB-first Walsh signs and finite reductions.
   The external file is used only to print literals. -/
namespace CWSeed
abbrev X := Fin 16
abbrev J := Fin 7
abbrev I := Fin 10
abbrev GI := GaussianInt

def dz : ℕ := 77620622833443690
def z : X → GI :=
  ![⟨-62043514906459086, 23736545412547968⟩,
    ⟨-26214835881173940, -4188619677592350⟩,
    ⟨-54334435983410583, 0⟩,
    ⟨-55443302023888350, 0⟩,
    ⟨-26147216822793066, -3753269188276608⟩,
    ⟨-59524099976320980, 24677076623349150⟩,
    ⟨-30185797768561435, 0⟩,
    ⟨-29854085705170650, 0⟩,
    ⟨-62043514906459086, -23736545412547968⟩,
    ⟨-26214835881173940, 4188619677592350⟩,
    ⟨-310482491333774760, 0⟩,
    ⟨-232861868500331070, 0⟩,
    ⟨-26147216822793066, 3753269188276608⟩,
    ⟨-59524099976320980, -24677076623349150⟩,
    ⟨-20698832755584984, 0⟩,
    ⟨-21169260772757370, 0⟩]

def dw : ℕ := 151954644167433876889010176
def w : X → GI :=
  ![⟨-659802616000728022482887791872, 43834406426818522666092515079⟩,
    ⟨-528776950526064326081281942656000, 694973280672795824842872657844800⟩,
    ⟨0, -15541443993451669690060800000000⟩,
    ⟨0, -13929402296093918596779068076825⟩,
    ⟨581733005180990693140302131503872, -883468808597201216386580129400921⟩,
    ⟨681014416889669667888859776000, 248282321235590491944746932800⟩,
    ⟨0, -1712661001019494021458441550430208⟩,
    ⟨0, -1971037921012667688037435720680825⟩,
    ⟨-659802616000728022482887791872, -43834406426818522666092515079⟩,
    ⟨-528776950526064326081281942656000, -694973280672795824842872657844800⟩,
    ⟨0, 155414439934516696900608⟩,
    ⟨0, 2416285019395104635316825⟩,
    ⟨581733005180990693140302131503872, 883468808597201216386580129400921⟩,
    ⟨681014416889669667888859776000, -248282321235590491944746932800⟩,
    ⟨0, 398310211097798456392534800000000⟩,
    ⟨0, 517952152934597926504427687472825⟩]

def dv : ℕ := 170735741911645560191567475
def v : X → GI :=
  ![⟨-20958196766403242914565400, 793954046419483969656000⟩,
    ⟨261606710021656308168600, 4232203619663004758136000⟩,
    ⟨-20958196766403242914565400, -793954046419483969656000⟩,
    ⟨261606710021656308168600, -4232203619663004758136000⟩,
    ⟨329985815190292890540288, 177824772396570458993184⟩,
    ⟨-1874314282519305854892288, 7283624673943528106934816⟩,
    ⟨329985815190292890540288, -177824772396570458993184⟩,
    ⟨-1874314282519305854892288, -7283624673943528106934816⟩,
    ⟨0, -4318335423208412810568000⟩,
    ⟨0, -4318335423208412810568000⟩,
    ⟨0, -4318335423208412810568000⟩,
    ⟨0, 4318335423208412810568000⟩,
    ⟨0, -494682080464857078424800⟩,
    ⟨0, -8516378633583040842200800⟩,
    ⟨0, 12380609740464626367200⟩,
    ⟨0, 5048019318393523591423200⟩]

def group : X → J :=
  ![0, 1, 0, 1, 2, 2, 3, 3, 6, 6, 6, 6, 4, 5, 5, 4]

def bits (x : X) (t : Fin 4) : Fin 2 := ⟨(x.val / 2 ^ t.val) % 2, Nat.mod_lt _ (by decide)⟩

def dot (x y : X) : ℕ :=
  (bits x 0).val * (bits y 0).val + (bits x 1).val * (bits y 1).val +
  (bits x 2).val * (bits y 2).val + (bits x 3).val * (bits y 3).val

def sign (x y : X) : GI := (-1) ^ dot x y

def fold16 (f : X → GI) : GI :=
  f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + (f 10 + (f 11 + (f 12 + (f 13 + (f 14 + (f 15 + (0))))))))))))))))

def signed (j : J) (x : X) : GI :=
  fold16 fun y => if group y = j then sign x y * v y else 0

def weight (q : ℕ) (x : X) : GI := w x * z x ^ q

def moment (j : J) (q : ℕ) : GI := fold16 fun x => weight q x * signed j x

def target (q : ℕ) : GI := if q = 9 then ⟨↑(dw * dv * dz ^ 9 : ℕ), 0⟩ else 0

theorem fold_eq_sum (f : X → GI) : fold16 f = ∑ x, f x := by
  simp only [X, Fin.sum_univ_succ, Fin.sum_univ_zero]
  rfl

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem m0_0 : moment 0 0 = target 0 := by decide +kernel
theorem m0_1 : moment 0 1 = target 1 := by decide +kernel
theorem m0_2 : moment 0 2 = target 2 := by decide +kernel
theorem m0_3 : moment 0 3 = target 3 := by decide +kernel
theorem m0_4 : moment 0 4 = target 4 := by decide +kernel
theorem m0_5 : moment 0 5 = target 5 := by decide +kernel
theorem m0_6 : moment 0 6 = target 6 := by decide +kernel
theorem m0_7 : moment 0 7 = target 7 := by decide +kernel
theorem m0_8 : moment 0 8 = target 8 := by decide +kernel
theorem m0_9 : moment 0 9 = target 9 := by decide +kernel
theorem m1_0 : moment 1 0 = target 0 := by decide +kernel
theorem m1_1 : moment 1 1 = target 1 := by decide +kernel
theorem m1_2 : moment 1 2 = target 2 := by decide +kernel
theorem m1_3 : moment 1 3 = target 3 := by decide +kernel
theorem m1_4 : moment 1 4 = target 4 := by decide +kernel
theorem m1_5 : moment 1 5 = target 5 := by decide +kernel
theorem m1_6 : moment 1 6 = target 6 := by decide +kernel
theorem m1_7 : moment 1 7 = target 7 := by decide +kernel
theorem m1_8 : moment 1 8 = target 8 := by decide +kernel
theorem m1_9 : moment 1 9 = target 9 := by decide +kernel
theorem m2_0 : moment 2 0 = target 0 := by decide +kernel
theorem m2_1 : moment 2 1 = target 1 := by decide +kernel
theorem m2_2 : moment 2 2 = target 2 := by decide +kernel
theorem m2_3 : moment 2 3 = target 3 := by decide +kernel
theorem m2_4 : moment 2 4 = target 4 := by decide +kernel
theorem m2_5 : moment 2 5 = target 5 := by decide +kernel
theorem m2_6 : moment 2 6 = target 6 := by decide +kernel
theorem m2_7 : moment 2 7 = target 7 := by decide +kernel
theorem m2_8 : moment 2 8 = target 8 := by decide +kernel
theorem m2_9 : moment 2 9 = target 9 := by decide +kernel
theorem m3_0 : moment 3 0 = target 0 := by decide +kernel
theorem m3_1 : moment 3 1 = target 1 := by decide +kernel
theorem m3_2 : moment 3 2 = target 2 := by decide +kernel
theorem m3_3 : moment 3 3 = target 3 := by decide +kernel
theorem m3_4 : moment 3 4 = target 4 := by decide +kernel
theorem m3_5 : moment 3 5 = target 5 := by decide +kernel
theorem m3_6 : moment 3 6 = target 6 := by decide +kernel
theorem m3_7 : moment 3 7 = target 7 := by decide +kernel
theorem m3_8 : moment 3 8 = target 8 := by decide +kernel
theorem m3_9 : moment 3 9 = target 9 := by decide +kernel
theorem m4_0 : moment 4 0 = target 0 := by decide +kernel
theorem m4_1 : moment 4 1 = target 1 := by decide +kernel
theorem m4_2 : moment 4 2 = target 2 := by decide +kernel
theorem m4_3 : moment 4 3 = target 3 := by decide +kernel
theorem m4_4 : moment 4 4 = target 4 := by decide +kernel
theorem m4_5 : moment 4 5 = target 5 := by decide +kernel
theorem m4_6 : moment 4 6 = target 6 := by decide +kernel
theorem m4_7 : moment 4 7 = target 7 := by decide +kernel
theorem m4_8 : moment 4 8 = target 8 := by decide +kernel
theorem m4_9 : moment 4 9 = target 9 := by decide +kernel
theorem m5_0 : moment 5 0 = target 0 := by decide +kernel
theorem m5_1 : moment 5 1 = target 1 := by decide +kernel
theorem m5_2 : moment 5 2 = target 2 := by decide +kernel
theorem m5_3 : moment 5 3 = target 3 := by decide +kernel
theorem m5_4 : moment 5 4 = target 4 := by decide +kernel
theorem m5_5 : moment 5 5 = target 5 := by decide +kernel
theorem m5_6 : moment 5 6 = target 6 := by decide +kernel
theorem m5_7 : moment 5 7 = target 7 := by decide +kernel
theorem m5_8 : moment 5 8 = target 8 := by decide +kernel
theorem m5_9 : moment 5 9 = target 9 := by decide +kernel
theorem m6_0 : moment 6 0 = target 0 := by decide +kernel
theorem m6_1 : moment 6 1 = target 1 := by decide +kernel
theorem m6_2 : moment 6 2 = target 2 := by decide +kernel
theorem m6_3 : moment 6 3 = target 3 := by decide +kernel
theorem m6_4 : moment 6 4 = target 4 := by decide +kernel
theorem m6_5 : moment 6 5 = target 5 := by decide +kernel
theorem m6_6 : moment 6 6 = target 6 := by decide +kernel
theorem m6_7 : moment 6 7 = target 7 := by decide +kernel
theorem m6_8 : moment 6 8 = target 8 := by decide +kernel
theorem m6_9 : moment 6 9 = target 9 := by decide +kernel

theorem checked (j : J) (q : I) : moment j q.val = target q.val := by
  fin_cases j <;> fin_cases q
  · exact m0_0
  · exact m0_1
  · exact m0_2
  · exact m0_3
  · exact m0_4
  · exact m0_5
  · exact m0_6
  · exact m0_7
  · exact m0_8
  · exact m0_9
  · exact m1_0
  · exact m1_1
  · exact m1_2
  · exact m1_3
  · exact m1_4
  · exact m1_5
  · exact m1_6
  · exact m1_7
  · exact m1_8
  · exact m1_9
  · exact m2_0
  · exact m2_1
  · exact m2_2
  · exact m2_3
  · exact m2_4
  · exact m2_5
  · exact m2_6
  · exact m2_7
  · exact m2_8
  · exact m2_9
  · exact m3_0
  · exact m3_1
  · exact m3_2
  · exact m3_3
  · exact m3_4
  · exact m3_5
  · exact m3_6
  · exact m3_7
  · exact m3_8
  · exact m3_9
  · exact m4_0
  · exact m4_1
  · exact m4_2
  · exact m4_3
  · exact m4_4
  · exact m4_5
  · exact m4_6
  · exact m4_7
  · exact m4_8
  · exact m4_9
  · exact m5_0
  · exact m5_1
  · exact m5_2
  · exact m5_3
  · exact m5_4
  · exact m5_5
  · exact m5_6
  · exact m5_7
  · exact m5_8
  · exact m5_9
  · exact m6_0
  · exact m6_1
  · exact m6_2
  · exact m6_3
  · exact m6_4
  · exact m6_5
  · exact m6_6
  · exact m6_7
  · exact m6_8
  · exact m6_9

theorem gaussian_moments (j : J) (q : ℕ) (hq : q ≤ 9) :
    (∑ x, w x * z x ^ q * (∑ y, if group y = j then sign x y * v y else 0)) =
    target q := by
  have h := checked j ⟨q, by omega⟩
  simpa only [moment, weight, signed, fold_eq_sum] using h

end CWSeed
