import Init

/-! Finite-field certificates for the plane projections of sextics on the Fermat septic.
Each row stores a plane sextic by increasing powers of y, then x, and 31 distinct
smooth affine points in the prime field of order 29. The contact-divisor enumeration
and its geometric application are proved separately in the accompanying report. -/

namespace Wave11.SeventhContact

/-- Value and first derivative of the polynomial with ascending coefficients. -/
def rowJet (row : List Nat) (x : Nat) : Nat × Nat :=
  row.foldr (fun c z => ((c + x * z.1) % 29, (z.1 + x * z.2) % 29)) (0, 0)

/-- The three entries are the equation and its two partial derivatives modulo 29. -/
def planeJet (rows : List (List Nat)) (x y : Nat) : Nat × Nat × Nat :=
  rows.foldr (fun row z =>
    let a := rowJet row x
    ((a.1 + y * z.1) % 29, (a.2 + y * z.2.1) % 29, (z.1 + y * z.2.2) % 29))
    (0, 0, 0)

def smoothPoint (rows : List (List Nat)) (code : Nat) : Bool :=
  let z := planeJet rows (code / 29) (code % 29)
  code < 841 && z.1 == 0 && (z.2.1 != 0 || z.2.2 != 0)

def increasingFrom (bound : Nat) : List Nat → Bool
  | [] => true
  | k :: ks => bound ≤ k && increasingFrom (k + 1) ks

def witnesses : List (List (List Nat) × List Nat) := [
  ([[1, 2, 20, 28, 20, 2, 1], [2, 9, 16, 13, 20, 27], [20, 16, 3, 16, 20], [28, 13, 16, 1], [20, 20, 20], [2, 27], [1]],
   [37, 41, 43, 44, 46, 50, 70, 73, 74, 81, 83, 85, 94, 102, 206, 218, 233, 246, 307, 314, 337, 339, 349, 350, 365, 373, 407, 414, 436, 437, 438]),
  ([[1, 4, 18, 8, 8, 28, 16], [4, 19, 24, 13, 18, 20], [18, 24, 1, 1, 10], [8, 13, 1, 3], [8, 18, 10], [28, 20], [16]],
   [32, 37, 66, 73, 81, 83, 88, 95, 99, 110, 112, 114, 233, 234, 235, 246, 255, 257, 307, 314, 335, 337, 351, 367, 371, 373, 414, 431, 437, 460, 475]),
  ([[1, 2, 28, 9, 21, 24, 17], [2, 27, 27, 26, 4, 28], [28, 27, 10, 8, 20], [9, 26, 8, 2], [21, 4, 20], [24, 28], [17]],
   [35, 42, 44, 45, 54, 55, 70, 76, 81, 94, 107, 112, 132, 175, 206, 211, 216, 217, 224, 230, 239, 248, 256, 285, 310, 314, 337, 339, 345, 346, 350]),
  ([[1, 8, 1, 19, 2, 16, 26], [8, 12, 7, 20, 7, 28], [10, 13, 22, 6, 17], [9, 1, 16, 18], [27, 19, 7], [27, 11], [16]],
   [39, 46, 47, 48, 49, 55, 74, 76, 82, 83, 88, 94, 99, 141, 146, 152, 165, 168, 169, 170, 181, 208, 209, 222, 223, 224, 227, 235, 255, 284, 291]),
  ([[1, 8, 10, 9, 27, 27, 16], [8, 12, 13, 1, 19, 11], [1, 7, 22, 16, 7], [19, 20, 6, 18], [2, 7, 17], [16, 28], [26]],
   [32, 34, 39, 40, 45, 47, 70, 83, 95, 103, 132, 136, 140, 152, 165, 181, 194, 197, 206, 208, 209, 227, 228, 230, 253, 257, 291, 309, 331, 343, 351]),
  ([[1, 2, 7, 16, 1, 3, 23], [2, 22, 24, 4, 24, 15], [7, 24, 27, 20, 25], [16, 4, 20, 28], [1, 24, 25], [3, 15], [23]],
   [30, 35, 38, 39, 40, 53, 65, 66, 136, 175, 181, 198, 199, 205, 209, 210, 211, 228, 231, 234, 239, 262, 291, 301, 320, 329, 421, 429, 449, 458, 480]),
  ([[1, 1, 7, 12, 14, 8, 16], [1, 14, 7, 27, 11, 6], [7, 7, 26, 22, 2], [12, 27, 22, 21], [14, 11, 2], [8, 6], [16]],
   [32, 42, 47, 48, 50, 52, 70, 78, 83, 84, 88, 95, 102, 111, 123, 140, 168, 207, 212, 215, 217, 219, 221, 235, 255, 256, 268, 310, 315, 335, 345]),
  ([[1, 1, 17, 12, 21, 23, 25], [8, 10, 5, 23, 21, 17], [21, 21, 26, 14, 19], [27, 13, 25, 19], [20, 10, 23], [25, 28], [23]],
   [32, 33, 36, 37, 43, 55, 59, 65, 70, 76, 88, 113, 152, 165, 168, 206, 208, 209, 227, 228, 230, 234, 239, 246, 256, 262, 277, 284, 292, 313, 326]),
  ([[1, 8, 21, 27, 20, 25, 23], [1, 10, 21, 13, 10, 28], [17, 5, 26, 25, 23], [12, 23, 14, 19], [21, 21, 19], [23, 17], [25]],
   [31, 32, 38, 41, 43, 57, 66, 68, 88, 94, 103, 107, 110, 111, 117, 152, 169, 181, 197, 204, 205, 208, 211, 214, 226, 233, 243, 246, 301, 311, 313]),
  ([[1, 4, 22, 1, 4, 9, 7], [1, 20, 15, 2, 4, 9], [16, 24, 28, 7, 7], [23, 15, 2, 22], [26, 5, 10], [2, 8], [10]],
   [37, 40, 49, 50, 56, 57, 59, 68, 73, 83, 95, 99, 107, 111, 117, 139, 165, 170, 175, 181, 239, 246, 301, 304, 310, 313, 329, 335, 349, 350, 355])]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem ten_smooth_point_certificates :
    witnesses.length = 10 ∧
    witnesses.all (fun w => w.2.length == 31 && increasingFrom 0 w.2 &&
      w.2.all (smoothPoint w.1)) = true := ⟨rfl, rfl⟩

theorem rational_point_count_clash (n : Nat) (h : 31 ≤ n) (h' : n ≤ 30) : False :=
  Nat.not_succ_le_self 30 (Nat.le_trans h h')

/-- Ascending coefficients of the universal binomial (1+z)^n. -/
def binomialRow : Nat → List Nat
  | 0 => [1]
  | n+1 =>
    let a := binomialRow n
    List.zipWith (· + ·) (a ++ [0]) (0 :: a)

theorem seventh_power_digits : binomialRow 7 = [1, 7, 21, 35, 35, 21, 7, 1] := rfl

/-- Coefficient of t^r in column c of the comparison septic Jacobian. -/
def fixtureEntry (r c : Nat) : Int :=
  let j := c % 7
  match c / 7 with
  | 0 => (if r == 5+j then 4 else 0) + (if r == 36+j then 1 else 0)
  | 1 => (if r == 4+j then -5 else 0) + (if r == 35+j then -1 else 0)
  | 2 => (if r == j then 1 else 0) + (if r == 31+j then -1 else 0)
  | _ => if r == 30+j then 1 else 0

abbrev SparseRow := List (Nat × Int)

def fixtureRow (r : Nat) : SparseRow :=
  (List.range 28).filterMap fun c =>
    let a := fixtureEntry r c
    if a == 0 then none else some (c, a)

/-- Laplace expansion along successive rows, retaining the original column indices. -/
def sparseDet (cols : List Nat) : List SparseRow → Int
  | [] => 1
  | r :: rs => r.foldl (fun acc e =>
      if cols.contains e.1 then
        let term := e.2 * sparseDet (cols.erase e.1) rs
        if cols.idxOf e.1 % 2 == 0 then acc + term else acc - term
      else acc) 0

def kernelRows : List SparseRow :=
  [[(0,6),(8,5),(19,1)], [(1,6),(9,5),(20,1)], [(7,1),(18,5),(26,6)],
   [(0,-5),(8,-4),(27,1)]]

def killsFixture (h : SparseRow) : Bool :=
  (List.range 43).all fun r => h.foldl (fun s e => s + fixtureEntry r e.1 * e.2) 0 == 0

/- The rank is 24 modulo both 29 and 71. The four kernel vectors have
a nonzero minor on the omitted columns; the obstruction row is identically zero. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem comparison_jacobian_minors :
    sparseDet ((List.range 19) ++ [21,22,23,24,25])
      (((List.range 12) ++ (List.range 12).map (30 + ·)).map fixtureRow) = 24 ∧
    kernelRows.all killsFixture = true ∧ sparseDet [19,20,26,27] kernelRows = 6 ∧
    fixtureRow 15 = [] := ⟨rfl, rfl, rfl, rfl⟩

end Wave11.SeventhContact
