import Mathlib
/-! Kernel-reduced grid certificate. A separate proof identifies the tally with the fibre tail. -/
namespace Row19.Grid
def centers : List ℕ := (List.range 8).flatMap fun i =>
  (List.range 4).map fun j => 133 * 2^i * 3^j
def points := centers.flatMap fun x => (List.range 4).map (x + ·)
def code (x y : ℕ) := Nat.pair (x / Nat.gcd x y) (y / Nat.gcd x y)
def keys := (points ×ˢ points).map fun p => code p.1 p.2
def merge : ℕ → List ℕ → List ℕ → List ℕ
  | 0, l, r => l ++ r
  | _+1, [], r => r
  | _+1, l, [] => l
  | n+1, x::xs, y::ys =>
    if x.ble y then x :: merge n xs (y::ys) else y :: merge n (x::xs) ys
def sort : ℕ → List ℕ → List ℕ
  | 0, l => l
  | n+1, l => merge (2^(n+1)) (sort n (l.take (2^n))) (sort n (l.drop (2^n)))
def tally : List ℕ → ℕ
  | [] => 0
  | x :: l => (if l[1]? = some x then 1 else 0) + tally l

theorem points_ok : points.Nodup ∧ points.length = 128 ∧ 0 ∉ points := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 14000000 in
theorem grid_compute : tally (sort 14 keys) = 2362 := by decide +kernel
end Row19.Grid
