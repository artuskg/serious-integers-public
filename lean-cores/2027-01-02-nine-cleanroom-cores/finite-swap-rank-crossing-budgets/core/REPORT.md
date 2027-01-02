# Finite swap rank and crossing budgets

The new cleanroom lock removes the attribution on lines 15–16 of the earlier source. Every other byte is unchanged. The elaborated types and proof match the tracked originals byte for byte. The proof digest is `f071a46b2e483b9d2d070297ed7c5a2523bc38ee157ceed1a1c800115d54f2c3`.

## Argument

A rank-at-most-one second cut gives a factorization `B(i,j;k,l) = u(i,l) v(k,j)`, including the zero case. For a fixed vector X write `Z = Xᵀv`. The identity `X = uZ` shows that the lower triangle of Z determines X by induction on its columns. Rank–nullity then bounds the rank of the difference from the identity below by the number of strict upper-triangular entries. The swap attains this bound because its difference image is determined by that strict upper triangle. This argument works in characteristic two (`Proof.lean` lines 4–120).

The Boolean determinant identity gives budgets (1,1) directly. A (2,1) decomposition in dimension three would bound the same rank above by two and below by three. The integral obstruction follows by mapping to the rationals (lines 122–172). The adapter supplies the corresponding split and floor-budget consequences. The scope is the finite crossing statement.

## Kernel checks

Lean 4.34.1 with Mathlib `d13f23b7` compiled both locked inputs under the 8,000 MB local envelope. The format-2 checker replayed `Proof` with its entire import closure in one fresh kernel. The seven root audits reported exactly `propext`, `Classical.choice` and `Quot.sound`. The invalid helper was rejected. The transcript and both compiled source copies match the submission. Independent specification review is separate.
