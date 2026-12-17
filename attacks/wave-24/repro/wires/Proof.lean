import Frozen

theorem frozenCore : Frozen.Statement := by
  intro r hr
  apply le_of_not_gt
  intro h
  have gap : 0 < Frozen.logTwo 70 - 8 * r := by linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (max 0 (8 * r / (Frozen.logTwo 70 - 8 * r)))
  obtain ⟨hkpos, hlarge⟩ := max_lt_iff.mp hk
  have hkNat : 0 < k := by exact_mod_cast hkpos
  have bound := hr k hkNat
  rw [Frozen.paidScore, Frozen.scorePower] at bound
  push_cast at bound
  rw [div_le_iff₀ (by positivity)] at bound
  have strict := (div_lt_iff₀ gap).mp hlarge
  linarith only [strict, bound]
