import R09Cap74

namespace R09

theorem applied : Result := consumer fixed

theorem exactComparison :
    Result ∧ IsGreatest (off mu rate) (peak mu rate) ∧
    (∀ q : ℝ, rate < q → full mu q < budget mu q ∧
      ∀ (l : Bool) (a x t : ℝ), legal mu l a x t →
        cost mu q l a x t + (44/100)*(q-rate) < budget mu q) ∧
    Obstruction ∧
    (∃ r : ℝ, low < r ∧ r < rate ∧ crossing r ∧ reduced (2*r-1/4) r ∧
      ∀ m q : ℝ, win m → reduced m q → r ≤ q ∧ (q = r → m = 2*r-1/4)) :=
  ⟨applied, (off_maximum (by norm_num [bottom,mu]) le_rfl
    (by norm_num [low,rate]) le_rfl).1, higher_rate, obstruction, deletion⟩

end R09
