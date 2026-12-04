import OMAStatements.S_oeis_a099976

theorem OMA.solution : type_of% @OMA.S_oeis_a099976.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [OMA.S_oeis_a099976.a]
  rw [show m + 1 - 1 = m by omega]
  have c1 : Nat.choose (4 * (m + 1) + 2) (2 * (m + 1) + 1) = Nat.centralBinom (2 * m + 3) := by
    rw [Nat.centralBinom_eq_two_mul_choose]; congr 1 <;> ring
  have c2 : Nat.choose (4 * m + 2) (2 * m + 1) = Nat.centralBinom (2 * m + 1) := by
    rw [Nat.centralBinom_eq_two_mul_choose]; congr 1; ring
  have r1 := Nat.succ_mul_centralBinom_succ (2 * m + 2)
  have r2 := Nat.succ_mul_centralBinom_succ (2 * m + 1)
  rw [c1, c2]
  have r1' : ((2 * m + 3 : ℕ) : ℤ) * Nat.centralBinom (2 * m + 3)
      = 2 * (2 * (2 * m + 2) + 1) * Nat.centralBinom (2 * m + 2) := by exact_mod_cast r1
  have r2' : ((2 * m + 2 : ℕ) : ℤ) * Nat.centralBinom (2 * m + 2)
      = 2 * (2 * (2 * m + 1) + 1) * Nat.centralBinom (2 * m + 1) := by exact_mod_cast r2
  push_cast at r1' r2' ⊢
  linear_combination ((m : ℤ) + 1) * r1' + (4 * (m : ℤ) + 5) * r2'
