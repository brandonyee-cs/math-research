import OMAStatements.S_oeis_a069972

namespace OMA.S_oeis_a069972

open Finset

theorem key (d m : ℕ) : (d ∣ 2 * m ∧ d + 1 ∣ 2 * m) ↔ triangular d ∣ m := by
  have ht : 2 * triangular d = d * (d + 1) := by
    unfold triangular
    have : 2 ∣ d * (d + 1) := (Nat.even_mul_succ_self d).two_dvd
    omega
  have hcop : Nat.Coprime d (d + 1) := by simp
  constructor
  · rintro ⟨h1, h2⟩
    have h := hcop.mul_dvd_of_dvd_of_dvd h1 h2
    rw [← ht] at h
    exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) h
  · intro h
    have h' : d * (d + 1) ∣ 2 * m := by rw [← ht]; exact Nat.mul_dvd_mul_left 2 h
    exact ⟨(Dvd.intro _ rfl).trans h', (Dvd.intro_left _ rfl).trans h'⟩

theorem eq (n : ℕ) : a n = ∑ d ∈ Icc 1 n, if triangular d ∣ n then d else 0 := by
  unfold a
  rw [← Finset.sum_subset (s₁ := Icc 1 n) (s₂ := Icc 1 (2 * n))]
  · refine Finset.sum_congr rfl fun d _ => ?_
    simp only [key]
  · intro d hd; simp only [mem_Icc] at hd ⊢; omega
  · intro d hd hdn
    simp only [mem_Icc, not_and, not_le] at hd hdn
    rw [if_neg]
    rintro ⟨h1, h2⟩
    have hcop : Nat.Coprime d (d + 1) := by simp
    have h := hcop.mul_dvd_of_dvd_of_dvd h1 h2
    have hn : 0 < 2 * n := by omega
    have hle := Nat.le_of_dvd hn h
    have := hdn hd.1
    nlinarith

end OMA.S_oeis_a069972

theorem OMA.solution : type_of% @OMA.S_oeis_a069972.main := by
  unfold OMA.S_oeis_a069972.lambert
  congr 1
  funext n
  exact OMA.S_oeis_a069972.eq n
