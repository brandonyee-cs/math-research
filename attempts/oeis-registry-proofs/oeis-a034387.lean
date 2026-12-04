import OMAStatements.S_oeis_a034387

namespace OMA.S_oeis_a034387

open Finset

theorem inner (n i : ℕ) (g : ℕ → ℕ) :
    ∑ j ∈ Icc i n, g (i + n - j) = ∑ k ∈ Icc i n, g k := by
  refine Finset.sum_nbij' (fun j => i + n - j) (fun k => i + n - k) ?_ ?_ ?_ ?_ ?_
  · intro j hj; simp only [mem_coe, mem_Icc, coe_Icc, Set.mem_Icc] at hj ⊢; omega
  · intro k hk; simp only [mem_coe, mem_Icc, coe_Icc, Set.mem_Icc] at hk ⊢; omega
  · intro j hj; simp only [mem_coe, mem_Icc, coe_Icc, Set.mem_Icc] at hj; omega
  · intro k hk; simp only [mem_coe, mem_Icc, coe_Icc, Set.mem_Icc] at hk; omega
  · intro j _; rfl

theorem eq (n : ℕ) : primeSum n = tripleCoeff n := by
  unfold primeSum tripleCoeff
  rw [Finset.sum_congr rfl fun i _ => inner n i (fun k => if k.Prime then 1 else 0)]
  rw [Finset.sum_comm' (t' := Icc 1 n) (s' := fun k => Icc 1 k)
    (h := fun i k => by simp only [mem_Icc]; omega)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]
  split_ifs <;> simp

end OMA.S_oeis_a034387

theorem OMA.solution : type_of% @OMA.S_oeis_a034387.main := by
  congr 1
  funext n
  exact OMA.S_oeis_a034387.eq n
