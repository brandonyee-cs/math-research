/-
Copyright 2026 The Formal Conjectures Authors.
Modifications copyright 2026 Brandon Yee.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

@[expose] public section

/-!
# Solution: Erdős Problem 270, the linear case

Definition and statement copied verbatim from google-deepmind/formal-conjectures at commit 2ece0898
(`FormalConjectures/ErdosProblems/270.lean`); only the category/AMS attributes, which belong to that
repository, are omitted.
-/

open Filter

namespace Erdos270

/-- The series $\sum_{n\geq 1} \frac{1}{(n+1)\cdots (n+f(n))}$, indexed from $0$. -/
noncomputable def series (f : ℕ → ℕ) : ℝ :=
  ∑' n : ℕ, (∏ i ∈ Finset.Icc (n + 2) (n + 1 + f (n + 1)), (i : ℝ))⁻¹

namespace Linear

open Finset

/-- `d n = ∏_{i=n+2}^{2n+2} i`. -/
def d (n : ℕ) : ℕ := ∏ i ∈ Icc (n + 2) (2 * n + 2), i

theorem d_mul_factorial (n : ℕ) : d n * (n + 1).factorial = (2 * n + 2).factorial := by
  have h1 : Icc (n + 2) (2 * n + 2) = Ico (n + 2) (2 * n + 2 + 1) := by
    ext x; simp only [mem_Icc, mem_Ico]; omega
  rw [d, h1, ← Finset.prod_Ico_id_eq_factorial, ← Finset.prod_Ico_id_eq_factorial, mul_comm,
    Finset.prod_Ico_consecutive _ (by omega) (by omega)]

theorem d_pos (n : ℕ) : 0 < d n :=
  Finset.prod_pos fun i hi => by simp only [mem_Icc] at hi; omega

theorem d_succ (n : ℕ) : d (n + 1) = d n * (2 * (2 * n + 3)) := by
  have h := d_mul_factorial (n + 1)
  have h0 := d_mul_factorial n
  have e1 : (2 * (n + 1) + 2).factorial = (2 * n + 4) * ((2 * n + 3) * (2 * n + 2).factorial) := by
    rw [show 2 * (n + 1) + 2 = (2 * n + 2) + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
  have e2 : (n + 1 + 1).factorial = (n + 2) * (n + 1).factorial := Nat.factorial_succ _
  rw [e1, e2, ← h0] at h
  have hf : 0 < (n + 1).factorial := Nat.factorial_pos _
  apply Nat.eq_of_mul_eq_mul_right (show 0 < (n + 2) * (n + 1).factorial by positivity)
  linear_combination h

theorem d_dvd {n N : ℕ} (h : n ≤ N) : d n ∣ d N := by
  induction N, h using Nat.le_induction with
  | base => exact dvd_rfl
  | succ N _ ih => rw [d_succ]; exact Dvd.dvd.mul_right ih _

theorem term_eq (n : ℕ) :
    (∏ i ∈ Icc (n + 2) (n + 1 + id (n + 1)), (i : ℝ))⁻¹ = 1 / (d n : ℝ) := by
  have : n + 1 + id (n + 1) = 2 * n + 2 := by simp; ring
  rw [this, one_div, d, Nat.cast_prod]

theorem b_le (n : ℕ) : 1 / (d n : ℝ) ≤ (1 / 2) ^ n := by
  induction n with
  | zero => norm_num [d]
  | succ n ih =>
    rw [d_succ, Nat.cast_mul, pow_succ]
    have hd : (0 : ℝ) < d n := by exact_mod_cast d_pos n
    rw [one_div, mul_inv, ← one_div]
    have : ((2 * (2 * n + 3) : ℕ) : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]; push_cast; nlinarith
    exact mul_le_mul ih this (by positivity) (by positivity)

theorem summable_b : Summable fun n => 1 / (d n : ℝ) :=
  Summable.of_nonneg_of_le (fun n => by positivity) b_le
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))

/-- Tail estimate: `1 / d (N+1+j) ≤ (1 / d N) * r^(j+1)` with `r = 1/(4N+6)`. -/
theorem tail_le (N j : ℕ) :
    1 / (d (N + 1 + j) : ℝ) ≤ 1 / (d N : ℝ) * (1 / (4 * N + 6)) ^ (j + 1) := by
  induction j with
  | zero =>
    rw [add_zero, d_succ, zero_add, pow_one, Nat.cast_mul, one_div, mul_inv, one_div, one_div]
    gcongr
    push_cast; linarith
  | succ j ih =>
    rw [show N + 1 + (j + 1) = (N + 1 + j) + 1 by ring, d_succ, Nat.cast_mul, one_div, mul_inv,
      ← one_div, pow_succ, ← mul_assoc]
    refine mul_le_mul ih ?_ (by positivity) (by positivity)
    rw [one_div]
    gcongr
    push_cast; linarith

end Linear

open Finset Linear in
/-- The case $f(n)=n$ has a positive answer, as observed by Crmarić and Kovač [Ko26]:
$\sum_{n\geq 1} n!/(2n)!$ is irrational. -/
theorem erdos_270.variants.linear : Irrational (series id) := by
  have hS : series id = ∑' n, 1 / (d n : ℝ) := by
    unfold series; exact tsum_congr term_eq
  rw [hS, irrational_iff_ne_rational]
  intro a b hb hab
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (|b| : ℝ) ≤ N := ⟨b.natAbs, by simp⟩
  set T := ∑' j, 1 / (d (j + (N + 1)) : ℝ) with hT
  have hsplit := (summable_b.sum_add_tsum_nat_add (N + 1)).symm
  -- integrality
  have hint : ∃ m : ℤ, (b : ℝ) * d N * T = m := by
    refine ⟨a * d N - ∑ n ∈ range (N + 1), b * ((d N / d n : ℕ) : ℤ), ?_⟩
    have h1 : (b : ℝ) * d N * (∑' n, 1 / (d n : ℝ)) = a * d N := by
      rw [hab]; field_simp
    rw [hsplit] at h1
    have hsum : ∑ n ∈ range (N + 1), (b : ℝ) * (((d N / d n : ℕ) : ℕ) : ℝ)
        = b * d N * ∑ n ∈ range (N + 1), 1 / (d n : ℝ) := by
      rw [mul_sum]
      refine sum_congr rfl fun n hn => ?_
      rw [Nat.cast_div (d_dvd (by simpa [Nat.lt_succ_iff] using hn))
        (by exact_mod_cast (d_pos n).ne')]
      ring
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_sum, Int.cast_natCast]
    rw [hsum, ← h1, hT]
    ring
  -- bounds on the tail
  have hd : (0 : ℝ) < d N := by exact_mod_cast d_pos N
  have hTpos : 0 < T :=
    (summable_b.comp_injective (add_left_injective (N + 1))).tsum_pos
      (fun n => le_of_lt (one_div_pos.2 (by exact_mod_cast d_pos _))) 0
      (one_div_pos.2 (by exact_mod_cast d_pos _))
  have hr : (0 : ℝ) < 1 / (4 * N + 6) := by positivity
  have hr1 : (1 : ℝ) / (4 * N + 6) < 1 := by
    rw [div_lt_one (by positivity)]; linarith [(N.cast_nonneg : (0 : ℝ) ≤ N)]
  have hTle : T ≤ 1 / (d N : ℝ) * (1 / (4 * N + 5)) := by
    have hgeo := (summable_geometric_of_lt_one hr.le hr1)
    calc T ≤ ∑' j, 1 / (d N : ℝ) * (1 / (4 * N + 6)) ^ (j + 1) := by
          refine Summable.tsum_le_tsum (fun j => ?_)
            (summable_b.comp_injective (add_left_injective (N + 1)))
            ((hgeo.mul_left (1 / (d N : ℝ) * (1 / (4 * N + 6)))).congr fun j => by ring)
          simpa [add_comm] using tail_le N j
      _ = 1 / (d N : ℝ) * (1 / (4 * N + 5)) := by
          rw [show (fun j => 1 / (d N : ℝ) * (1 / (4 * N + 6)) ^ (j + 1))
              = fun j => (1 / (d N : ℝ) * (1 / (4 * N + 6))) * (1 / (4 * N + 6)) ^ j by
              funext j; ring, tsum_mul_left, tsum_geometric_of_lt_one hr.le hr1]
          have h5 : (4 * (N : ℝ) + 5) ≠ 0 := by positivity
          have h6 : (4 * (N : ℝ) + 6) ≠ 0 := by positivity
          rw [show (1 : ℝ) - 1 / (4 * N + 6) = (4 * N + 5) / (4 * N + 6) by field_simp; ring,
            inv_div]
          field_simp
  obtain ⟨m, hm⟩ := hint
  have habs : |(m : ℝ)| < 1 := by
    rw [← hm, abs_mul, abs_mul, abs_of_pos hd, abs_of_pos hTpos]
    calc |(b : ℝ)| * d N * T ≤ |(b : ℝ)| * d N * (1 / (d N : ℝ) * (1 / (4 * N + 5))) := by
          gcongr
      _ = |(b : ℝ)| / (4 * N + 5) := by field_simp
      _ < 1 := by rw [div_lt_one (by positivity)]; linarith
  have hm0 : (m : ℝ) ≠ 0 := by
    rw [← hm]; exact mul_ne_zero (mul_ne_zero (by exact_mod_cast hb) hd.ne') hTpos.ne'
  have : m = 0 := by
    have h := abs_lt.1 (show |m| < 1 by exact_mod_cast habs)
    omega
  exact hm0 (by simp [this])

end Erdos270
