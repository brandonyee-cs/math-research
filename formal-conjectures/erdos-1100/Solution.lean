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
# Solution: Erdős Problem 1100, `τ⊥(n) = ω(n)` for every number of prime factors

Definition and statement copied verbatim from google-deepmind/formal-conjectures at commit 2ece0898
(`FormalConjectures/ErdosProblems/1100.lean`); only the category/AMS attributes, which belong to that
repository, are omitted. `open scoped ArithmeticFunction.omega` supplies the notation `ω`, which
upstream is available through `FormalConjecturesUtil`.
-/

open Filter Asymptotics
open scoped ArithmeticFunction.omega

namespace Erdos1100

/-- $\tau_\perp(n)$ is the number of indices $i$ such that the divisors $d_i<d_{i+1}$ of $n$ that
are consecutive in increasing order are coprime. As in `Erdos1099`, `Nat.nth (· ∣ n) i` is the
$(i+1)$-th smallest divisor of `n` (counting from $0$), and `i` runs over the $\tau(n)-1$ pairs of
consecutive divisors. For $n = 0$ and $n = 1$ there are no such pairs and the value is $0$. -/
noncomputable def tauPerp (n : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin (n.divisors.card - 1) ↦
    Nat.Coprime (Nat.nth (· ∣ n) i) (Nat.nth (· ∣ n) ((i : ℕ) + 1))).card


namespace EqOmega

open Finset

/-- Upstream `erdos_1100.variants.omega_le` (proved in formal-conjectures), copied verbatim
under a new name. -/
theorem omega_le : ∀ n : ℕ, 0 < n → ω n ≤ tauPerp n := by
  intro n hn
  have hf : (Set.ofPred (· ∣ n)).Finite :=
    (Set.finite_Iic n).subset fun d hd => Nat.le_of_dvd hn hd
  have hcard : hf.toFinset.card = n.divisors.card := by
    congr 1
    ext d
    simp [hn.ne']
  have hω : ω n = n.primeFactors.card := by
    rw [ArithmeticFunction.cardDistinctFactors_apply, ← List.card_toFinset]
    rfl
  rw [hω]
  -- Each prime factor `p` is the upper member of a coprime pair of consecutive divisors: the
  -- divisor just below `p` is smaller than `p`, hence coprime to it.
  let S := Finset.univ.filter fun i : Fin (n.divisors.card - 1) ↦
    Nat.Coprime (Nat.nth (· ∣ n) i) (Nat.nth (· ∣ n) ((i : ℕ) + 1))
  have hsub : n.primeFactors ⊆
      S.image fun i : Fin (n.divisors.card - 1) => Nat.nth (· ∣ n) ((i : ℕ) + 1) := by
    intro p hp
    obtain ⟨hpp, hpn, -⟩ := Nat.mem_primeFactors.mp hp
    set j := Nat.count (· ∣ n) p with hj
    have h1 : 1 ≤ j := by
      have := Nat.count_strict_mono (p := (· ∣ n)) (one_dvd n) hpp.one_lt
      omega
    have hlt : j < hf.toFinset.card := Nat.count_lt_card hf hpn
    have hnth : Nat.nth (· ∣ n) (j - 1 + 1) = p := by
      rw [Nat.sub_add_cancel h1, hj, Nat.nth_count (p := (· ∣ n)) hpn]
    have hbelow : Nat.nth (· ∣ n) (j - 1) < p := by
      have := Nat.nth_lt_nth_of_lt_card hf (Nat.sub_lt h1 one_pos) hlt
      rwa [hj, Nat.nth_count (p := (· ∣ n)) hpn, ← hj] at this
    have hdvd : Nat.nth (· ∣ n) (j - 1) ∣ n := Nat.nth_mem_of_lt_card hf (by omega)
    have hpos : 0 < Nat.nth (· ∣ n) (j - 1) := Nat.pos_of_dvd_of_pos hdvd hn
    refine Finset.mem_image.mpr ⟨⟨j - 1, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hnth⟩
    show Nat.Coprime (Nat.nth (· ∣ n) (j - 1)) (Nat.nth (· ∣ n) (j - 1 + 1))
    rw [hnth]
    exact ((Nat.Prime.coprime_iff_not_dvd hpp).mpr (Nat.not_dvd_of_pos_of_lt hpos hbelow)).symm
  calc n.primeFactors.card
      ≤ (S.image fun i : Fin (n.divisors.card - 1) => Nat.nth (· ∣ n) ((i : ℕ) + 1)).card :=
        Finset.card_le_card hsub
    _ ≤ S.card := Finset.card_image_le
    _ = tauPerp n := rfl

/-- Superincreasing sets of primes. -/
def SI (P : Finset ℕ) : Prop :=
  (∀ q ∈ P, q.Prime) ∧ ∀ q ∈ P, ∏ r ∈ P.filter (· < q), r < q

theorem exists_SI (k : ℕ) : ∃ P : Finset ℕ, P.card = k ∧ SI P := by
  induction k with
  | zero => exact ⟨∅, rfl, by simp [SI]⟩
  | succ k ih =>
    obtain ⟨P, hcard, hpr, hsi⟩ := ih
    obtain ⟨q, hq, hqp⟩ := Nat.exists_infinite_primes (∏ r ∈ P, r + 1)
    have hlt : ∀ r ∈ P, r < q := fun r hr =>
      lt_of_le_of_lt (Nat.le_of_dvd (prod_pos fun s hs => (hpr s hs).pos) (dvd_prod_of_mem _ hr))
        (by omega)
    have hqP : q ∉ P := fun h => (lt_irrefl q) (hlt q h)
    refine ⟨insert q P, by rw [card_insert_of_notMem hqP, hcard], ?_, ?_⟩
    · intro r hr
      rcases mem_insert.1 hr with rfl | hr
      · exact hqp
      · exact hpr r hr
    · intro r hr
      rcases mem_insert.1 hr with rfl | hr
      · have : (insert r P).filter (· < r) = P := by
          ext s; simp only [mem_filter, mem_insert]
          constructor
          · rintro ⟨rfl | hs, hlt'⟩
            · exact absurd hlt' (lt_irrefl _)
            · exact hs
          · intro hs; exact ⟨Or.inr hs, hlt s hs⟩
        rw [this]; omega
      · have : (insert q P).filter (· < r) = P.filter (· < r) := by
          rw [filter_insert, if_neg (not_lt.2 (hlt r hr).le)]
        rw [this]; exact hsi r hr

variable {P : Finset ℕ}

theorem prod_pos' (hP : SI P) (T : Finset ℕ) (hT : T ⊆ P) : 0 < ∏ r ∈ T, r :=
  prod_pos fun s hs => (hP.1 s (hT hs)).pos

/-- Products over subsets of `P` are monotone in the subset. -/
theorem prod_le_prod_of_subset' (hP : SI P) {T U : Finset ℕ} (hTU : T ⊆ U) (hU : U ⊆ P) :
    ∏ r ∈ T, r ≤ ∏ r ∈ U, r :=
  Finset.prod_le_prod_of_subset_of_one_le' hTU fun s hs _ => (hP.1 s (hU hs)).one_lt.le

/-- If `x = ∏ T`, `y = ∏ U` with `T, U ⊆ P` disjoint, `x < y` and `|U| ≥ 2`, then the largest
element `q` of `U` satisfies `x < q < y`. -/
theorem between (hP : SI P) {T U : Finset ℕ} (hT : T ⊆ P) (hU : U ⊆ P) (hTU : Disjoint T U)
    (hxy : ∏ r ∈ T, r < ∏ r ∈ U, r) (hU2 : 1 < U.card) :
    ∃ q ∈ U, ∏ r ∈ T, r < q ∧ q < ∏ r ∈ U, r := by
  have hUne : U.Nonempty := card_pos.1 (by omega)
  set q := U.max' hUne
  have hqU : q ∈ U := max'_mem _ _
  refine ⟨q, hqU, ?_, ?_⟩
  · -- every element of `T` is below `q`
    have hTq : T ⊆ P.filter (· < q) := by
      intro r hr
      refine mem_filter.2 ⟨hT hr, ?_⟩
      by_contra hge
      push Not at hge
      have hne : r ≠ q := fun h => disjoint_left.1 hTU hr (h ▸ hqU)
      have hgt : q < r := lt_of_le_of_ne hge (Ne.symm hne)
      -- then `∏ U ≤ ∏_{s < r} s < r ≤ ∏ T`
      have hU' : U ⊆ P.filter (· < r) := fun s hs =>
        mem_filter.2 ⟨hU hs, lt_of_le_of_lt (le_max' _ _ hs) hgt⟩
      have h1 := prod_le_prod_of_subset' hP hU' (filter_subset _ _)
      have h2 := hP.2 r (hT hr)
      have h3 : r ≤ ∏ s ∈ T, s :=
        Nat.le_of_dvd (prod_pos' hP T hT) (dvd_prod_of_mem _ hr)
      omega
    exact lt_of_le_of_lt (prod_le_prod_of_subset' hP hTq (filter_subset _ _)) (hP.2 q (hU hqU))
  · -- `U` has another element, which is at least `2`
    obtain ⟨s, hs, hsq⟩ := exists_mem_ne hU2 q
    have h := prod_le_prod_of_subset' hP (show {q, s} ⊆ U by
      intro x hx; rcases mem_insert.1 hx with rfl | hx
      · exact hqU
      · rw [mem_singleton.1 hx]; exact hs) hU
    rw [prod_pair (Ne.symm hsq)] at h
    have hs2 := (hP.1 s (hU hs)).two_le
    have hq2 := (hP.1 q (hU hqU)).two_le
    nlinarith

end EqOmega

open Finset EqOmega in
/--
There is equality $\tau_\perp(n)=\omega(n)$ for infinitely many $n$: Erdős and Hall [ErHa78, p. 480]
note equality when $n=p_1\cdots p_k$ and $p_i>p_1\cdots p_{i-1}$ for $2\leq i\leq k$. Such $n$
exist for every $k$, which we state.
-/
theorem erdos_1100.variants.eq_omega (k : ℕ) :
    ∃ n : ℕ, Squarefree n ∧ ω n = k ∧ tauPerp n = k := by
  obtain ⟨P, hcard, hP⟩ := exists_SI k
  set n := ∏ r ∈ P, r with hn_def
  have hpos : 0 < n := prod_pos' hP P subset_rfl
  have hpf : n.primeFactors = P := Nat.primeFactors_prod hP.1
  have hsq : Squarefree n := by
    rw [hn_def]
    refine Finset.squarefree_prod_of_pairwise_isCoprime ?_ fun r hr => (hP.1 r hr).squarefree
    intro a ha b hb hab
    exact Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (hP.1 a ha) (hP.1 b hb)).2 hab)
  have hω : ArithmeticFunction.cardDistinctFactors n = k := by
    rw [ArithmeticFunction.cardDistinctFactors_apply, ← List.card_toFinset]
    change n.primeFactors.card = k
    rw [hpf, hcard]
  refine ⟨n, hsq, hω, le_antisymm ?_ (hω ▸ EqOmega.omega_le n hpos)⟩
  -- upper bound
  have hf : (Set.ofPred (· ∣ n)).Finite :=
    (Set.finite_Iic n).subset fun d hd => Nat.le_of_dvd hpos hd
  have hcardd : hf.toFinset.card = n.divisors.card := by
    congr 1; ext d; simp [hpos.ne']
  -- a divisor of `n` is the product of its prime factors, a subset of `P`
  have hdiv : ∀ d, d ∣ n → d = ∏ r ∈ d.primeFactors, r ∧ d.primeFactors ⊆ P := fun d hd =>
    ⟨(Nat.prod_primeFactors_of_squarefree (hsq.squarefree_of_dvd hd)).symm,
      hpf ▸ Nat.primeFactors_mono hd hpos.ne'⟩
  -- the key lemma: the upper member of a coprime consecutive pair is prime
  have key : ∀ i : ℕ, i + 1 < n.divisors.card →
      Nat.Coprime (Nat.nth (· ∣ n) i) (Nat.nth (· ∣ n) (i + 1)) →
      (Nat.nth (· ∣ n) (i + 1)).Prime := by
    intro i hi hcop
    set x := Nat.nth (· ∣ n) i
    set y := Nat.nth (· ∣ n) (i + 1)
    have hx : x ∣ n := Nat.nth_mem_of_lt_card hf (by omega)
    have hy : y ∣ n := Nat.nth_mem_of_lt_card hf (by omega)
    have hxy : x < y := Nat.nth_lt_nth_of_lt_card hf (Nat.lt_succ_self i) (by omega)
    obtain ⟨hxe, hxP⟩ := hdiv x hx
    obtain ⟨hye, hyP⟩ := hdiv y hy
    have hdisj : Disjoint x.primeFactors y.primeFactors :=
      Nat.Coprime.disjoint_primeFactors hcop
    by_contra hnp
    have hy1 : 1 < y.primeFactors.card := by
      by_contra hle
      push Not at hle
      interval_cases h : y.primeFactors.card
      · rw [card_eq_zero] at h
        rw [h, prod_empty] at hye
        have : 0 < x := Nat.pos_of_dvd_of_pos hx hpos
        omega
      · obtain ⟨p, hp⟩ := card_eq_one.1 h
        rw [hp, prod_singleton] at hye
        exact hnp (hye ▸ Nat.prime_of_mem_primeFactors (hp ▸ mem_singleton_self p))
    rw [hxe, hye] at hxy
    obtain ⟨q, hqU, hxq, hqy⟩ := between hP hxP hyP hdisj hxy hy1
    rw [← hxe] at hxq
    rw [← hye] at hqy
    -- `q` is a divisor of `n` strictly between `x` and `y`
    have hqn : q ∣ n := Nat.dvd_of_mem_primeFactors (hpf ▸ hyP hqU)
    have hcq : Nat.count (· ∣ n) q < hf.toFinset.card := Nat.count_lt_card hf hqn
    have hnq : Nat.nth (· ∣ n) (Nat.count (· ∣ n) q) = q := Nat.nth_count hqn
    rcases lt_or_ge i (Nat.count (· ∣ n) q) with h | h
    · have : y ≤ q := by
        rw [← hnq]
        rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt h) with h' | h'
        · exact (Nat.nth_lt_nth_of_lt_card hf h' hcq).le
        · rw [← h']
      omega
    · have : q ≤ x := by
        rw [← hnq]
        rcases Nat.lt_or_eq_of_le h with h' | h'
        · exact (Nat.nth_lt_nth_of_lt_card hf h' (by omega)).le
        · rw [h']
      omega
  -- inject the coprime indices into the prime factors
  let S := Finset.univ.filter fun i : Fin (n.divisors.card - 1) ↦
    Nat.Coprime (Nat.nth (· ∣ n) i) (Nat.nth (· ∣ n) ((i : ℕ) + 1))
  change S.card ≤ k
  have hmaps : ∀ i ∈ S, Nat.nth (· ∣ n) ((i : ℕ) + 1) ∈ n.primeFactors := by
    intro i hi
    have hi' := (mem_filter.1 hi).2
    exact Nat.mem_primeFactors.2 ⟨key i (by omega) hi',
      Nat.nth_mem_of_lt_card hf (by have := i.2; omega), hpos.ne'⟩
  have hinj : Set.InjOn (fun i : Fin (n.divisors.card - 1) => Nat.nth (· ∣ n) ((i : ℕ) + 1)) S := by
    intro i _ j _ hij
    have hi := i.2
    have hj := j.2
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact absurd hij (Nat.nth_lt_nth_of_lt_card hf (by omega) (by omega)).ne
    · exact absurd hij (Nat.nth_lt_nth_of_lt_card hf (by omega) (by omega)).ne'
  calc S.card ≤ n.primeFactors.card := card_le_card_of_injOn _ hmaps hinj
    _ = k := by rw [hpf, hcard]

end Erdos1100
