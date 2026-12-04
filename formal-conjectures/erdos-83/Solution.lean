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
# Solution: Erdős Problem 83, the extremal family

Statement copied verbatim from google-deepmind/formal-conjectures at commit 2ece0898
(`FormalConjectures/ErdosProblems/83.lean`); only the category/AMS attributes, which belong to that
repository, are omitted.
-/

open Finset

namespace Erdos83

namespace Extremal

variable {n : ℕ}

/-- Number of elements of `A` in the first half. -/
def a (A : Finset (Fin (4 * n))) : ℕ := (A.filter fun i : Fin (4 * n) => i.val < 2 * n).card

/-- The half-swap. -/
def σ (i : Fin (4 * n)) : Fin (4 * n) :=
  if h : i.val < 2 * n then ⟨i + 2 * n, by omega⟩ else ⟨i - 2 * n, by omega⟩

theorem σ_invol : Function.Involutive (σ (n := n)) := by
  rintro ⟨i, hi⟩
  by_cases h : i < 2 * n
  · have h' : ¬ (i + 2 * n < 2 * n) := by omega
    simp only [σ, h, h', dite_true, dite_false]
    ext; simp
  · have h' : i - 2 * n < 2 * n := by omega
    simp only [σ, h, h', dite_true, dite_false]
    ext; simp; omega

theorem σ_lt (i : Fin (4 * n)) : ((σ i).val < 2 * n) ↔ ¬ (i.val < 2 * n) := by
  unfold σ; split_ifs with h <;> simp <;> omega

/-- The half-swap as an embedding. -/
def σe : Fin (4 * n) ↪ Fin (4 * n) := ⟨σ, σ_invol.injective⟩

theorem a_map (A : Finset (Fin (4 * n))) (hA : A.card = 2 * n) :
    a (A.map σe) = 2 * n - a A := by
  unfold a
  rw [filter_map, card_map]
  have h := card_filter_add_card_filter_not (s := A) (fun i : Fin (4 * n) => i.val < 2 * n)
  have e : (A.filter ((fun i : Fin (4 * n) => i.val < 2 * n) ∘ σe))
      = A.filter fun i : Fin (4 * n) => ¬ (i.val < 2 * n) := by
    ext i; rw [mem_filter, mem_filter]; exact and_congr_right fun _ => σ_lt i
  rw [e]
  omega

end Extremal

open Extremal in
/--
The bound in [erdős_83](https://www.erdosproblems.com/83) is attained by the family of all
subsets of $[4n]$ of size $2n$ containing at least $n+1$ elements from $[2n]$.
-/
theorem erdos_83.variants.extremal (n : ℕ) :
    ∃ F : Finset (Finset (Fin (4 * n))), (∀ A ∈ F, A.card = 2 * n) ∧
      (∀ A ∈ F, ∀ B ∈ F, 2 ≤ (A ∩ B).card) ∧
      F.card = ((4 * n).choose (2 * n) - (2 * n).choose n ^ 2) / 2 := by
  set P := (univ : Finset (Fin (4 * n))).powersetCard (2 * n)
  set F := P.filter fun A => n + 1 ≤ a A
  refine ⟨F, fun A hA => (mem_powersetCard.1 (mem_filter.1 hA).1).2, ?_, ?_⟩
  · -- intersections
    intro A hA B hB
    have hA' := (mem_filter.1 hA).2
    have hB' := (mem_filter.1 hB).2
    set X := A.filter fun i : Fin (4 * n) => i.val < 2 * n
    set Y := B.filter fun i : Fin (4 * n) => i.val < 2 * n
    have hL : (X ∪ Y).card ≤ 2 * n := by
      have : X ∪ Y ⊆ univ.filter fun i : Fin (4 * n) => i.val < 2 * n := by
        intro i hi
        rcases mem_union.1 hi with h | h <;> simp only [X, Y, mem_filter] at h <;>
          exact mem_filter.2 ⟨mem_univ _, h.2⟩
      refine (card_le_card this).trans ?_
      rw [Fin.card_filter_val_lt]; omega
    have hu := card_union_add_card_inter X Y
    have hsub : X ∩ Y ⊆ A ∩ B := inter_subset_inter (filter_subset _ _) (filter_subset _ _)
    have : 2 ≤ (X ∩ Y).card := by
      have : n + 1 ≤ X.card := hA'
      have : n + 1 ≤ Y.card := hB'
      omega
    exact this.trans (card_le_card hsub)
  · -- counting
    set F' := P.filter fun A => a A + 1 ≤ n
    set M := P.filter fun A => a A = n
    have hP : P.card = (4 * n).choose (2 * n) := by
      simp [P, card_powersetCard]
    have hsplit : F.card + F'.card + M.card = P.card := by
      have h1 : F.card + (P.filter fun A => ¬ (n + 1 ≤ a A)).card = P.card :=
        card_filter_add_card_filter_not _
      have h2 : F'.card + M.card = (P.filter fun A => ¬ (n + 1 ≤ a A)).card := by
        rw [← card_union_of_disjoint (disjoint_filter.2 fun A _ h h' => by omega)]
        congr 1; ext A; simp only [mem_union, mem_filter]
        by_cases hA : A ∈ P <;> simp only [hA, true_and, false_and, or_self] <;> omega
      omega
    have hFF' : F'.card = F.card := by
      refine card_bij (fun A _ => A.map σe) ?_ ?_ ?_
      · intro A hA
        obtain ⟨hAP, hAa⟩ := mem_filter.1 hA
        have hc := (mem_powersetCard.1 hAP).2
        refine mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, by rw [card_map, hc]⟩, ?_⟩
        rw [a_map A hc]
        have : a A ≤ 2 * n := hc ▸ card_filter_le A _
        omega
      · intro A _ B _ h
        exact map_injective _ h
      · intro B hB
        obtain ⟨hBP, hBa⟩ := mem_filter.1 hB
        have hc := (mem_powersetCard.1 hBP).2
        refine ⟨B.map σe, ?_, ?_⟩
        · refine mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, by rw [card_map, hc]⟩, ?_⟩
          rw [a_map B hc]
          have : a B ≤ 2 * n := hc ▸ card_filter_le B _
          omega
        · rw [map_map]
          conv_rhs => rw [← map_refl (s := B)]
          congr 1
          ext i
          exact congrArg Fin.val (σ_invol i)
    have hM : M.card = (2 * n).choose n ^ 2 := by
      set L := (univ : Finset (Fin (4 * n))).filter fun i : Fin (4 * n) => i.val < 2 * n
      set R := (univ : Finset (Fin (4 * n))).filter fun i : Fin (4 * n) => ¬ (i.val < 2 * n)
      have hLc : L.card = 2 * n := by rw [Fin.card_filter_val_lt]; omega
      have hRc : R.card = 2 * n := by
        have := card_filter_add_card_filter_not (s := (univ : Finset (Fin (4 * n))))
          fun i : Fin (4 * n) => i.val < 2 * n
        rw [card_univ, Fintype.card_fin] at this
        change L.card + R.card = 4 * n at this
        omega
      have : M.card = (L.powersetCard n ×ˢ R.powersetCard n).card := by
        refine card_bij' (fun A _ => (A.filter fun i : Fin (4 * n) => i.val < 2 * n,
            A.filter fun i : Fin (4 * n) => ¬ (i.val < 2 * n)))
          (fun XY _ => XY.1 ∪ XY.2) ?_ ?_ ?_ ?_
        · intro A hA
          obtain ⟨hAP, hAa⟩ := mem_filter.1 hA
          have hc := (mem_powersetCard.1 hAP).2
          have h := card_filter_add_card_filter_not (s := A) fun i : Fin (4 * n) => i.val < 2 * n
          change a A = n at hAa
          unfold a at hAa
          refine mem_product.2 ⟨mem_powersetCard.2 ⟨?_, hAa⟩, mem_powersetCard.2 ⟨?_, ?_⟩⟩
          · intro i hi; exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hi).2⟩
          · intro i hi; exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hi).2⟩
          · change (A.filter fun i : Fin (4 * n) => ¬ (i.val < 2 * n)).card = n
            omega
        · intro XY hXY
          obtain ⟨hX, hY⟩ := mem_product.1 hXY
          obtain ⟨hXL, hXc⟩ := mem_powersetCard.1 hX
          obtain ⟨hYR, hYc⟩ := mem_powersetCard.1 hY
          have hdisj : Disjoint XY.1 XY.2 := by
            rw [disjoint_left]; intro i hi hi'
            exact (mem_filter.1 (hYR hi')).2 (mem_filter.1 (hXL hi)).2
          have hfX : (XY.1 ∪ XY.2).filter (fun i : Fin (4 * n) => i.val < 2 * n) = XY.1 := by
            ext i; simp only [mem_filter, mem_union]
            constructor
            · rintro ⟨h | h, hi⟩
              · exact h
              · exact absurd hi (mem_filter.1 (hYR h)).2
            · intro h; exact ⟨Or.inl h, (mem_filter.1 (hXL h)).2⟩
          refine mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, ?_⟩, ?_⟩
          · rw [card_union_of_disjoint hdisj, hXc, hYc]; ring
          · change (Finset.filter _ _).card = n
            rw [hfX, hXc]
        · intro A _
          exact filter_union_filter_not_eq _ _
        · intro XY hXY
          obtain ⟨hX, hY⟩ := mem_product.1 hXY
          have hXL := (mem_powersetCard.1 hX).1
          have hYR := (mem_powersetCard.1 hY).1
          ext i
          · simp only [mem_filter, mem_union]
            constructor
            · rintro ⟨h | h, hi⟩
              · exact h
              · exact absurd hi (mem_filter.1 (hYR h)).2
            · intro h; exact ⟨Or.inl h, (mem_filter.1 (hXL h)).2⟩
          · simp only [mem_filter, mem_union]
            constructor
            · rintro ⟨h | h, hi⟩
              · exact absurd (mem_filter.1 (hXL h)).2 hi
              · exact h
            · intro h; exact ⟨Or.inr h, (mem_filter.1 (hYR h)).2⟩
      rw [this, card_product, card_powersetCard, card_powersetCard, hLc, hRc, sq]
    rw [← hP, ← hsplit, hFF', hM]
    omega

end Erdos83
