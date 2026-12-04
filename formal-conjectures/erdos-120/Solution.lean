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
# Solution: Erdős Problem 120, finite case (Steinhaus)

Definition and statement copied verbatim from google-deepmind/formal-conjectures at commit
2ece0898 (`FormalConjectures/ErdosProblems/120.lean`); only the category/AMS attributes, which belong
to that repository, are omitted.
-/

open MeasureTheory Filter Topology Set
open scoped symmDiff

namespace SteinhausFinite

/-- A measurable set of positive measure has a bounded measurable subset of positive finite
measure. -/
theorem exists_bounded_pos {E : Set ℝ} (hE : MeasurableSet E) (hpos : 0 < volume E) :
    ∃ E' ⊆ E, MeasurableSet E' ∧ 0 < volume E' ∧ volume E' ≠ ⊤ := by
  by_contra h
  push Not at h
  have hnull : ∀ n : ℕ, volume (E ∩ Icc (-(n : ℝ)) n) = 0 := by
    intro n
    by_contra hn
    have hfin : volume (E ∩ Icc (-(n : ℝ)) n) ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp [Real.volume_Icc]) (measure_mono inter_subset_right)
    exact absurd (h _ inter_subset_left (hE.inter measurableSet_Icc) (pos_iff_ne_zero.2 hn)) hfin
  have hU : E = ⋃ n : ℕ, E ∩ Icc (-(n : ℝ)) n := by
    ext y
    simp only [mem_iUnion, mem_inter_iff, mem_Icc]
    constructor
    · intro hy
      obtain ⟨n, hn⟩ := exists_nat_ge |y|
      exact ⟨n, hy, by constructor <;> linarith [neg_abs_le y, le_abs_self y]⟩
    · rintro ⟨_, hy, _⟩; exact hy
  have : volume E = 0 := by rw [hU]; exact measure_iUnion_null hnull
  exact absurd this hpos.ne'

/-- The translation family `t ↦ (y ↦ y + t * x)` as a continuous map into `C(ℝ, ℝ)`. -/
def shift (x : ℝ) : C(ℝ, C(ℝ, ℝ)) :=
  ContinuousMap.curry ⟨fun p : ℝ × ℝ => p.2 + p.1 * x, by fun_prop⟩

theorem shift_apply (x t y : ℝ) : shift x t y = y + t * x := rfl

theorem shift_zero (x : ℝ) : shift x 0 = ContinuousMap.id ℝ := by
  ext y; simp [shift_apply]

theorem tendsto_shift (x : ℝ) {E : Set ℝ} (hE : MeasurableSet E) (hfin : volume E ≠ ⊤) :
    Tendsto (fun t => volume ((shift x t ⁻¹' E) ∆ E)) (𝓝 0) (𝓝 0) := by
  have h := tendsto_measure_symmDiff_preimage_nhds_zero (μ := volume) (ν := volume)
    (l := 𝓝 (0 : ℝ)) (f := fun t => shift x t) (g := ContinuousMap.id ℝ) (s := E)
    (by rw [← shift_zero]; exact (shift x).continuous.tendsto 0)
    (Eventually.of_forall fun t => measurePreserving_add_right volume (t * x))
    (MeasurePreserving.id volume) hE.nullMeasurableSet hfin
  simpa using h

theorem main {A : Set ℝ} (hA : A.Finite) {E : Set ℝ} (hE : MeasurableSet E)
    (hpos : 0 < volume E) : ∃ a b : ℝ, a ≠ 0 ∧ (fun x => a * x + b) '' A ⊆ E := by
  obtain ⟨E', hE'E, hE', hpos', hfin'⟩ := exists_bounded_pos hE hpos
  set F := hA.toFinset
  set δ : ENNReal := volume E' / (2 * (F.card + 1)) with hδ
  have hδpos : 0 < δ := ENNReal.div_pos hpos'.ne' (ENNReal.mul_ne_top (by simp) (by simp))
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ F, volume ((shift x t ⁻¹' E') ∆ E') < δ := by
    rw [Finset.eventually_all]
    intro x _
    exact (tendsto_shift x hE' hfin').eventually (gt_mem_nhds hδpos)
  obtain ⟨t, ht, ht0⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : {t : ℝ | t ≠ 0} ∈ 𝓝[≠] 0)).exists
  -- `E'` is not covered by the bad sets.
  have hcover : ¬ E' ⊆ ⋃ x ∈ F, E' \ (shift x t ⁻¹' E') := by
    intro hsub
    have h1 : volume E' ≤ ∑ x ∈ F, volume (E' \ (shift x t ⁻¹' E')) :=
      (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
    have h2 : ∑ x ∈ F, volume (E' \ (shift x t ⁻¹' E')) ≤ ∑ _x ∈ F, δ := by
      refine Finset.sum_le_sum fun x hx => le_of_lt (lt_of_le_of_lt ?_ (ht x hx))
      exact measure_mono (by rw [symmDiff_comm]; exact subset_union_left)
    have h3 : ∑ _x ∈ F, δ < volume E' := by
      have hc : (F.card : ENNReal) < 2 * (F.card + 1) := by
        calc (F.card : ENNReal) < F.card + 1 := ENNReal.lt_add_right (by simp) one_ne_zero
          _ ≤ 2 * (F.card + 1) := by rw [two_mul]; exact le_add_self
      rw [Finset.sum_const, nsmul_eq_mul, hδ, ← mul_div_assoc,
        ENNReal.div_lt_iff (Or.inl (by simp)) (Or.inl (ENNReal.mul_ne_top (by simp) (by simp))),
        mul_comm (volume E')]
      exact ENNReal.mul_lt_mul_left hpos'.ne' hfin' hc
    exact absurd (h1.trans h2) (not_le.2 h3)
  obtain ⟨b, hbE, hb⟩ := not_subset.1 hcover
  refine ⟨t, b, ht0, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hxF : x ∈ F := hA.mem_toFinset.2 hx
  simp only [mem_iUnion, Set.mem_sdiff, not_exists, not_and, not_not] at hb
  have := hb x hxF hbE
  rw [mem_preimage, shift_apply] at this
  exact hE'E (by simpa [add_comm, mul_comm] using this)

end SteinhausFinite

open Set MeasureTheory

namespace Erdos120

/--
There exists a set $E \subseteq \mathbb{R}$, dependent on set $A \subseteq \mathbb{R}$,
of positive measure which does not contain any set of the shape $a * A + b$
for some $a,b \in \mathbb{R}$ and $a \neq 0$?
-/
def Erdos120For (A : Set ℝ) : Prop := ∃ E : Set ℝ,
  MeasurableSet E ∧ 0 < volume E ∧ ∀ a b : ℝ, a ≠ 0 → ¬ .image (fun x => a * x + b) A ⊆ E

/--
Steinhaus [St20] has proved Erdős 120 to be false whenever $A$ is a finite set.
-/
theorem erdos_120.variants.finite_set {A : Set ℝ} (h : A.Finite) : ¬ Erdos120For A := by
  rintro ⟨E, hE, hpos, hno⟩
  obtain ⟨a, b, ha, hsub⟩ := SteinhausFinite.main h hE hpos
  exact hno a b ha hsub

end Erdos120
