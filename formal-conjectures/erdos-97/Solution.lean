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
# Solution: Erdős Problem 97, three equidistant vertices (Danzer's polygon)

Definitions and statement copied verbatim from google-deepmind/formal-conjectures at commit
2ece0898: the notation `ℝ²` and `ConvexIndep` from `FormalConjecturesForMathlib/Geometry/2d.lean`,
and the `HasNEquidistant…` definitions and `erdos_97.variants.three_equidistant` from
`FormalConjectures/ErdosProblems/97.lean`. Only the category/AMS attributes, which belong to that
repository, are omitted; the statement's `sorry` proof body is reduced to `sorry`.
-/

scoped[EuclideanGeometry] notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open scoped EuclideanGeometry

namespace EuclideanGeometry

/-- `ConvexIndep S` means that `S` consists of extremal points of its convex hull,
i.e., the point set encloses a convex shape.
Also known as a "convex-independent set". -/
def ConvexIndep (S : Set ℝ²) : Prop :=
  ∀ a ∈ S, a ∉ convexHull ℝ (S \ {a})

end EuclideanGeometry

open EuclideanGeometry
open Real

namespace Erdos97

/--
A set of points $A$ has n equidistant points at $p$
if there exist at least $n$ other points in $A$ that are equidistant from $p$.
-/
def HasNEquidistantPointsAt (n : ℕ) (A : Finset ℝ²) (p : ℝ²) : Prop :=
  ∃ r : ℝ, r > 0 ∧ (A.filter fun q ↦ dist p q = r).card ≥ n

/--
A set of points $A$ has n equidistant points on a set of points $B$
if for every point in $B$, there exist at least $n$ other points in $A$ that are equidistant from it.
-/
def HasNEquidistantPointsOn (n : ℕ) (A : Finset ℝ²) (B : Finset ℝ²) : Prop :=
  ∀ p ∈ B, HasNEquidistantPointsAt n A p

/--
A set of points $A$ has n equidistant property
if for every point in $A$, there exist at least $n$ other points in $A$ that are equidistant from it.
-/
def HasNEquidistantProperty (n : ℕ) (A : Finset ℝ²) : Prop :=
  HasNEquidistantPointsOn n A A

/-! Proof: Danzer's nine points; see README.md. Every point has the form `(α √3, β)` with `α, β`
rational, so squared distances and the functionals `(x, y) ↦ s √3 x + q y` are rational on them. -/

namespace Danzer

theorem dist_pt (α β α' β' : ℝ) :
    dist (!₂[α * √3, β] : ℝ²) !₂[α' * √3, β'] = √(3 * (α - α') ^ 2 + (β - β') ^ 2) := by
  rw [EuclideanSpace.dist_eq]
  congr 1
  simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs]
  simp
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  linear_combination (α - α') ^ 2 * h3

theorem phi_pt (s q α β : ℝ) :
    s * √3 * (!₂[α * √3, β] : ℝ²) 0 + q * (!₂[α * √3, β] : ℝ²) 1 = 3 * s * α + q * β := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp
  linear_combination s * α * h3

theorem ne_pt {α β α' β' : ℝ} (h : α ≠ α' ∨ β ≠ β') :
    (!₂[α * √3, β] : ℝ²) ≠ !₂[α' * √3, β'] := by
  intro e
  have e0 := congrArg (fun p : ℝ² => p 0) e
  have e1 := congrArg (fun p : ℝ² => p 1) e
  simp at e0 e1
  rcases h with h | h
  · exact h e0
  · exact h e1

theorem not_mem_hull (S : Set ℝ²) (a : ℝ²) (s q : ℝ)
    (h : ∀ u ∈ S, s * √3 * u 0 + q * u 1 < s * √3 * a 0 + q * a 1) : a ∉ convexHull ℝ S := by
  intro ha
  have hlin : IsLinearMap ℝ fun u : ℝ² => s * √3 * u 0 + q * u 1 := by
    constructor
    · intro x y; simp; ring
    · intro c x; simp; ring
  have hc := convex_halfSpace_lt hlin (s * √3 * a 0 + q * a 1)
  have := convexHull_min (t := {w : ℝ² | s * √3 * w 0 + q * w 1 < s * √3 * a 0 + q * a 1})
    (fun u hu => h u hu) hc ha
  exact lt_irrefl _ (Set.mem_ofPred_eq.mp this)

end Danzer

open Danzer in
/--
Erdős originally conjectured this (in [Er46b]) with no 3 vertices equidistant,
but Danzer found a convex polygon on 9 points such that every vertex has three
vertices equidistant from it (but this distance depends on the vertex).
Danzer's construction is explained in [Er87b].
-/
theorem erdos_97.variants.three_equidistant :
    ∃ A : Finset ℝ², A.Nonempty ∧ ConvexIndep A ∧ HasNEquidistantProperty 3 A := by
  refine ⟨{(!₂[(-1 : ℝ) * √3, (-1 : ℝ)] : ℝ²), (!₂[(1 : ℝ) * √3, (-1 : ℝ)] : ℝ²), (!₂[(0 : ℝ) * √3, (2 : ℝ)] : ℝ²), (!₂[(-8991 / 10927 : ℝ) * √3, (-26503 / 10927 : ℝ)] : ℝ²), (!₂[(17747 / 10927 : ℝ) * √3, (-235 / 10927 : ℝ)] : ℝ²), (!₂[(-8756 / 10927 : ℝ) * √3, (26738 / 10927 : ℝ)] : ℝ²), (!₂[(-10753 / 18529 : ℝ) * √3, (-44665 / 18529 : ℝ)] : ℝ²), (!₂[(27709 / 18529 : ℝ) * √3, (6203 / 18529 : ℝ)] : ℝ²), (!₂[(-16956 / 18529 : ℝ) * √3, (38462 / 18529 : ℝ)] : ℝ²)}, by simp, ?_, ?_⟩
  · intro a ha
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine not_mem_hull _ _ (-1) (0) fun u ⟨hu, hne⟩ => ?_
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu hne
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact absurd rfl hne | (rw [phi_pt, phi_pt]; norm_num)
    · refine not_mem_hull _ _ (1) (-2) fun u ⟨hu, hne⟩ => ?_
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu hne
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact absurd rfl hne | (rw [phi_pt, phi_pt]; norm_num)
    · refine not_mem_hull _ _ (1) (3) fun u ⟨hu, hne⟩ => ?_
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu hne
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact absurd rfl hne | (rw [phi_pt, phi_pt]; norm_num)
    · refine not_mem_hull _ _ (-1) (-1) fun u ⟨hu, hne⟩ => ?_
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu hne
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact absurd rfl hne | (rw [phi_pt, phi_pt]; norm_num)
    · refine not_mem_hull _ _ (1) (-1) fun u ⟨hu, hne⟩ => ?_
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu hne
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact absurd rfl hne | (rw [phi_pt, phi_pt]; norm_num)
    · refine not_mem_hull _ _ (-1) (1) fun u ⟨hu, hne⟩ => ?_
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu hne
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact absurd rfl hne | (rw [phi_pt, phi_pt]; norm_num)
    · refine not_mem_hull _ _ (1) (-4) fun u ⟨hu, hne⟩ => ?_
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu hne
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact absurd rfl hne | (rw [phi_pt, phi_pt]; norm_num)
    · refine not_mem_hull _ _ (1) (2) fun u ⟨hu, hne⟩ => ?_
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu hne
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact absurd rfl hne | (rw [phi_pt, phi_pt]; norm_num)
    · refine not_mem_hull _ _ (-2) (1) fun u ⟨hu, hne⟩ => ?_
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu hne
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact absurd rfl hne | (rw [phi_pt, phi_pt]; norm_num)
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨√(12 : ℝ), by positivity, ?_⟩
      refine le_trans (le_of_eq (Finset.card_eq_three.2 ⟨(!₂[(1 : ℝ) * √3, (-1 : ℝ)] : ℝ²), (!₂[(0 : ℝ) * √3, (2 : ℝ)] : ℝ²),
        (!₂[(-8756 / 10927 : ℝ) * √3, (26738 / 10927 : ℝ)] : ℝ²), ne_pt (by norm_num), ne_pt (by norm_num), ne_pt (by norm_num), rfl⟩).symm)
        (Finset.card_le_card ?_)
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;>
        exact Finset.mem_filter.2 ⟨by simp only [Finset.mem_insert, Finset.mem_singleton, true_or,
          or_true], by rw [dist_pt]; congr 1; norm_num⟩
    · refine ⟨√(12 : ℝ), by positivity, ?_⟩
      refine le_trans (le_of_eq (Finset.card_eq_three.2 ⟨(!₂[(-1 : ℝ) * √3, (-1 : ℝ)] : ℝ²), (!₂[(0 : ℝ) * √3, (2 : ℝ)] : ℝ²),
        (!₂[(-8991 / 10927 : ℝ) * √3, (-26503 / 10927 : ℝ)] : ℝ²), ne_pt (by norm_num), ne_pt (by norm_num), ne_pt (by norm_num), rfl⟩).symm)
        (Finset.card_le_card ?_)
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;>
        exact Finset.mem_filter.2 ⟨by simp only [Finset.mem_insert, Finset.mem_singleton, true_or,
          or_true], by rw [dist_pt]; congr 1; norm_num⟩
    · refine ⟨√(12 : ℝ), by positivity, ?_⟩
      refine le_trans (le_of_eq (Finset.card_eq_three.2 ⟨(!₂[(-1 : ℝ) * √3, (-1 : ℝ)] : ℝ²), (!₂[(1 : ℝ) * √3, (-1 : ℝ)] : ℝ²),
        (!₂[(17747 / 10927 : ℝ) * √3, (-235 / 10927 : ℝ)] : ℝ²), ne_pt (by norm_num), ne_pt (by norm_num), ne_pt (by norm_num), rfl⟩).symm)
        (Finset.card_le_card ?_)
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;>
        exact Finset.mem_filter.2 ⟨by simp only [Finset.mem_insert, Finset.mem_singleton, true_or,
          or_true], by rw [dist_pt]; congr 1; norm_num⟩
    · refine ⟨√(259428 / 10927 : ℝ), by positivity, ?_⟩
      refine le_trans (le_of_eq (Finset.card_eq_three.2 ⟨(!₂[(17747 / 10927 : ℝ) * √3, (-235 / 10927 : ℝ)] : ℝ²), (!₂[(-8756 / 10927 : ℝ) * √3, (26738 / 10927 : ℝ)] : ℝ²),
        (!₂[(27709 / 18529 : ℝ) * √3, (6203 / 18529 : ℝ)] : ℝ²), ne_pt (by norm_num), ne_pt (by norm_num), ne_pt (by norm_num), rfl⟩).symm)
        (Finset.card_le_card ?_)
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;>
        exact Finset.mem_filter.2 ⟨by simp only [Finset.mem_insert, Finset.mem_singleton, true_or,
          or_true], by rw [dist_pt]; congr 1; norm_num⟩
    · refine ⟨√(259428 / 10927 : ℝ), by positivity, ?_⟩
      refine le_trans (le_of_eq (Finset.card_eq_three.2 ⟨(!₂[(-8991 / 10927 : ℝ) * √3, (-26503 / 10927 : ℝ)] : ℝ²), (!₂[(-8756 / 10927 : ℝ) * √3, (26738 / 10927 : ℝ)] : ℝ²),
        (!₂[(-16956 / 18529 : ℝ) * √3, (38462 / 18529 : ℝ)] : ℝ²), ne_pt (by norm_num), ne_pt (by norm_num), ne_pt (by norm_num), rfl⟩).symm)
        (Finset.card_le_card ?_)
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;>
        exact Finset.mem_filter.2 ⟨by simp only [Finset.mem_insert, Finset.mem_singleton, true_or,
          or_true], by rw [dist_pt]; congr 1; norm_num⟩
    · refine ⟨√(259428 / 10927 : ℝ), by positivity, ?_⟩
      refine le_trans (le_of_eq (Finset.card_eq_three.2 ⟨(!₂[(-8991 / 10927 : ℝ) * √3, (-26503 / 10927 : ℝ)] : ℝ²), (!₂[(17747 / 10927 : ℝ) * √3, (-235 / 10927 : ℝ)] : ℝ²),
        (!₂[(-10753 / 18529 : ℝ) * √3, (-44665 / 18529 : ℝ)] : ℝ²), ne_pt (by norm_num), ne_pt (by norm_num), ne_pt (by norm_num), rfl⟩).symm)
        (Finset.card_le_card ?_)
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;>
        exact Finset.mem_filter.2 ⟨by simp only [Finset.mem_insert, Finset.mem_singleton, true_or,
          or_true], by rw [dist_pt]; congr 1; norm_num⟩
    · refine ⟨√(379164 / 18529 : ℝ), by positivity, ?_⟩
      refine le_trans (le_of_eq (Finset.card_eq_three.2 ⟨(!₂[(0 : ℝ) * √3, (2 : ℝ)] : ℝ²), (!₂[(27709 / 18529 : ℝ) * √3, (6203 / 18529 : ℝ)] : ℝ²),
        (!₂[(-16956 / 18529 : ℝ) * √3, (38462 / 18529 : ℝ)] : ℝ²), ne_pt (by norm_num), ne_pt (by norm_num), ne_pt (by norm_num), rfl⟩).symm)
        (Finset.card_le_card ?_)
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;>
        exact Finset.mem_filter.2 ⟨by simp only [Finset.mem_insert, Finset.mem_singleton, true_or,
          or_true], by rw [dist_pt]; congr 1; norm_num⟩
    · refine ⟨√(379164 / 18529 : ℝ), by positivity, ?_⟩
      refine le_trans (le_of_eq (Finset.card_eq_three.2 ⟨(!₂[(-1 : ℝ) * √3, (-1 : ℝ)] : ℝ²), (!₂[(-10753 / 18529 : ℝ) * √3, (-44665 / 18529 : ℝ)] : ℝ²),
        (!₂[(-16956 / 18529 : ℝ) * √3, (38462 / 18529 : ℝ)] : ℝ²), ne_pt (by norm_num), ne_pt (by norm_num), ne_pt (by norm_num), rfl⟩).symm)
        (Finset.card_le_card ?_)
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;>
        exact Finset.mem_filter.2 ⟨by simp only [Finset.mem_insert, Finset.mem_singleton, true_or,
          or_true], by rw [dist_pt]; congr 1; norm_num⟩
    · refine ⟨√(379164 / 18529 : ℝ), by positivity, ?_⟩
      refine le_trans (le_of_eq (Finset.card_eq_three.2 ⟨(!₂[(1 : ℝ) * √3, (-1 : ℝ)] : ℝ²), (!₂[(-10753 / 18529 : ℝ) * √3, (-44665 / 18529 : ℝ)] : ℝ²),
        (!₂[(27709 / 18529 : ℝ) * √3, (6203 / 18529 : ℝ)] : ℝ²), ne_pt (by norm_num), ne_pt (by norm_num), ne_pt (by norm_num), rfl⟩).symm)
        (Finset.card_le_card ?_)
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;>
        exact Finset.mem_filter.2 ⟨by simp only [Finset.mem_insert, Finset.mem_singleton, true_or,
          or_true], by rw [dist_pt]; congr 1; norm_num⟩

end Erdos97
