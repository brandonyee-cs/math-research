import FormalConjectures.ErdosProblems.«477»

/-!
# Erdős Problem 477: no complement of the squares (Sekanina)

`Erdos477.erdos_477.variants.S_sq`: there is no `A ⊆ ℤ` such that every integer is uniquely
`a + k²` with `a ∈ A`.

Proof. Suppose there were. If `a ≠ a'` in `A` and `a + s² = a' + t²`, the integer `a + s²` has two
representations; so no two distinct elements of `A` differ by a difference of two squares. Every odd
number and every multiple of `4` is such a difference, so distinct elements of `A` differ by
`2 (mod 4)`, and `A` has at most two elements. Then `min A - 1` has no representation at all.
-/

open Polynomial

namespace Erdos477SSq

theorem S_sq : type_of% Erdos477.erdos_477.variants.S_sq := by
  intro A
  by_contra H
  push Not at H
  have hf : ∀ k : ℤ, (X ^ 2 : ℤ[X]).eval k = k ^ 2 := fun k => by simp
  have mem : ∀ a k : ℤ, a ∈ A → ((a, k ^ 2) : ℤ × ℤ) ∈ A ×ˢ Set.range (X ^ 2 : ℤ[X]).eval :=
    fun a k ha => ⟨ha, k, hf k⟩
  have key : ∀ a ∈ A, ∀ a' ∈ A, ∀ s t : ℤ, a + s ^ 2 = a' + t ^ 2 → a = a' := by
    intro a ha a' ha' s t h
    obtain ⟨p, -, huniq⟩ := H (a + s ^ 2)
    have e1 := huniq (a, s ^ 2) ⟨mem a s ha, rfl⟩
    have e2 := huniq (a', t ^ 2) ⟨mem a' t ha', by simp [h]⟩
    exact (Prod.mk.inj (e1.trans e2.symm)).1
  have hmod : ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → (a - a') % 4 = 2 := by
    intro a ha a' ha' hne
    have h2 : (a - a') % 2 = 0 := by
      by_contra hodd
      obtain ⟨j, hj⟩ : ∃ j, a - a' = 2 * j + 1 := ⟨(a - a') / 2, by omega⟩
      exact hne (key a ha a' ha' j (j + 1) (by linear_combination hj))
    by_contra h4
    obtain ⟨m, hm⟩ : ∃ m, a - a' = 4 * m := ⟨(a - a') / 4, by omega⟩
    exact hne (key a ha a' ha' (m - 1) (m + 1) (by linear_combination hm))
  have nonrep : ∀ z : ℤ, (∀ a ∈ A, z < a) → False := by
    intro z hz
    obtain ⟨q, ⟨⟨hqA, k, hk⟩, hq⟩, -⟩ := H z
    simp only [hf] at hk
    have := hz _ hqA
    nlinarith [sq_nonneg k]
  obtain ⟨p, ⟨⟨hpA, -⟩, -⟩, -⟩ := H 0
  by_cases h1 : ∃ a1 ∈ A, a1 ≠ p.1
  · obtain ⟨a1, ha1, hne⟩ := h1
    apply nonrep (min p.1 a1 - 1)
    intro a ha
    by_cases e0 : a = p.1
    · omega
    by_cases e1 : a = a1
    · omega
    have := hmod a ha p.1 hpA e0
    have := hmod a1 ha1 p.1 hpA hne
    have := hmod a ha a1 ha1 e1
    omega
  · push Not at h1
    apply nonrep (p.1 - 1)
    intro a ha
    have := h1 a ha
    omega

/-- General quadratic case: `f = a X² + b X + c` with `a ≠ 0`, `b ≠ 0`, `a ∣ b`. Write `b = a m`, so
`f k - f j = a (k - j) (k + j + m)`. Two distinct elements of `A` congruent mod `4a` would differ by
some `f k - f j`, so `A` has at most `4|a|` elements; since `f` is bounded on one side, some integer
has no representation. -/
theorem degree_two :
    type_of% @Erdos477.erdos_477.variants.degree_two_dvd_condition_b_ne_zero := by
  intro a b c ha _hb hab
  obtain ⟨m, rfl⟩ := hab
  intro f A
  by_contra H
  push Not at H
  have hf : ∀ k : ℤ, f.eval k = a * k ^ 2 + a * m * k + c :=
    fun k => by simp [f]
  have key : ∀ x ∈ A, ∀ x' ∈ A, ∀ k j : ℤ,
      x + (a * k ^ 2 + a * m * k + c) = x' + (a * j ^ 2 + a * m * j + c) → x = x' := by
    intro x hx x' hx' k j h
    obtain ⟨p, -, huniq⟩ := H (x + (a * k ^ 2 + a * m * k + c))
    have e1 := huniq (x, a * k ^ 2 + a * m * k + c) ⟨⟨hx, k, hf k⟩, rfl⟩
    have e2 := huniq (x', a * j ^ 2 + a * m * j + c) ⟨⟨hx', j, hf j⟩, by simp [h]⟩
    exact (Prod.mk.inj (e1.trans e2.symm)).1
  -- distinct elements of `A` are incongruent mod `4a`
  have hcong : ∀ x ∈ A, ∀ x' ∈ A, ∀ u : ℤ, x - x' = 4 * a * u → x = x' := by
    intro x hx x' hx' u hu
    rcases Int.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
    · -- m = 2r: k - j = 2, k + j + m = 2u
      exact key x hx x' hx' (u - r - 1) (u - r + 1) (by subst hr; linear_combination hu)
    · -- m = 2r + 1: k - j = 1, k + j + m = 4u
      refine key x hx x' hx' (2 * u - r - 1) (2 * u - r) ?_
      subst hr; linear_combination hu
  -- hence `A` is finite
  have hN : 0 < 4 * |a| := by positivity
  have hinj : Set.InjOn (fun x : ℤ => x % (4 * |a|)) A := by
    intro x hx x' hx' h
    have h4 : (4 * |a|) ∣ x - x' := Int.ModEq.dvd h.symm
    obtain ⟨v, hv⟩ := h4
    rcases abs_choice a with h | h <;> rw [h] at hv
    · exact hcong x hx x' hx' v (by linarith)
    · exact hcong x hx x' hx' (-v) (by linarith)
  have hfin : A.Finite := by
    refine Set.Finite.of_finite_image ?_ hinj
    refine (Set.finite_Ico 0 (4 * |a|)).subset ?_
    rintro _ ⟨x, -, rfl⟩
    exact ⟨Int.emod_nonneg _ hN.ne', Int.emod_lt_of_pos _ hN⟩
  obtain ⟨p, ⟨⟨hpA, -⟩, -⟩, -⟩ := H 0
  have hne : hfin.toFinset.Nonempty := ⟨p.1, hfin.mem_toFinset.2 hpA⟩
  have hk : ∀ k : ℤ, 0 ≤ k ^ 2 + m * k + m ^ 2 := fun k => by nlinarith [sq_nonneg (2 * k + m)]
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · -- `a < 0`: `f ≤ c - a m²`; take `z` above everything
    set z := hfin.toFinset.max' hne + (c - a * m ^ 2) + 1
    obtain ⟨q, ⟨⟨hqA, k, hqk⟩, hq⟩, -⟩ := H z
    have h1 := hfin.toFinset.le_max' q.1 (hfin.mem_toFinset.2 hqA)
    simp only [hf] at hqk
    have : a * k ^ 2 + a * m * k + c ≤ c - a * m ^ 2 := by nlinarith [hk k]
    linarith
  · -- `a > 0`: `f ≥ c - a m²`; take `z` below everything
    set z := hfin.toFinset.min' hne + (c - a * m ^ 2) - 1
    obtain ⟨q, ⟨⟨hqA, k, hqk⟩, hq⟩, -⟩ := H z
    have h1 := hfin.toFinset.min'_le q.1 (hfin.mem_toFinset.2 hqA)
    simp only [hf] at hqk
    have : c - a * m ^ 2 ≤ a * k ^ 2 + a * m * k + c := by nlinarith [hk k]
    linarith

end Erdos477SSq

#print axioms Erdos477SSq.S_sq
#print axioms Erdos477SSq.degree_two
