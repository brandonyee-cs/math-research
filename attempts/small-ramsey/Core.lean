import Mathlib

open SimpleGraph Finset

namespace RamseyCore

def IsGraphRamsey (n k l : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n), ¬ (G.CliqueFree k ∧ (Gᶜ).CliqueFree l)

theorem IsGraphRamsey.symm {n k l : ℕ} (h : IsGraphRamsey n k l) : IsGraphRamsey n l k := by
  intro G hG
  exact h Gᶜ ⟨hG.2, by simpa using hG.1⟩

/-- An `n`-clique of `K.comap f` maps to an `n`-clique of `K`. -/
theorem isNClique_map_of_comap {V W : Type*} [DecidableEq W] (K : SimpleGraph W) (f : V ↪ W)
    {m : ℕ} {t : Finset V} (ht : (K.comap f).IsNClique m t) : K.IsNClique m (t.map f) := by
  refine ⟨?_, by rw [card_map]; exact ht.card_eq⟩
  intro x hx y hy hxy
  simp only [coe_map, Set.mem_image, mem_coe] at hx hy
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  exact ht.1 ha hb (fun hab => hxy (by rw [hab]))

/-- Transfer `IsGraphRamsey n k l` to any set of at least `n` vertices of any graph. -/
theorem IsGraphRamsey.of_card {n k l : ℕ} (h : IsGraphRamsey n k l) {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (s : Finset V) (hs : n ≤ s.card) :
    (∃ t ⊆ s, G.IsNClique k t) ∨ (∃ t ⊆ s, Gᶜ.IsNClique l t) := by
  obtain ⟨u, hus, hu⟩ := exists_subset_card_eq hs
  subst hu
  let e : Fin u.card ↪ V := (u.equivFin.symm.toEmbedding).trans (Function.Embedding.subtype _)
  have he : ∀ i, e i ∈ u := fun i => (u.equivFin.symm i).2
  have hsub : ∀ t : Finset (Fin u.card), t.map e ⊆ s := by
    intro t x hx
    obtain ⟨i, -, rfl⟩ := mem_map.1 hx
    exact hus (he i)
  have hc : (G.comap e)ᶜ = Gᶜ.comap e := by
    ext a b
    simp [e.injective.ne_iff]
  by_contra hne
  push Not at hne
  refine h (G.comap e) ⟨?_, ?_⟩
  · intro t ht
    exact hne.1 _ (hsub t) (isNClique_map_of_comap G e ht)
  · intro t ht
    rw [hc] at ht
    exact hne.2 _ (hsub t) (isNClique_map_of_comap Gᶜ e ht)

theorem not_cliqueFree_of_isNClique {V : Type*} {G : SimpleGraph V} {m : ℕ} {t : Finset V}
    (ht : G.IsNClique m t) : ¬ G.CliqueFree m := fun hf => hf t ht

theorem one_left (l : ℕ) : IsGraphRamsey 1 1 l := by
  intro G hG
  exact (cliqueFree_one.1 hG.1).false 0

theorem one_right (k : ℕ) : IsGraphRamsey 1 k 1 := (one_left k).symm

/-- The neighbourhood recurrence `R(k+1, l+1) ≤ R(k, l+1) + R(k+1, l)`. -/
theorem add {a b k l : ℕ} (ha : IsGraphRamsey a k (l + 1)) (hb : IsGraphRamsey b (k + 1) l)
    (hab : 0 < a + b) : IsGraphRamsey (a + b) (k + 1) (l + 1) := by
  classical
  intro G ⟨hk, hl⟩
  let v : Fin (a + b) := ⟨0, hab⟩
  let N := G.neighborFinset v
  let M := (univ.erase v) \ N
  have hcard : N.card + M.card = a + b - 1 := by
    have hN : N ⊆ univ.erase v := by
      intro x hx
      simp only [N, mem_neighborFinset] at hx
      exact mem_erase.2 ⟨hx.ne.symm, mem_univ _⟩
    rw [card_sdiff_of_subset hN, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    have := card_le_card hN
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at this
    omega
  rcases (show a ≤ N.card ∨ b ≤ M.card by omega) with hN | hM
  · rcases ha.of_card G N hN with ⟨t, htN, ht⟩ | ⟨t, htN, ht⟩
    · refine hk _ (ht.insert (a := v) fun x hx => ?_)
      have := htN hx
      simpa [N] using this
    · exact hl t ht
  · rcases hb.of_card G M hM with ⟨t, htM, ht⟩ | ⟨t, htM, ht⟩
    · exact hk t ht
    · refine hl _ (ht.insert (a := v) fun x hx => ?_)
      have := htM hx
      simp only [M, N, mem_sdiff, mem_erase, mem_neighborFinset, mem_univ, and_true] at this
      exact ⟨this.1.symm, this.2⟩

theorem two_left : ∀ l, IsGraphRamsey (l + 1) 2 (l + 1)
  | 0 => one_right 2
  | l + 1 => by
    have := add (one_left (l + 2)) (two_left l) (by omega)
    simpa [add_comm] using this

theorem r33 : IsGraphRamsey 6 3 3 := add (two_left 2) (two_left 2).symm (by omega)

theorem r34_10 : IsGraphRamsey 10 3 4 := add (two_left 3) r33 (by omega)

/-- Parity improvement: `R(3,4) ≤ 9`. -/
theorem r34 : IsGraphRamsey 9 3 4 := by
  classical
  intro G ⟨h3, h4⟩
  have hdeg : ∀ v, G.degree v = 3 := by
    intro v
    apply le_antisymm
    · by_contra hlt
      push Not at hlt
      rcases (two_left 3).of_card G (G.neighborFinset v) (by rw [card_neighborFinset_eq_degree]; omega)
        with ⟨t, htN, ht⟩ | ⟨t, htN, ht⟩
      · exact h3 _ (ht.insert (a := v) fun x hx => by simpa using htN hx)
      · exact h4 t ht
    · by_contra hlt
      push Not at hlt
      let M := (univ.erase v) \ G.neighborFinset v
      have hN : G.neighborFinset v ⊆ univ.erase v := by
        intro x hx
        rw [mem_neighborFinset] at hx
        exact mem_erase.2 ⟨hx.ne.symm, mem_univ _⟩
      have hM : 6 ≤ M.card := by
        rw [card_sdiff_of_subset hN, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
          card_neighborFinset_eq_degree]
        omega
      rcases r33.of_card G M hM with ⟨t, htM, ht⟩ | ⟨t, htM, ht⟩
      · exact h3 t ht
      · refine h4 _ (ht.insert (a := v) fun x hx => ?_)
        have := htM hx
        simp only [M, mem_sdiff, mem_erase, mem_neighborFinset, mem_univ, and_true] at this
        exact ⟨this.1.symm, this.2⟩
  have hsum := G.sum_degrees_eq_twice_card_edges
  simp only [hdeg, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  omega

theorem r35 : IsGraphRamsey 14 3 5 := add (two_left 4) r34 (by omega)

theorem r44 : IsGraphRamsey 18 4 4 := add r34 r34.symm (by omega)

end RamseyCore
