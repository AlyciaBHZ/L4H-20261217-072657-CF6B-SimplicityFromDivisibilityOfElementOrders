import A9NormalTwo

namespace OrderDivisibility

open Order181440

variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
private theorem countingSeven (f : G ≃ A9) (hf : ∀ g, orderOf g ∣ orderOf (f g)) :
    Nat.card (OfOrder G 7) = 25920 := by
  let e : OfOrder G 7 ≃ OfOrder A9 7 := f.subtypeEquiv fun g => by
    constructor
    · exact fun h => isolated7 (f g) (h ▸ hf g)
    · intro h
      have hp : Nat.Prime 7 := by decide
      apply (hp.eq_one_or_self_of_dvd _ (h ▸ hf g)).resolve_left
      intro one
      obtain ⟨u, hu⟩ := f.surjective 1
      have hd := hf u
      rw [hu, orderOf_one] at hd
      have f1 : f 1 = 1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp hd) ▸ hu
      rw [orderOf_eq_one_iff.mp one, f1, orderOf_one] at h
      exact hp.ne_one h.symm
  let e' : OfOrder A9 7 ≃ ↥(cycleClass {7}) :=
    Equiv.subtypeEquivRight fun a => (order7_iff a).trans (by
      simp only [cycleClass, Finset.mem_filter, Finset.mem_univ, true_and])
  rw [Nat.card_congr (e.trans e'), Nat.card_eq_fintype_card, Fintype.card_coe, count7]

private theorem card_with_identity (N : Subgroup G)
    (all : ∀ g : G, orderOf g = 7 → g ∈ N) : 1 + Nat.card (OfOrder G 7) ≤ Nat.card N := by
  let map : Unit ⊕ OfOrder G 7 → N :=
    Sum.elim (fun _ => 1) (fun x => ⟨x.val, all x.val x.property⟩)
  have inj : Function.Injective map := by
    apply Sum.elim_injective.mpr
    constructor
    · exact fun _ _ _ => Subsingleton.elim _ _
    · constructor
      · exact fun _ _ h => Subtype.ext (congrArg (fun z : N => (z : G)) h)
      · intro _ x eq
        have hx : (1 : G) = x.val := congrArg Subtype.val eq
        have h := x.property
        rw [← hx, orderOf_one] at h
        omega
  have h := Nat.card_le_card_of_injective map inj
  simpa only [Nat.card_sum, Nat.card_unique] using h

private theorem card_of_classes_le (f : G ≃ A9) (hf : ∀ g, orderOf g ∣ orderOf (f g))
    (N : Subgroup G) [N.Normal] (S : Finset (Multiset ℕ))
    (orders : ∀ a ∈ cycleClasses S, Nat.Coprime N.index (orderOf a)) :
    (cycleClasses S).card ≤ Nat.card N := by
  have mem (a : ↥(cycleClasses S)) : f.symm a.val ∈ N := by
    let g := f.symm a.val
    let π := QuotientGroup.mk' N
    have hOrder : orderOf g ∣ orderOf a.val := by simpa only [g, Equiv.apply_symm_apply] using hf g
    have h1 : orderOf (π g) ∣ N.index := by
      rw [N.index_eq_card]
      exact orderOf_dvd_natCard _
    have h2 : orderOf (π g) ∣ orderOf a.val := (orderOf_map_dvd π g).trans hOrder
    have both := Nat.dvd_gcd h1 h2
    rw [(orders a.val a.property).gcd_eq_one] at both
    exact (QuotientGroup.eq_one_iff g).mp (orderOf_eq_one_iff.mp (Nat.dvd_one.mp both))
  let map : ↥(cycleClasses S) → N := fun a => ⟨f.symm a.val, mem a⟩
  have inj : Function.Injective map := fun a b eq =>
    Subtype.ext (f.symm.injective (congrArg Subtype.val eq))
  have h := Nat.card_le_card_of_injective map inj
  rwa [Nat.card_eq_fintype_card (α := ↥(cycleClasses S)), Fintype.card_coe] at h

private theorem no_index_two_or_four (f : G ≃ A9) (hf : ∀ g, orderOf g ∣ orderOf (f g))
    (hG : Nat.card G = 181440) (N : Subgroup G) [N.Normal]
    (h : N.index = 2 ∨ N.index = 4) : False := by
  have hd : N.index ∣ 4 := h.elim (fun eq => eq.symm ▸ (by decide)) (fun eq => eq.symm ▸ dvd_rfl)
  have lower := card_of_classes_le f hf N oddTypes (fun a ha =>
    (order_coprime_four a ha).of_dvd_left hd)
  rw [card_oddTypes] at lower
  have eq := N.card_mul_index
  rw [hG] at eq
  rcases h with h | h <;> rw [h] at eq <;> omega

private theorem no_index_six (f : G ≃ A9) (hf : ∀ g, orderOf g ∣ orderOf (f g))
    (hG : Nat.card G = 181440) (N : Subgroup G) [N.Normal] (h : N.index = 6) : False := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let P : Sylow 3 (G ⧸ N) := Classical.choice inferInstance
  let H : Subgroup (G ⧸ N) := P
  have hQ : Nat.card (G ⧸ N) = 6 := N.index_eq_card.symm.trans h
  have hH : Nat.card H = 3 := by
    change Nat.card (P : Subgroup (G ⧸ N)) = 3
    rw [P.card_eq_multiplicity, hQ]
    decide +kernel
  have h₂ : H.index = 2 := by
    have eq := H.card_mul_index
    rw [hH, hQ] at eq
    omega
  let K := H.comap (QuotientGroup.mk' N)
  have hK : K.index = 2 := by
    rw [show K.index = H.index from H.index_comap_of_surjective (QuotientGroup.mk'_surjective N), h₂]
  let : K.Normal := Subgroup.normal_of_index_eq_two hK
  exact no_index_two_or_four f hf hG K (Or.inl hK)

theorem a9_normal_subgroup_reduction (f : G ≃ A9) (hf : ∀ g, orderOf g ∣ orderOf (f g))
    (N : Subgroup G) [N.Normal] : N = ⊥ ∨ N = ⊤ ∨ N.index = 3 := by
  by_cases top : N = ⊤
  · exact Or.inr (Or.inl top)
  by_cases seven : 7 ∣ Nat.card N
  · right
    right
    let : Fact (Nat.Prime 7) := ⟨by decide⟩
    have hA : Nat.card A9 = 181440 := by rw [nat_card_alternatingGroup, Nat.card_fin]; decide
    have hG : Nat.card G = 181440 := (Nat.card_congr f).trans hA
    have all := contains_prime_order N seven (hG.symm ▸ (by decide : ¬ 7 ^ 2 ∣ 181440))
    have lower := card_with_identity N all
    rw [countingSeven f hf] at lower
    have eq := N.card_mul_index
    rw [hG] at eq
    have great : 1 < N.index := Nat.one_lt_iff_ne_zero_and_ne_one.mpr
      ⟨N.index_ne_zero_of_finite, fun h => top (Subgroup.index_eq_one.mp h)⟩
    have small : N.index < 7 := by
      by_contra! h
      have := Nat.mul_le_mul lower h
      omega
    have cases : N.index = 2 ∨ N.index = 3 ∨ N.index = 4 ∨ N.index = 5 ∨ N.index = 6 :=
      by omega
    rcases cases with two | three | four | five | six
    · exact (no_index_two_or_four f hf hG N (Or.inl two)).elim
    · exact three
    · exact (no_index_two_or_four f hf hG N (Or.inr four)).elim
    · have low := card_of_classes_le f hf N primeToFiveTypes
        (fun a ha => five.symm ▸ order_coprime_five a ha)
      rw [card_primeToFiveTypes] at low
      rw [five] at eq
      omega
    · exact (no_index_six f hf hG N six).elim
  · exact Or.inl (normal_eq_bot_of_coprime_seven_a9 f hf N seven)

end OrderDivisibility

#print axioms OrderDivisibility.a9_normal_subgroup_reduction
