import A9CycleCount
import FiveFibers

namespace OrderDivisibility

open Order181440

variable {G : Type} [Group G]

private theorem preimageFive (f : G ≃ A9) (hf : ∀ g, orderOf g ∣ orderOf (f g)) (a : A9)
    (ha : orderOf a = 5) : orderOf (f.symm a) = 5 := by
  have h : orderOf (f.symm a) ∣ 5 := by
    simpa only [Equiv.apply_symm_apply, ha] using hf (f.symm a)
  apply ((by decide : Nat.Prime 5).eq_one_or_self_of_dvd _ h).resolve_left
  intro eq
  have idDiv := hf (f.symm 1)
  rw [Equiv.apply_symm_apply, orderOf_one] at idDiv
  have idG := orderOf_eq_one_iff.mp (Nat.dvd_one.mp idDiv)
  have same : a = 1 := f.symm.injective ((orderOf_eq_one_iff.mp eq).trans idG.symm)
  rw [same, orderOf_one] at ha
  omega

variable [Finite G]

private theorem lowerFive (f : G ≃ A9) (hf : ∀ g, orderOf g ∣ orderOf (f g)) :
    3024 ≤ Nat.card (OfOrder G 5) := by
  let map (a : ↥(cycleClass {5})) : OfOrder G 5 :=
    ⟨f.symm a.val, preimageFive f hf a.val ((order5_iff a.val).mpr
      (Finset.mem_filter.mp a.property).2)⟩
  have inj : Function.Injective map := fun a b h =>
    Subtype.ext (f.symm.injective (congrArg Subtype.val h))
  have h := Nat.card_le_card_of_injective map inj
  rwa [Nat.card_eq_fintype_card (α := ↥(cycleClass {5})), Fintype.card_coe, count5] at h

private theorem bound_fibers (f : G ≃ A9) (hf : ∀ g, orderOf g ∣ orderOf (f g))
    (N : Subgroup G) [N.Normal] (hN : Nat.card N ∣ 64) :
    Nat.card (FiveFibers N) ≤ Nat.card (OfOrder G 5) + 9072 := by
  classical
  have ten (g : FiveFibers N) (notFive : orderOf g.val ≠ 5) :
      (f g.val).val.cycleType = {2, 2, 5} := by
    let π := QuotientGroup.mk' N
    have hπ : orderOf (π g.val) = 5 := g.property
    have h5 : 5 ∣ orderOf g.val := hπ ▸ orderOf_map_dvd π g.val
    have mem : g.val ^ 5 ∈ N := by
      apply (QuotientGroup.eq_one_iff _).mp
      change π (g.val ^ 5) = 1
      rw [map_pow, ← hπ, pow_orderOf_eq_one]
    have pow : (g.val ^ 5) ^ 64 = 1 := by
      have h := (orderOf_dvd_natCard (⟨g.val ^ 5, mem⟩ : N)).trans hN
      rw [Subgroup.orderOf_mk] at h
      exact orderOf_dvd_iff_pow_eq_one.mp h
    have div : orderOf g.val ∣ 320 := orderOf_dvd_of_pow_eq_one (by
      change g.val ^ (5*64) = 1
      rwa [pow_mul])
    have hlt := Nat.lt_succ_of_le (Nat.le_of_dvd (by decide : 0 < 320) div)
    have h10 := (by decide +kernel : ∀ n : Fin 321, 5 ∣ n.val → n.val ∣ 320 → n.val ≠ 5 →
      10 ∣ n.val) ⟨_, hlt⟩ h5 div notFive
    exact tenSlot _ (h10.trans (hf _))
  let map (g : FiveFibers N) : OfOrder G 5 ⊕ ↥(cycleClass {2, 2, 5}) :=
    if h : orderOf g.val = 5 then Sum.inl ⟨g.val, h⟩
    else Sum.inr ⟨f g.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ten g h⟩⟩
  have inj : Function.Injective map := by
    intro x y eq
    apply Subtype.ext
    by_cases hx : orderOf x.val = 5 <;> by_cases hy : orderOf y.val = 5
    · simpa [map, hx, hy, Subtype.mk.injEq] using eq
    · simp [map, hx, hy] at eq
    · simp [map, hx, hy] at eq
    · simp only [map, dite_eq_right hx, dite_eq_right hy, Sum.inr.injEq] at eq
      exact f.injective (congrArg Subtype.val eq)
  have h := Nat.card_le_card_of_injective map inj
  rwa [Nat.card_sum, Nat.card_eq_fintype_card (α := ↥(cycleClass {2, 2, 5})),
    Fintype.card_coe, count10] at h

omit [Finite G] in
private theorem inverseFive_ne (x : OfOrder G 5) : x.val⁻¹ ≠ x.val := by
  intro eq
  have pow : x.val ^ 2 = 1 :=
    calc
      _ = x.val * x.val := pow_two _
      _ = x.val⁻¹ * x.val := congrArg (· * x.val) eq.symm
      _ = 1 := inv_mul_cancel _
  have h := orderOf_dvd_of_pow_eq_one pow
  rw [x.property] at h
  exact (by decide : ¬ 5 ∣ 2) h

private theorem evenFive : 2 ∣ Nat.card (OfOrder G 5) := by
  classical
  let : Fintype (OfOrder G 5) := Fintype.ofFinite _
  let inv : Equiv.Perm (OfOrder G 5) := {
    toFun := fun a => ⟨a.val⁻¹, (orderOf_inv a.val).trans a.property⟩
    invFun := fun a => ⟨a.val⁻¹, (orderOf_inv a.val).trans a.property⟩
    left_inv := fun a => Subtype.ext (inv_inv a.val)
    right_inv := fun a => Subtype.ext (inv_inv a.val) }
  have sq : inv ^ 2 = 1 := by
    ext a
    change ((a.val⁻¹)⁻¹) = a.val
    exact inv_inv _
  have all : inv.support = Finset.univ := by
    ext a
    simp only [Equiv.Perm.mem_support, Finset.mem_univ, iff_true]
    intro eq
    exact inverseFive_ne a (congrArg Subtype.val eq)
  have h := Equiv.Perm.two_dvd_card_support sq
  rwa [all, Finset.card_univ, ← Nat.card_eq_fintype_card] at h

theorem exclude_normal_eight_a9 (f : G ≃ A9) (hf : ∀ g, orderOf g ∣ orderOf (f g))
    (N : Subgroup G) [N.Normal] : Nat.card N ≠ 8 := by
  intro hN
  have hlo := lowerFive f hf
  have hpack := packing_five_of_eight N hN
  have hhi := bound_fibers f hf N (hN.symm ▸ (by decide : 8 ∣ 64))
  omega

theorem exclude_normal_sixtyFour_a9 (f : G ≃ A9) (hf : ∀ g, orderOf g ∣ orderOf (f g))
    (N : Subgroup G) [N.Normal] : Nat.card N ≠ 64 := by
  intro hN
  have hlo := lowerFive f hf
  have hpack := packing_five_of_sixtyFour N hN
  have hhi := bound_fibers f hf N (hN.symm ▸ dvd_rfl)
  have fiveFibers := card_five_fibers N
  rw [hN] at fiveFibers
  have even := evenFive (G := G ⧸ N)
  omega

theorem normal_card_eq_one_of_coprime_seven_a9 (f : G ≃ A9) (hf : ∀ g, orderOf g ∣ orderOf (f g))
    (N : Subgroup G) [N.Normal] (hG : Nat.card G = 181440) (no7 : ¬ 7 ∣ Nat.card N) :
    Nat.card N = 1 := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨z7, hz7⟩ := exists_prime_orderOf_dvd_card' 7 (hG.symm ▸ (by decide : 7 ∣ 181440))
  have dvd : Nat.card N ∣ 181440 := hG ▸ N.card_subgroup_dvd_card
  have factor := (Nat.factorization_le_iff_dvd (Nat.card_pos (α := N)).ne'
    (by decide : (181440 : ℕ) ≠ 0)).mpr dvd
  have no3 : ¬ 3 ∣ Nat.card N := by
    intro h
    have positive := (by decide : Nat.Prime 3).factorization_pos_of_dvd
      (Nat.card_pos (α := N)).ne' h
    have lower := (Finsupp.le_def.mp factor 3).trans
      (by decide +kernel : (181440 : ℕ).factorization 3 ≤ 4)
    have congr := sylow_size_modEq_of_missing_mix f hf (p := 3) N no7 isolated7 z7 hz7
    exact (by decide +kernel : ∀ q : Fin 5, 0 < q.val → ¬ 3 ^ q.val ≡ 1 [MOD 7])
      ⟨_, by omega⟩ positive congr
  have no5 : ¬ 5 ∣ Nat.card N := by
    intro h
    have positive := (by decide : Nat.Prime 5).factorization_pos_of_dvd
      (Nat.card_pos (α := N)).ne' h
    have upper := (Finsupp.le_def.mp factor 5).trans
      (by decide +kernel : (181440 : ℕ).factorization 5 ≤ 1)
    have congr := sylow_size_modEq_of_missing_mix f hf (p := 5) N no7 isolated7 z7 hz7
    exact (by decide +kernel : ∀ q : Fin 2, 0 < q.val → ¬ 5 ^ q.val ≡ 1 [MOD 7])
      ⟨_, by omega⟩ positive congr
  have cop3 := ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr no3).symm
  have cop5 := ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr no5).symm
  have cop7 := ((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr no7).symm
  have copOdd : Nat.Coprime (Nat.card N) ((3 ^ 4 * 5) * 7) :=
    ((cop3.pow_right 4).mul_right cop5).mul_right cop7
  have twopow : Nat.card N ∣ 2 ^ 6 := copOdd.dvd_of_dvd_mul_left dvd
  obtain ⟨k, hk, hcard⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 2)).mp twopow
  have congr := normal_subgroup_modEq_one f hf N no7 (fun p prime _ s eq => by
    have hs := isolated7 s (eq ▸ dvd_mul_left 7 p)
    have lt : 1 * 7 < p * 7 := Nat.mul_lt_mul_of_pos_right prime.one_lt (by decide)
    rw [one_mul, ← eq, hs] at lt
    exact (Nat.lt_irrefl 7) lt) z7 hz7
  rw [hcard] at congr
  have choices := (by decide +kernel : ∀ q : Fin 7, 2 ^ q.val ≡ 1 [MOD 7] →
    2 ^ q.val = 1 ∨ 2 ^ q.val = 8 ∨ 2 ^ q.val = 64) ⟨k, by omega⟩ congr
  rcases choices with one | eight | sixtyFour
  · exact hcard.trans one
  · exact (exclude_normal_eight_a9 f hf N (hcard.trans eight)).elim
  · exact (exclude_normal_sixtyFour_a9 f hf N (hcard.trans sixtyFour)).elim

theorem normal_eq_bot_of_coprime_seven_a9 (f : G ≃ A9)
    (hf: ∀ g, orderOf g ∣ orderOf (f g))
    (N : Subgroup G) [N.Normal] (no7 : ¬ 7 ∣ Nat.card N) : N = ⊥ := by
  have hA : Nat.card A9 = 181440 := by rw [nat_card_alternatingGroup, Nat.card_fin]; decide
  exact (Subgroup.eq_bot_iff_card N).mpr
    (normal_card_eq_one_of_coprime_seven_a9 f hf N ((Nat.card_congr f).trans hA) no7)

end OrderDivisibility

#print axioms OrderDivisibility.exclude_normal_eight_a9
#print axioms OrderDivisibility.exclude_normal_sixtyFour_a9

#print axioms OrderDivisibility.normal_eq_bot_of_coprime_seven_a9
