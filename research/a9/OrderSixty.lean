import A5Count
import ExcludedOrders
import Mathlib.GroupTheory.Sylow

open scoped Pointwise

namespace OrderDivisibility

variable {G S : Type} [Group G] [Group S] [Finite G] [Finite S]

omit [Finite G] [Finite S] in
theorem same_order_of_prime_spectrum (f : G ≃ S)
    (hf : ∀ g, orderOf g ∣ orderOf (f g))
    (spectrum : ∀ s : S, orderOf s = 1 ∨ (orderOf s).Prime) :
    ∀ g, orderOf g = orderOf (f g) := by
  obtain ⟨x, hx⟩ := f.surjective 1
  have hfx := hf x
  rw [hx, orderOf_one] at hfx
  have hx1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp hfx)
  have hf1 : f 1 = 1 := hx1 ▸ hx
  intro g
  rcases spectrum (f g) with h | hp
  · exact (Nat.dvd_one.mp (h ▸ hf g)).trans h.symm
  · rcases hp.eq_one_or_self_of_dvd _ (hf g) with he | he
    · rw [orderOf_eq_one_iff.mp he, hf1]
      simp
    · exact he

abbrev OfOrder (G : Type) [Group G] (p : ℕ) := {g : G // orderOf g = p}

omit [Finite G] in
theorem order_prime_iff (p : ℕ) (hp : p.Prime) (g : G) :
    orderOf g = p ↔ g ^ p = 1 ∧ g ≠ 1 := by
  constructor
  · intro h
    refine ⟨orderOf_dvd_iff_pow_eq_one.mp (h ▸ dvd_rfl), ?_⟩
    rintro rfl
    exact hp.ne_one (by simpa using h.symm)
  · rintro ⟨h, hne⟩
    exact (hp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one h)).resolve_left
      (mt orderOf_eq_one_iff.mp hne)

theorem a5_only_prime_orders (g : A5) : orderOf g = 1 ∨ (orderOf g).Prime := by
  have from_power {p : ℕ} (hp : p.Prime) (h : g ^ p = 1) :
      orderOf g = 1 ∨ (orderOf g).Prime := by
    rcases hp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one h) with he | he
    · exact Or.inl he
    · exact Or.inr (he.symm ▸ hp)
  rcases prime_spectrum g with h | h | h | h
  · exact Or.inl (orderOf_eq_one_iff.mpr h)
  · exact from_power (by decide) h
  · exact from_power (by decide) h
  · exact from_power (by decide) h

theorem a5_order_card {p : ℕ} (hp : p.Prime) :
    Nat.card (OfOrder A5 p) = (Finset.univ.filter fun g : A5 => primeOrder p g = true).card := by
  let P : A5 → Prop := fun g => primeOrder p g = true
  have eq : ∀ g : A5, orderOf g = p ↔ P g := by
    intro g
    rw [order_prime_iff p hp]
    simp only [P, primeOrder, decide_eq_true_eq]
  rw [Nat.card_congr (Equiv.subtypeEquivRight eq), Nat.card_eq_fintype_card,
    Fintype.card_subtype P]

theorem contains_prime_order (N : Subgroup G) [N.Normal] {p : ℕ} [Fact p.Prime]
    (hd : p ∣ Nat.card N) (hsquare : ¬ p ^ 2 ∣ Nat.card G) (g : G) (hg : orderOf g = p) :
    g ∈ N := by
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p hd
  have hxg : orderOf (x : G) = p :=
    (orderOf_injective N.subtype N.subtype_injective x).trans hx
  let sylowOf (z : G) (hz : orderOf z = p) : Sylow p G :=
    let hcard : Nat.card (Subgroup.zpowers z) = p := (Nat.card_zpowers z).trans hz
    (IsPGroup.of_card (hcard.trans (pow_one p).symm)).toSylow fun h =>
      hsquare (by
        rw [← Subgroup.card_mul_index (Subgroup.zpowers z), hcard, pow_two]
        exact Nat.mul_dvd_mul_left p h)
  let P := sylowOf (x : G) hxg
  let Q := sylowOf g hg
  have hPN : (P : Subgroup G) ≤ N := Subgroup.zpowers_le.mpr x.property
  have hgQ : g ∈ Q := Subgroup.mem_zpowers g
  obtain ⟨a, ha⟩ := MulAction.exists_smul_eq G P Q
  change g ∈ (Q : Subgroup G) at hgQ
  rw [← ha, Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def] at hgQ
  change g ∈ (P : Subgroup G).map (MulAut.conj a).toMonoidHom at hgQ
  obtain ⟨z, hz, rfl⟩ := Subgroup.mem_map.mp hgQ
  exact (inferInstance : N.Normal).conj_mem z (hPN hz) a

theorem card_bound_of_contains (N : Subgroup G) {p : ℕ}
    (h : ∀ g, orderOf g = p → g ∈ N) : Nat.card (OfOrder G p) ≤ Nat.card N :=
  Nat.card_le_card_of_injective (fun g : OfOrder G p => (⟨g.val, h _ g.property⟩ : N))
    (fun _ _ eq => Subtype.ext (congrArg (fun g : N => (g : G)) eq))

theorem two_orders_bound (N : Subgroup G) {p q : ℕ} (hne : p ≠ q)
    (hp : ∀ g, orderOf g = p → g ∈ N) (hq : ∀ g, orderOf g = q → g ∈ N) :
    Nat.card (OfOrder G p) + Nat.card (OfOrder G q) ≤ Nat.card N := by
  let incl : OfOrder G p ⊕ OfOrder G q → N :=
    Sum.elim (fun g => ⟨g.val, hp _ g.property⟩) (fun g => ⟨g.val, hq _ g.property⟩)
  rw [← Nat.card_sum]
  apply Nat.card_le_card_of_injective incl
  intro x y eq
  have hv := congrArg Subtype.val eq
  cases x with
  | inl a =>
    cases y with
    | inl b => exact congrArg Sum.inl (Subtype.ext hv)
    | inr b => exact False.elim (hne (a.property.symm.trans ((congrArg orderOf hv).trans b.property)))
  | inr a =>
    cases y with
    | inl b => exact False.elim (hne (b.property.symm.trans ((congrArg orderOf hv.symm).trans a.property)))
    | inr b => exact congrArg Sum.inr (Subtype.ext hv)

theorem simple_of_a5 (f : G ≃ A5) (hf : ∀ g, orderOf g ∣ orderOf (f g)) : IsSimpleGroup G := by
  let S := A5
  have hS : Nat.card S = 60 := by rw [nat_card_alternatingGroup, Nat.card_fin]; decide
  have hg : Nat.card G = 60 := (Nat.card_congr f).trans hS
  have same := same_order_of_prime_spectrum f hf a5_only_prime_orders
  have orderCard (p : ℕ) : Nat.card (OfOrder G p) = Nat.card (OfOrder S p) :=
    Nat.card_congr (f.subtypeEquiv fun g => by rw [same g])
  have h3 : Nat.card (OfOrder G 3) = 20 := (orderCard 3).trans ((a5_order_card (by decide)).trans card3)
  have h5 : Nat.card (OfOrder G 5) = 24 := (orderCard 5).trans ((a5_order_card (by decide)).trans card5)
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by rw [hg]; decide)
  refine ⟨fun N _ => ?_⟩
  by_cases htop : N = ⊤
  · exact Or.inr htop
  left
  have hdvd : Nat.card N ∣ 60 := hg ▸ N.card_subgroup_dvd_card
  have hlt : Nat.card N < 60 := by
    apply lt_of_le_of_ne (Nat.le_of_dvd (by decide : 0 < 60) hdvd)
    intro h
    exact htop ((Subgroup.card_eq_iff_eq_top N).mp (h.trans hg.symm))
  have hcase : ∀ n : Fin 60, n.val ∣ 60 →
      n.val = 1 ∨ n.val = 2 ∨ n.val = 4 ∨ (3 ∣ n.val ∧ n.val ≤ 12) ∨
      (5 ∣ n.val ∧ n.val ≤ 20) ∨ n.val = 30 := by decide +kernel
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hstep3 (hd : 3 ∣ Nat.card N) := contains_prime_order N hd (by rw [hg]; decide)
  have hstep5 (hd : 5 ∣ Nat.card N) := contains_prime_order N hd (by rw [hg]; decide)
  have no_two_power (hp : IsPGroup 2 N) : Nat.card N ≡ 1 [MOD 5] := by
    obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' 5 (G := G) (by rw [hg]; decide)
    refine normal_p_group_modEq_one f hf (by decide : 2 ≠ 5) ?_ N hp z hz
    intro s he
    have h := a5_only_prime_orders s
    rw [he] at h
    exact (by decide : ¬ (2 * 5 = 1 ∨ (2 * 5).Prime)) h
  have hcases : Nat.card N = 1 ∨ Nat.card N = 2 ∨ Nat.card N = 4 ∨
      (3 ∣ Nat.card N ∧ Nat.card N ≤ 12) ∨ (5 ∣ Nat.card N ∧ Nat.card N ≤ 20) ∨
      Nat.card N = 30 := hcase ⟨Nat.card N, hlt⟩ hdvd
  rcases hcases with h | h | h | ⟨h, hb⟩ | ⟨h, hb⟩ | h
  · exact (Subgroup.eq_bot_iff_card N).mpr h
  · have hc := no_two_power (IsPGroup.of_card (n := 1) h)
    exact False.elim ((by decide : ¬ 2 ≡ 1 [MOD 5]) (h ▸ hc))
  · have hc := no_two_power (IsPGroup.of_card (n := 2) h)
    exact False.elim ((by decide : ¬ 4 ≡ 1 [MOD 5]) (h ▸ hc))
  · have hc := card_bound_of_contains N (hstep3 h)
    omega
  · have hc := card_bound_of_contains N (hstep5 h)
    omega
  · have hc := two_orders_bound N (by decide) (hstep3 (h.symm ▸ (by decide : 3 ∣ 30)))
      (hstep5 (h.symm ▸ (by decide : 5 ∣ 30)))
    omega

end OrderDivisibility

#print axioms OrderDivisibility.contains_prime_order
#print axioms OrderDivisibility.simple_of_a5
