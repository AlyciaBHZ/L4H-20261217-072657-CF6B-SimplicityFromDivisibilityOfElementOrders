import NormalCongruence

namespace OrderDivisibility

variable {G S : Type} [Group G] [Group S] [Finite G] [Finite S]

def IsolatedOrder (S : Type) [Group S] (p : ℕ) : Prop :=
  ∀ s : S, p ∣ orderOf s → orderOf s = p

omit [Finite G] [Finite S] in
private theorem isolatedMatching (f : G ≃ S) (hf : ∀ g, orderOf g ∣ orderOf (f g))
    {p : ℕ} (pPrime : p.Prime) (hp : IsolatedOrder S p) (g : G) :
    orderOf g = p ↔ orderOf (f g) = p := by
  obtain ⟨u, hu⟩ := f.surjective 1
  have h := hf u
  rw [hu, orderOf_one] at h
  have f1 : f 1 = 1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp h) ▸ hu
  constructor
  · intro hg
    exact hp (f g) (hg ▸ hf g)
  · intro hg
    apply (pPrime.eq_one_or_self_of_dvd (orderOf g) (hg ▸ hf g)).resolve_left
    intro hg1
    rw [orderOf_eq_one_iff.mp hg1, f1, orderOf_one] at hg
    exact pPrime.ne_one hg.symm

omit [Finite G] [Finite S] in
private theorem missingMix {p r : ℕ} (pPrime : p.Prime) (rPrime : r.Prime)
    (hp : IsolatedOrder S p) (s : S) : orderOf s ≠ r*p := by
  intro h
  have hd : p ∣ orderOf s := h.symm ▸ dvd_mul_left p r
  have h1 := hp s hd
  have hlt : 1 * p < r * p := Nat.mul_lt_mul_of_pos_right rPrime.one_lt pPrime.pos
  rw [one_mul, ← h, h1] at hlt
  exact (Nat.lt_irrefl _ hlt)

/-- Combine two isolated element orders with arithmetic on possible normal subgroup sizes. -/
theorem simpleOfTwoIsolated (f : G ≃ S) (hf : ∀ g, orderOf g ∣ orderOf (f g))
    {p q total cₚ c_q : ℕ} [Fact p.Prime] [Fact q.Prime] (pq : p ≠ q) (total_gt : 1 < total)
    (total_eq : Nat.card S = total) (dp : p ∣ total) (dq : q ∣ total)
    (p_sq : ¬ p^2 ∣ total) (q_sq : ¬ q^2 ∣ total)
    (pIso : IsolatedOrder S p) (qIso : IsolatedOrder S q)
    (pCount : Nat.card (OfOrder S p) = cₚ) (qCount : Nat.card (OfOrder S q) = c_q)
    (arithmetic : ∀ n < total, n ∣ total →
      (p ∣ n → cₚ ≤ n) → (q ∣ n → c_q ≤ n) →
      (p ∣ n → q ∣ n → cₚ + c_q ≤ n) →
      (¬ p ∣ n → n ≡ 1 [MOD p]) → (¬ q ∣ n → n ≡ 1 [MOD q]) → n = 1) :
    IsSimpleGroup G := by
  have hG : Nat.card G = total := (Nat.card_congr f).trans total_eq
  let : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (hG.symm ▸ total_gt)
  have orderCount (r : ℕ) (rPrime : r.Prime) (iso : IsolatedOrder S r) :
      Nat.card (OfOrder G r) = Nat.card (OfOrder S r) :=
    Nat.card_congr (show OfOrder G r ≃ OfOrder S r from f.subtypeEquiv (isolatedMatching f hf rPrime iso))
  have cp : Nat.card (OfOrder G p) = cₚ := (orderCount p Fact.out pIso).trans pCount
  have cq : Nat.card (OfOrder G q) = c_q := (orderCount q Fact.out qIso).trans qCount
  constructor
  intro N normal
  by_cases htop : N = ⊤
  · exact Or.inr htop
  left
  apply (Subgroup.eq_bot_iff_card N).mpr
  have hdiv : Nat.card N ∣ total := hG ▸ N.card_subgroup_dvd_card
  have hlt : Nat.card N < total := by
    apply lt_of_le_of_ne (Nat.le_of_dvd (by omega : 0 < total) hdiv)
    exact fun eq => htop ((Subgroup.card_eq_iff_eq_top N).mp (eq.trans hG.symm))
  have allP (h : p ∣ Nat.card N) := contains_prime_order N h (hG.symm ▸ p_sq)
  have allQ (h : q ∣ Nat.card N) := contains_prime_order N h (hG.symm ▸ q_sq)
  refine arithmetic _ hlt hdiv (fun h => cp ▸ card_bound_of_contains N (allP h))
    (fun h => cq ▸ card_bound_of_contains N (allQ h)) ?_ ?_ ?_
  · intro hp hq
    simpa only [cp, cq] using two_orders_bound N pq (allP hp) (allQ hq)
  · intro missing
    obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' p (hG.symm ▸ dp)
    exact normal_subgroup_modEq_one f hf N missing (fun _ pr _ => missingMix Fact.out pr pIso) z hz
  · intro missing
    obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' q (hG.symm ▸ dq)
    exact normal_subgroup_modEq_one f hf N missing (fun _ pr _ => missingMix Fact.out pr qIso) z hz

end OrderDivisibility

#print axioms OrderDivisibility.simpleOfTwoIsolated
