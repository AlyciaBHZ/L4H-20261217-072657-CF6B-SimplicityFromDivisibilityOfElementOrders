import Target
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.GroupTheory.GroupAction.ConjAct

namespace OrderDivisibility

variable {G S : Type} [Group G] [Group S] [Finite G] [Finite S]

omit [Finite G] in
theorem no_commuting_pair (f : G ≃ S) (hf : ∀ x : G, orderOf x ∣ orderOf (f x))
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hmissing : ∀ x : S, orderOf x ≠ p * q)
    {x z : G} (hx : orderOf x = p) (hz : orderOf z = q) :
    ¬ Commute x z := by
  intro hc
  have hco : (orderOf x).Coprime (orderOf z) := by
    rw [hx, hz]
    exact (Nat.coprime_primes hp hq).mpr hpq
  have horder : orderOf (x * z) = p * q := by
    rw [hc.orderOf_mul_eq_mul_orderOf_of_coprime hco, hx, hz]
  have hd : p * q ∣ orderOf (f (x * z)) := horder ▸ hf (x * z)
  have hh := orderOf_pow_orderOf_div (orderOf_pos (f (x * z))).ne' hd
  exact hmissing _ hh

theorem no_central_prime (f : G ≃ S) (hf : ∀ x : G, orderOf x ∣ orderOf (f x))
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hmissing : ∀ x : S, orderOf x ≠ p * q) (hd : q ∣ Nat.card G) :
    ¬ p ∣ Nat.card (Subgroup.center G) := by
  intro hc
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p hc
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' q hd
  have hxG : orderOf (x : G) = p :=
    (orderOf_injective (Subgroup.center G).subtype (Subgroup.center G).subtype_injective x).trans hx
  exact no_commuting_pair f hf hp hq hpq hmissing hxG hz
    ((Subgroup.mem_center_iff.mp x.property z).symm)

theorem normal_p_group_modEq_one (f : G ≃ S) (hf : ∀ x : G, orderOf x ∣ orderOf (f x))
    {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] (hpq : p ≠ q)
    (hmissing : ∀ x : S, orderOf x ≠ p * q)
    (K : Subgroup G) [K.Normal] (hK : IsPGroup p K)
    (z : G) (hz : orderOf z = q) :
    Nat.card K ≡ 1 [MOD q] := by
  let C := Subgroup.zpowers z
  let : MulAction C K := MulAction.compHom K ((MulAut.conjNormal (H := K)).comp C.subtype)
  have hC : IsPGroup q C := IsPGroup.iff_card.mpr ⟨1, by
    change Nat.card (Subgroup.zpowers z) = q ^ 1
    rw [Nat.card_zpowers, hz, pow_one]⟩
  have hfixed (y : K) (hy : y ∈ MulAction.fixedPoints C K) : y = 1 := by
    by_contra hne
    obtain ⟨n, hn⟩ := hK y
    have hed : orderOf y ∣ p ^ n := orderOf_dvd_of_pow_eq_one hn
    have hnp : orderOf y ≠ 1 := mt orderOf_eq_one_iff.mp hne
    obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd hnp
    have hrp : r = p := (Nat.prime_dvd_prime_iff_eq hr hp.out).mp (hr.dvd_of_dvd_pow (hrd.trans hed))
    subst r
    let exponent := orderOf y / p
    have hyord : orderOf (y ^ exponent) = p := orderOf_pow_orderOf_div (orderOf_pos y).ne' hrd
    have hyG : orderOf ((y : G) ^ exponent) = p := by
      change orderOf (K.subtype y ^ exponent) = p
      simpa only [map_pow] using
        (orderOf_injective K.subtype K.subtype_injective (y ^ exponent)).trans hyord
    let zC : C := ⟨z, Subgroup.mem_zpowers z⟩
    have hFix := congrArg (fun v : K => (v : G)) (MulAction.mem_fixedPoints.mp hy zC)
    change z * (y : G) * z⁻¹ = y at hFix
    have hc : Commute z (y : G) := by
      show z * (y : G) = (y : G) * z
      calc
        z * (y : G) = (z * (y : G) * z⁻¹) * z := by simp [mul_assoc]
        _ = (y : G) * z := congrArg (· * z) hFix
    exact no_commuting_pair f hf hp.out hq.out hpq hmissing hyG hz ((hc.pow_right exponent).symm)
  have h1 : (1 : K) ∈ MulAction.fixedPoints C K := by
    intro c
    change MulAut.conjNormal (H := K) (c : G) (1 : K) = 1
    exact map_one _
  have hcard : Nat.card (MulAction.fixedPoints C K) = 1 := by
    let : Unique (MulAction.fixedPoints C K) := ⟨⟨1, h1⟩, fun y =>
      Subtype.ext (hfixed y.val y.property)⟩
    simp
  simpa only [hcard] using hC.card_modEq_card_fixedPoints K

end OrderDivisibility

#print axioms OrderDivisibility.no_central_prime
#print axioms OrderDivisibility.normal_p_group_modEq_one
