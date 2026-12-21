import OrderSixty

namespace OrderDivisibility

open Subgroup

variable {G S : Type} [Group G] [Group S] [Finite G] [Finite S]

/-- An external prime acts fixed-point-freely on a normal subgroup when it
has no mixed element orders with any prime of that subgroup. -/
theorem normal_subgroup_modEq_one (f : G ≃ S) (hf : ∀ x : G, orderOf x ∣ orderOf (f x))
    {q : ℕ} [Fact q.Prime] (N : Subgroup G) [N.Normal] (notDvd : ¬ q ∣ Nat.card N)
    (missing : ∀ p, p.Prime → p ∣ Nat.card N → ∀ x : S, orderOf x ≠ p * q)
    (z : G) (hz : orderOf z = q) : Nat.card N ≡ 1 [MOD q] := by
  let C := Subgroup.zpowers z
  let : MulAction C N :=
    MulAction.compHom N ((MulAut.conjNormal (H := N)).comp C.subtype)
  have hC : IsPGroup q C := IsPGroup.iff_card.mpr ⟨1, by
    change Nat.card (Subgroup.zpowers z) = q ^ 1
    rw [Nat.card_zpowers, hz, pow_one]⟩
  have hfixed (y : N) (hy : y ∈ MulAction.fixedPoints C N) : y = 1 := by
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.mp hne)
    have hd : p ∣ Nat.card N := hpd.trans (orderOf_dvd_natCard y)
    have diff : p ≠ q := fun eq => notDvd (eq ▸ hd)
    let e := orderOf y / p
    have horder : orderOf (y ^ e) = p := orderOf_pow_orderOf_div (orderOf_pos y).ne' hpd
    have horderG : orderOf ((y : G) ^ e) = p := by
      change orderOf (N.subtype y ^ e) = p
      simpa only [map_pow] using
        (orderOf_injective N.subtype N.subtype_injective (y ^ e)).trans horder
    let zC : C := ⟨z, Subgroup.mem_zpowers z⟩
    have hfix := congrArg Subtype.val (MulAction.mem_fixedPoints.mp hy zC)
    change z * (y : G) * z⁻¹ = y at hfix
    have hc : Commute z (y : G) := by
      change z * (y : G) = (y : G) * z
      calc
        _ = (z * (y : G) * z⁻¹) * z := by simp [mul_assoc]
        _ = _ := congrArg (· * z) hfix
    exact no_commuting_pair f hf hp Fact.out diff (missing p hp hd) horderG hz
      (hc.pow_right e).symm
  have h1 : (1 : N) ∈ MulAction.fixedPoints C N := by
    intro c
    change MulAut.conjNormal (H := N) (c : G) (1 : N) = 1
    exact map_one _
  have hcard : Nat.card (MulAction.fixedPoints C N) = 1 := by
    let : Unique (MulAction.fixedPoints C N) := ⟨⟨1, h1⟩, fun y =>
      Subtype.ext (hfixed y.val y.property)⟩
    simp
  simpa only [hcard] using hC.card_modEq_card_fixedPoints N

end OrderDivisibility
