import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement

/- Adapts the inverse-image argument of chronoai-shining, A9Reduction.lean,
https://github.com/lean4human/L4H-20261217-072657-CF6B-SimplicityFromDivisibilityOfElementOrders/issues/3#issuecomment-7839127961
CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The codomain now counts only roots in the subgroup. -/
namespace Nine

variable {G S : Type} [Group G] [Group S] [Finite G] [Finite S]

omit [Finite S] in
theorem transfer (f : G ≃ S) (hf : ∀ g, orderOf g ∣ orderOf (f g))
    (N : Subgroup G) [N.Normal] (hi : N.index = 3) :
    Nat.card {x : S // x^2240 = 1} ≤ Nat.card {y : N // y^2240 = 1} := by
  have ord (x : {x : S // x^2240 = 1}) : orderOf (f.symm x.val) ∣ 2240 := by
    apply (hf _).trans
    rw [Equiv.apply_symm_apply]
    exact orderOf_dvd_iff_pow_eq_one.mpr x.property
  have mem (x : {x : S // x^2240 = 1}) : f.symm x.val ∈ N := by
    let π := QuotientGroup.mk' N
    have h1 : orderOf (π (f.symm x.val)) ∣ 3 := by
      rw [← hi,N.index_eq_card]
      exact orderOf_dvd_natCard _
    have h2 := (orderOf_map_dvd π (f.symm x.val)).trans (ord x)
    have h : orderOf (π (f.symm x.val)) ∣ 1 := Nat.dvd_gcd h1 h2
    exact (QuotientGroup.eq_one_iff _).mp (orderOf_eq_one_iff.mp (Nat.dvd_one.mp h))
  let j : {x : S // x^2240 = 1} → {y : N // y^2240 = 1} :=
    fun x => ⟨⟨f.symm x.val,mem x⟩,Subtype.ext (orderOf_dvd_iff_pow_eq_one.mp (ord x))⟩
  exact Nat.card_le_card_of_injective j fun _ _ he =>
    Subtype.ext (f.symm.injective (congrArg (fun y => y.val.val) he))

#print axioms transfer
end Nine
