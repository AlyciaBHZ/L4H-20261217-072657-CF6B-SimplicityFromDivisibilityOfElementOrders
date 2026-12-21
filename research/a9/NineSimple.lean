import NineExclude
import NineTransfer
import NineCycles
import A9Reduction

/- Uses chronoai-shining, CC BY 4.0, A9Reduction.lean and its prerequisites:
https://github.com/lean4human/L4H-20261217-072657-CF6B-SimplicityFromDivisibilityOfElementOrders/issues/3#issuecomment-7839127961
The remaining case is excluded via the two root counts in NineExclude. -/
namespace Nine

theorem simple_of_a9 {G : Type} [Group G] [Finite G]
    (f : G ≃ alternatingGroup (Fin 9)) (hf : ∀ g, orderOf g ∣ orderOf (f g)) :
    IsSimpleGroup G := by
  classical
  have hg : Nat.card G = 181440 := by
    rw [Nat.card_congr f,nat_card_alternatingGroup,Nat.card_fin]
    decide
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by rw [hg]; decide)
  refine ⟨fun N _ => ?_⟩
  rcases OrderDivisibility.a9_normal_subgroup_reduction f hf N with h | h | hi
  · exact Or.inl h
  · exact Or.inr h
  exfalso
  have hn : Nat.card N = 60480 := by
    have e := N.card_mul_index
    rw [hi,hg] at e
    omega
  have hlow := cycle_lower.trans (transfer f hf N hi)
  have hs := Nat.card_congr (Equiv.sumCompl (fun x : N => x^2240 = 1))
  rw [Nat.card_sum,hn] at hs
  change Nat.card {x : N // x^2240 = 1} + Nat.card {x : N // x^2240 ≠ 1} = 60480 at hs
  apply exclude hn (by omega)
  intro x hx
  exact cycle_exclude (f x.val) ((hx.trans (Subgroup.orderOf_coe x).symm.dvd).trans (hf x.val))

#print axioms simple_of_a9
end Nine
