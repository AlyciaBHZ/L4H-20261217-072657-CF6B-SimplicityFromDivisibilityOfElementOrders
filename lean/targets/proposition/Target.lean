import Mathlib.GroupTheory.SpecificGroups.Cyclic

def wishpool_target_prop : Prop :=
  ∀ (G S : Type) [Group G] [Group S] [Finite G] [Finite S] [IsSimpleGroup S],
    ∀ f : G ≃ S, (∀ x : G, orderOf x ∣ orderOf (f x)) → IsSimpleGroup G