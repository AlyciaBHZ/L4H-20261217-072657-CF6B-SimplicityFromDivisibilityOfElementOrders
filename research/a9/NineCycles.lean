/-
Adapted from A9CycleCount.lean by chronoai-shining, published at
https://github.com/lean4human/L4H-20261217-072657-CF6B-SimplicityFromDivisibilityOfElementOrders/issues/3#issuecomment-7839127961
Original and adaptation licensed under CC BY 4.0
https://creativecommons.org/licenses/by/4.0/

Retained the cycle classification and counting argument, moved helpers to
namespace Nine and made them private. Replaced the specific order tests
and counts with the exclusion of 21 and a lower bound for 2240th roots.
-/
import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer
import Lean.Elab.Tactic.Omega

open Equiv.Perm

namespace Nine

private abbrev A9 := alternatingGroup (Fin 9)

private abbrev allowedTypes (m : Multiset ℕ) : Prop :=
  m = 0 ∨ m = {3} ∨ m = {5} ∨ m = {7} ∨ m = {2, 2} ∨ m = {2, 4} ∨
    m = {2, 6} ∨ m = {3, 3} ∨ m = {3, 5} ∨ m = {4, 4} ∨ m = {2, 2, 3} ∨
    m = {2, 2, 2, 2} ∨ m = {2, 2, 5} ∨ m = {2, 3, 4} ∨ m = {3, 3, 3} ∨ m = {9}

private theorem threeTypes : ∀ a b c : Fin 6,
    2 ≤ a.val → 2 ≤ b.val → 2 ≤ c.val → a.val+b.val+c.val ≤ 9 →
    Even (a.val+b.val+c.val+3) → allowedTypes (↑[a.val,b.val,c.val] : Multiset ℕ) := by
  decide +kernel

private theorem classify (m : Multiset ℕ) (bound : m.sum ≤ 9)
    (lower : ∀ a ∈ m, 2 ≤ a) (parity : Even (m.sum + m.card)) : allowedTypes m := by
  revert bound lower parity
  refine Quotient.inductionOn m ?_
  intro l
  simp only [Multiset.quot_mk_to_coe, Multiset.sum_coe, Multiset.coe_card, Multiset.mem_coe]
  intro bound lower parity
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, rest⟩⟩⟩⟩⟩
  · exact Or.inl rfl
  · simp only [List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, List.forall_mem_cons]
      at bound lower parity
    rcases parity with ⟨k, hk⟩
    have h : a = 3 ∨ a = 5 ∨ a = 7 ∨ a = 9 := by omega
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel
  · simp only [List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, List.forall_mem_cons]
      at bound lower parity
    rcases lower with ⟨ha, hb⟩
    rcases parity with ⟨k, hk⟩
    have h : (a = 2 ∧ b = 2) ∨ (a = 2 ∧ b = 4) ∨ (a = 4 ∧ b = 2) ∨
        (a = 3 ∧ b = 3) ∨ (a = 2 ∧ b = 6) ∨ (a = 6 ∧ b = 2) ∨
        (a = 3 ∧ b = 5) ∨ (a = 5 ∧ b = 3) ∨ (a = 4 ∧ b = 4) := by omega
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide +kernel
  · simp only [List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, List.forall_mem_cons]
      at bound lower parity
    rcases lower with ⟨ha, hb, hc⟩
    have hbnd : a+b+c ≤ 9 := by omega
    have ep : Even (a+b+c+3) := by simpa [Nat.add_assoc] using parity
    exact threeTypes ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨c, by omega⟩ ha hb hc.1 hbnd ep
  · simp only [List.sum_cons, List.sum_nil, List.length_cons, List.length_nil,
      List.forall_mem_cons] at bound lower parity
    rcases parity with ⟨p, hp⟩
    have h : a = 2 ∧ b = 2 ∧ c = 2 ∧ d = 2 := by omega
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    decide +kernel
  · simp only [List.sum_cons, List.forall_mem_cons] at bound lower
    omega

private theorem cycleTypes (g : A9) : allowedTypes g.val.cycleType := by
  apply classify
  · simpa using g.val.sum_cycleType_le
  · exact fun _ h => two_le_of_mem_cycleType h
  · have h := g.property
    rw [mem_alternatingGroup, sign_of_cycleType, neg_one_pow_eq_one_iff_even (by decide)] at h
    exact h

private theorem cycleOrder (g : A9) : orderOf g = g.val.cycleType.lcm := by
  rw [lcm_cycleType, Subgroup.orderOf_coe]

theorem cycle_exclude (x : alternatingGroup (Fin 9)) : ¬21 ∣ orderOf x := by
  rw [cycleOrder]
  rcases cycleTypes x with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    rw [h] <;> decide +kernel

private def cycleClass (m : Multiset ℕ) : Finset A9 :=
  Finset.univ.filter fun g => g.val.cycleType = m

private def cycleClasses (S : Finset (Multiset ℕ)) : Finset A9 := S.biUnion cycleClass

private theorem card_cycleClasses (S : Finset (Multiset ℕ)) :
    (cycleClasses S).card = ∑ m ∈ S,
      if (m.sum ≤ 9 ∧ ∀ a ∈ m, 2 ≤ a) ∧ Even (m.sum + m.card) then
        Nat.factorial 9 / (Nat.factorial (9 - m.sum) * (m.prod * (∏ n ∈ m.toFinset, Nat.factorial (m.count n))))
      else 0 := by
  unfold cycleClasses
  rw [Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro m _
    simpa only [cycleClass, Fintype.card_fin] using
      (AlternatingGroup.card_of_cycleType (Fin 9) m)
  · intro m _ n _ different
    exact Finset.disjoint_filter.mpr fun _ _ hm hn => different (hm.symm.trans hn)

private def rootTypes : Finset (Multiset ℕ) :=
  {0, {5}, {7}, {2, 2}, {2, 4}, {4, 4}, {2, 2, 2, 2}, {2, 2, 5}}

private theorem card_rootTypes : (cycleClasses rootTypes).card = 58240 := by
  rw [card_cycleClasses]
  decide +kernel

private theorem root_power (g : A9) (mem : g ∈ cycleClasses rootTypes) :
    g ^ 2240 = 1 := by
  obtain ⟨m, types, hm⟩ := Finset.mem_biUnion.mp mem
  have eq := (Finset.mem_filter.mp hm).2
  rw [← orderOf_dvd_iff_pow_eq_one, cycleOrder, eq]
  simp only [rootTypes, Finset.mem_insert, Finset.mem_singleton] at types
  rcases types with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem cycle_lower :
    58240 ≤ Nat.card {x : alternatingGroup (Fin 9) // x ^ 2240 = 1} := by
  let j : ↥(cycleClasses rootTypes) → {x : A9 // x ^ 2240 = 1} :=
    fun g => ⟨g.val, root_power g.val g.property⟩
  have hj : Function.Injective j := by
    intro a b h
    have hv := congrArg (fun y : {x : A9 // x ^ 2240 = 1} => y.val) h
    exact Subtype.ext hv
  have count := Nat.card_le_card_of_injective j hj
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, card_rootTypes] at count
  exact count

end Nine

#print axioms Nine.cycle_lower
#print axioms Nine.cycle_exclude
