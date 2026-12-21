import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer
import Lean.Elab.Tactic.Omega

open Equiv.Perm

namespace Order181440

abbrev A9 := alternatingGroup (Fin 9)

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

theorem cycleOrder (g : A9) : orderOf g = g.val.cycleType.lcm := by
  rw [lcm_cycleType, Subgroup.orderOf_coe]

theorem isolated7 (g : A9) : 7 ∣ orderOf g → orderOf g = 7 := by
  rw [cycleOrder]
  rcases cycleTypes g with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    rw [h] <;> decide +kernel

theorem order5_iff (g : A9) : orderOf g = 5 ↔ g.val.cycleType = {5} := by
  rw [cycleOrder]
  rcases cycleTypes g with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide +kernel

theorem order7_iff (g : A9) : orderOf g = 7 ↔ g.val.cycleType = {7} := by
  rw [cycleOrder]
  rcases cycleTypes g with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide +kernel

theorem tenSlot (g : A9) (h10 : 10 ∣ orderOf g) :
    g.val.cycleType = {2, 2, 5} := by
  rw [cycleOrder] at h10
  rcases cycleTypes g with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    rw [h] at h10 ⊢ <;> exact (by decide +kernel : _ → _) h10

def cycleClass (m : Multiset ℕ) : Finset A9 :=
  Finset.univ.filter fun g => g.val.cycleType = m

theorem count5 : (cycleClass {5}).card = 3024 := by
  simp only [cycleClass, AlternatingGroup.card_of_cycleType]
  decide +kernel

theorem count7 : (cycleClass {7}).card = 25920 := by
  simp only [cycleClass, AlternatingGroup.card_of_cycleType]
  decide +kernel

theorem count10 : (cycleClass {2, 2, 5}).card = 9072 := by
  simp only [cycleClass, AlternatingGroup.card_of_cycleType]
  decide +kernel

def cycleClasses (S : Finset (Multiset ℕ)) : Finset A9 := S.biUnion cycleClass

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

def oddTypes : Finset (Multiset ℕ) := {{7}, {9}, {3, 5}, {5}}
def primeToFiveTypes : Finset (Multiset ℕ) := {{7}, {9}}

theorem card_oddTypes : (cycleClasses oddTypes).card = 93456 := by
  rw [card_cycleClasses]
  decide +kernel

theorem card_primeToFiveTypes : (cycleClasses primeToFiveTypes).card = 66240 := by
  rw [card_cycleClasses]
  decide +kernel

theorem order_coprime_four (g : A9) (mem : g ∈ cycleClasses oddTypes) :
    Nat.Coprime 4 (orderOf g) := by
  obtain ⟨m, types, hm⟩ := Finset.mem_biUnion.mp mem
  have eq := (Finset.mem_filter.mp hm).2
  rw [cycleOrder, eq]
  simp only [oddTypes, Finset.mem_insert, Finset.mem_singleton] at types
  rcases types with rfl | rfl | rfl | rfl <;> decide +kernel

theorem order_coprime_five (g : A9) (mem : g ∈ cycleClasses primeToFiveTypes) :
    Nat.Coprime 5 (orderOf g) := by
  obtain ⟨m, types, hm⟩ := Finset.mem_biUnion.mp mem
  have eq := (Finset.mem_filter.mp hm).2
  rw [cycleOrder, eq]
  simp only [primeToFiveTypes, Finset.mem_insert, Finset.mem_singleton] at types
  rcases types with rfl | rfl <;> decide +kernel

end Order181440

#print axioms Order181440.tenSlot
#print axioms Order181440.count5
#print axioms Order181440.count7
#print axioms Order181440.count10
