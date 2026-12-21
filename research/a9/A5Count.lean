import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic

open Equiv

abbrev A5 := alternatingGroup (Fin 5)

def primeOrder (p : ℕ) (g : A5) : Bool := decide (g ^ p = 1 ∧ g ≠ 1)

theorem card3 : (Finset.univ.filter fun g : A5 => primeOrder 3 g = true).card = 20 := by
  decide +kernel

theorem card5 : (Finset.univ.filter fun g : A5 => primeOrder 5 g = true).card = 24 := by
  decide +kernel

theorem prime_spectrum : ∀ g : A5, g = 1 ∨ g ^ 2 = 1 ∨ g ^ 3 = 1 ∨ g ^ 5 = 1 := by
  decide +kernel

#print axioms card3
#print axioms card5
#print axioms prime_spectrum
