import Mathlib.GroupTheory.GroupAction.CardCommute
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.GroupTheory.Index

namespace Nine

open Subgroup ConjClasses

variable {G : Type} [Group G] [Finite G]

theorem class_size (x : G) :
    Nat.card (ConjClasses.mk x).carrier * Nat.card (centralizer ({x} : Set G)) = Nat.card G := by
  classical
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite (ConjClasses.mk x).carrier
  let _ := Fintype.ofFinite (MulAction.stabilizer (ConjAct G) x)
  have hc : Nat.card (centralizer ({x} : Set G)) =
      Nat.card (MulAction.stabilizer (ConjAct G) x) := by
    rw [centralizer_eq_comap_stabilizer]
    rfl
  have hm : Nat.card (ConjClasses.mk x).carrier = Nat.card G / Nat.card (centralizer ({x} : Set G)) := by
    rw [hc]
    simp only [Nat.card_eq_fintype_card]
    exact ConjClasses.card_carrier x
  rw [hm]
  exact Nat.div_mul_cancel (card_subgroup_dvd_card _)

omit [Finite G] in
theorem same_fiber (v : ℕ) (r s : G) (h : IsConj r s) :
    Nat.card {x : G // x^v = r} = Nat.card {x : G // x^v = s} := by
  obtain ⟨g,hg⟩ := isConj_iff.mp h
  apply Nat.card_congr
  apply (MulAut.conj g).toEquiv.subtypeEquiv
  intro x
  change x^v = r ↔ (MulAut.conj g x)^v = s
  rw [← map_pow,← show MulAut.conj g r = s from hg]
  exact (MulAut.conj g).injective.eq_iff.symm

theorem fiber_class_size (v : ℕ) (r : G) :
    Nat.card {x : G // ConjClasses.mk (x^v) = ConjClasses.mk r} =
      Nat.card (ConjClasses.mk r).carrier * Nat.card {x : G // x^v = r} := by
  classical
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite (ConjClasses.mk r).carrier
  let f : {x : G // ConjClasses.mk (x^v) = ConjClasses.mk r} → (ConjClasses.mk r).carrier :=
    fun x => ⟨x.val^v,mem_carrier_iff_mk_eq.mpr x.property⟩
  rw [Nat.card_congr (Equiv.sigmaFiberEquiv f).symm]
  have h (s : (ConjClasses.mk r).carrier) :
      Nat.card {x // f x = s} = Nat.card {x : G // x^v = r} := by
    rw [← same_fiber v s.val r (mk_eq_mk_iff_isConj.mp (mem_carrier_iff_mk_eq.mp s.property))]
    apply Nat.card_congr
    exact {
      toFun := fun x => ⟨x.val.val,congrArg Subtype.val x.property⟩
      invFun := fun x => ⟨⟨x.val,by rw [x.property]; exact mem_carrier_iff_mk_eq.mp s.property⟩,
        Subtype.ext x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
    }
  rw [Nat.card_sigma]
  simp_rw [h]
  simp [Nat.card_eq_fintype_card]

#print axioms fiber_class_size
end Nine
