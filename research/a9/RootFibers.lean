import Mathlib.GroupTheory.GroupAction.CardCommute
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Group

namespace Nine

open Subgroup

structure Split (m n u v : ℕ) : Prop where
  mu : m ∣ u
  nv : n ∣ v
  sum : u + v = m*n + 1
  cop : Nat.Coprime m n

variable {G : Type} [Group G] {m n u v : ℕ}

theorem split_powers (h : Split m n u v) (hg : Nat.card G ∣ m*n) (x : G) :
    (x^u)^n = 1 ∧ (x^v)^m = 1 ∧ x^u*x^v = x := by
  have he := (orderOf_dvd_natCard x).trans hg
  refine ⟨?_,?_,?_⟩
  · rw [← pow_mul]
    exact orderOf_dvd_iff_pow_eq_one.mp (he.trans (Nat.mul_dvd_mul h.mu (dvd_refl n)))
  · rw [← pow_mul, Nat.mul_comm v]
    exact orderOf_dvd_iff_pow_eq_one.mp (he.trans (Nat.mul_dvd_mul_left m h.nv))
  · rw [← pow_add,h.sum,pow_succ,orderOf_dvd_iff_pow_eq_one.mp he,one_mul]

theorem fiber_card (h : Split m n u v) (hg : Nat.card G ∣ m*n)
    (r : G) (hr : r^m = 1) :
    Nat.card {x : G // x^v = r} =
      Nat.card {y : centralizer ({r} : Set G) // y^n = 1} := by
  let C := centralizer ({r} : Set G)
  have fwd (x : G) (hx : x^v = r) : x^u ∈ C := by
    rw [show C = centralizer ({r} : Set G) from rfl, mem_centralizer_singleton_iff, ← hx]
    exact (Commute.pow_pow_self x _ _).eq
  have bwd (y : C) (hy : y^n = 1) : (y.val*r)^v = r ∧ (y.val*r)^u = y.val := by
    have hc : Commute y.val r := mem_centralizer_singleton_iff.mp y.property
    have hy' : y.val ^ n = 1 := congrArg (fun z : C => z.val) hy
    have hy0 := orderOf_dvd_iff_pow_eq_one.mp
      ((orderOf_dvd_iff_pow_eq_one.mpr hy').trans h.nv)
    have hr0 := orderOf_dvd_iff_pow_eq_one.mp
      ((orderOf_dvd_iff_pow_eq_one.mpr hr).trans h.mu)
    have ey := (split_powers h hg y.val).2.2
    have er := (split_powers h hg r).2.2
    rw [hy0,mul_one] at ey
    rw [hr0,one_mul] at er
    rw [hc.mul_pow,hc.mul_pow,hy0,hr0,one_mul,mul_one]
    exact ⟨er,ey⟩
  apply Nat.card_congr
  exact {
    toFun := fun x => ⟨⟨x.val^u, fwd x.val x.property⟩,
      Subtype.ext (split_powers h hg x.val).1⟩
    invFun := fun y => ⟨y.val.val*r,(bwd y.val y.property).1⟩
    left_inv := fun x => Subtype.ext ((congrArg (fun t => x.val^u*t) x.property.symm).trans
      (split_powers h hg x.val).2.2)
    right_inv := fun y => Subtype.ext (Subtype.ext (bwd y.val y.property).2)
  }

#print axioms fiber_card
end Nine
