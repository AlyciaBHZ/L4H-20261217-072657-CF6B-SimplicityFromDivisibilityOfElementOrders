import NineCount
import NineArithmetic
import NoCentral27

namespace Nine

open Subgroup ConjClasses

variable {N : Type} [Group N] [Finite N]

omit [Finite N] in
theorem eq_cube {y z : N} (h : IsConj y z) (hz : z^3 = 1) : y^3 = 1 := by
  obtain ⟨g,hg⟩ := isConj_iff.mp h
  change MulAut.conj g y = z at hg
  apply (MulAut.conj g).injective
  rw [map_pow,hg,hz,map_one]

theorem only_class (hn : Nat.card N = 60480)
    (hb : Nat.card {x : N // x^2240 ≠ 1} ≤ 2240)
    (z : N) (hz : orderOf z = 3) :
    Nat.card {x : N // x^27 = 1} = 1 + Nat.card (ConjClasses.mk z).carrier := by
  classical
  have hz' := (orderOf_eq_prime_iff.mp hz).2
  have h27 : z^27 = 1 := orderOf_dvd_iff_pow_eq_one.mp (by rw [hz]; decide)
  have he := (exhaustive hn hb z h27 hz').2
  let f : {x : N // x^27 = 1} → Unit ⊕ (ConjClasses.mk z).carrier :=
    fun x => if h : x.val = 1 then .inl () else
      .inr ⟨x.val,mem_carrier_iff_mk_eq.mpr (mk_eq_mk_iff_isConj.mpr (he _ x.property h))⟩
  have hmem (y : (ConjClasses.mk z).carrier) : IsConj y.val z :=
    mk_eq_mk_iff_isConj.mp (mem_carrier_iff_mk_eq.mp y.property)
  have hnz (y : (ConjClasses.mk z).carrier) : y.val ≠ 1 := by
    intro h
    exact hz' (((hmem y).eq_of_left_mem_center (h.symm ▸ (center N).one_mem)).symm.trans h)
  have hy (y : (ConjClasses.mk z).carrier) : y.val^27 = 1 := by
    have e := eq_cube (hmem y) (orderOf_eq_prime_iff.mp hz).1
    rw [show 27 = 3*9 by decide,pow_mul,e,one_pow]
  let g : Unit ⊕ (ConjClasses.mk z).carrier → {x : N // x^27 = 1}
    | .inl _ => ⟨1,one_pow _⟩
    | .inr y => ⟨y.val,hy y⟩
  have e : {x : N // x^27 = 1} ≃ Unit ⊕ (ConjClasses.mk z).carrier := {
    toFun := f
    invFun := g
    left_inv := by
      intro x
      unfold f
      split
      · exact Subtype.ext (by assumption : x.val = 1).symm
      · rfl
    right_inv := by
      rintro (u | y)
      · simp [g,f]
      · simp [g,f,hnz y]
  }
  rw [Nat.card_congr e,Nat.card_sum,Nat.card_unique]

theorem exclude (hn : Nat.card N = 60480)
    (hb : Nat.card {x : N // x^2240 ≠ 1} ≤ 2240)
    (h21 : ∀ x : N, ¬ 21 ∣ orderOf x) : False := by
  have hpow (x : N) (hx : orderOf x = 3) : x^27 = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp (by rw [hx]; decide)
  have horb (x : N) (hx : orderOf x = 3) :=
    exhaustive hn hb x (hpow x hx) (orderOf_eq_prime_iff.mp hx).2
  apply noCentral27 hn
  · intro x hx
    have hd := root_dvd second_split (G := N) (by rw [hn])
    rw [hn,only_class hn hb x hx] at hd
    have hp : 27 ∣ 1 + Nat.card (ConjClasses.mk x).carrier := by omega
    refine arithmetic ((class_size x).trans hn) (horb x hx).1.symm hp ?_
    intro h7
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    obtain ⟨y,hy⟩ := exists_prime_orderOf_dvd_card' (G := centralizer ({x} : Set N)) 7 h7
    have h : Commute (y.val : N) x := mem_centralizer_singleton_iff.mp y.property
    have he : orderOf (y.val : N) = 7 := (Subgroup.orderOf_coe y).trans hy
    apply h21 (y.val * x)
    rw [h.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [he,hx]; decide),he,hx]
  · intro x y hx hy
    exact (horb y hy).2 x (hpow x hx) (orderOf_eq_prime_iff.mp hx).2
  · intro x hx
    by_cases h : x = 1
    · rw [h,one_pow]
    obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card' (G := N) 3 (by rw [hn]; decide)
    exact eq_cube ((horb z hz).2 x hx h) (orderOf_eq_prime_iff.mp hz).1

#print axioms exclude
end Nine
