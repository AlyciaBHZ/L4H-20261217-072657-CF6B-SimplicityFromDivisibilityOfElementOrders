import RootPartition

namespace Nine

open Subgroup ConjClasses
variable {N : Type} [Group N] [Finite N]

theorem first_split : Split 27 2240 2241 58240 :=
  ⟨by decide,by decide,by decide,by decide⟩

theorem second_split : Split 2240 27 58240 2241 :=
  ⟨by decide,by decide,by decide,by decide⟩

omit [Finite N] in
theorem fix_three (x : N) (hx : x^27 = 1) : x^58240 = x := by
  rw [show 58240 = 27*2157+1 by decide,pow_succ,pow_mul,hx,one_pow,one_mul]

theorem exhaustive (hn : Nat.card N = 60480)
    (hb : Nat.card {x : N // x^2240 ≠ 1} ≤ 2240)
    (z : N) (hz : z^27 = 1) (hz' : z ≠ 1) :
    2240 = Nat.card (ConjClasses.mk z).carrier *
      Nat.card {y : centralizer ({z} : Set N) // y^2240 = 1} ∧
    ∀ y : N, y^27 = 1 → y ≠ 1 → IsConj y z := by
  let C := centralizer ({z} : Set N)
  let F := {x : N // ConjClasses.mk (x^58240) = ConjClasses.mk z}
  let S := {x : N // x^2240 ≠ 1}
  have hg : Nat.card N ∣ 27*2240 := hn.dvd
  have size : Nat.card F = Nat.card (ConjClasses.mk z).carrier *
      Nat.card {y : C // y^2240 = 1} :=
    (fiber_class_size 58240 z).trans (congrArg _ (fiber_card first_split hg z hz))
  have dvd : Nat.card N ∣ 27 * Nat.card F := by
    have h := root_dvd first_split ((card_subgroup_dvd_card C).trans hg)
    rw [size,mul_left_comm,← class_size z]
    exact Nat.mul_dvd_mul (dvd_refl _) h
  have hp : 0 < Nat.card F := by
    let _ : Nonempty F := ⟨⟨z,congrArg ConjClasses.mk (fix_three z hz)⟩⟩
    exact Nat.card_pos
  have lower : 2240 ≤ Nat.card F := by
    rw [hn] at dvd
    have he := Nat.le_of_dvd (Nat.mul_pos (by decide) hp) dvd
    omega
  have inh (x : F) : x.val^2240 ≠ 1 := by
    intro hx
    have he := mk_eq_mk_iff_isConj.mp x.property
    have kill (y : N) (h : y^2240 = 1) : y^58240 = 1 := by
      rw [show 58240 = 2240*26 by decide,pow_mul,h,one_pow]
    rw [kill x.val hx] at he
    exact hz' (he.eq_of_left_mem_center (center N).one_mem).symm
  let j : F → S := fun x => ⟨x.val,inh x⟩
  have hj : Function.Injective j := fun _ _ e =>
    Subtype.ext (congrArg (fun t : S => t.val) e)
  have high := (Nat.card_le_card_of_injective j hj).trans hb
  refine ⟨(le_antisymm lower high).trans size, ?_⟩
  intro y hy hy'
  have hys : y^2240 ≠ 1 := by
    intro hy0
    apply hy'
    rw [← fix_three y hy,show 58240 = 2240*26 by decide,pow_mul,hy0,one_pow]
  obtain ⟨x,he⟩ := (hj.bijective_of_nat_card_le (hb.trans lower)).2 ⟨y,hys⟩
  have he' : x.val = y := congrArg Subtype.val he
  have hm := mk_eq_mk_iff_isConj.mp x.property
  rwa [he',fix_three y hy] at hm

#print axioms exhaustive

end Nine
