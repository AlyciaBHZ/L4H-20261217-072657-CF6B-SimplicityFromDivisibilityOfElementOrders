import Mathlib.Data.Nat.Prime.Basic

namespace Nine

set_option maxHeartbeats 800000 in
private theorem small_check :
    ∀ d : Fin 321, (d.val ∣ 320) → d.val % 27 = 1 → d.val = 1 := by
  decide +kernel

theorem arithmetic {a d c : ℕ} (hc : a*c = 60480) (hd : a*d = 2240)
    (hp : 27 ∣ 1+a) (h7 : ¬ 7 ∣ c) : c = 27 := by
  have ha : 0 < a := Nat.pos_of_ne_zero (by intro h; rw [h,zero_mul] at hd; contradiction)
  have he : c = d*27 := by
    apply Nat.eq_of_mul_eq_mul_left ha
    rw [← mul_assoc,hd,hc]
    decide
  have h7d : ¬ 7 ∣ d := fun h => h7 (he.symm ▸ dvd_mul_of_dvd_left h 27)
  have hcd : Nat.Coprime d 7 := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 7)).mpr h7d |>.symm
  have hm : d ∣ 320 := hcd.dvd_of_dvd_mul_right (show d ∣ 320*7 from
    ⟨a,(Nat.mul_comm d a).trans hd |>.symm⟩)
  have hdp := dvd_mul_of_dvd_right hp d
  rw [mul_add,mul_one,mul_comm d a,hd] at hdp
  have h := small_check ⟨d, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hm)⟩ hm
    (show d % 27 = 1 by omega)
  change d = 1 at h
  rw [he,h,one_mul]

#print axioms arithmetic

end Nine
