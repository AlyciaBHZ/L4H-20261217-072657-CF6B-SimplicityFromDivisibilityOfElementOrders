import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Subgroup.Center

namespace Nine

theorem center_coprime (G : Type) [Group G] [Finite G] (m n : ℕ) (h : Nat.Coprime m n) :
    Nat.Coprime (Nat.card {x : G // x ∈ Subgroup.center G ∧ x ^ m = 1}) n := by
  let K : Subgroup G := {
    carrier := {x | x ∈ Subgroup.center G ∧ x ^ m = 1}
    one_mem' := ⟨(Subgroup.center G).one_mem, one_pow m⟩
    mul_mem' := by
      intro x y hx hy
      have hxy : Commute x y := Subgroup.mem_center_iff.mp hy.1 x
      exact ⟨(Subgroup.center G).mul_mem hx.1 hy.1,
        by rw [hxy.mul_pow, hx.2, hy.2, one_mul]⟩
    inv_mem' := by
      intro x hx
      exact ⟨(Subgroup.center G).inv_mem hx.1, by rw [inv_pow, hx.2, inv_one]⟩ }
  change Nat.Coprime (Nat.card K) n
  by_contra hK
  obtain ⟨p, hp, hpK, hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hK
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := K) p hpK
  have hxm : x ^ m = 1 := Subtype.ext x.property.2
  have hpm : p ∣ m := hx ▸ orderOf_dvd_of_pow_eq_one hxm
  exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hpm, hpn⟩ h

end Nine
