import Mathlib.GroupTheory.FixedPointFree
import Mathlib.GroupTheory.Index

namespace Nine

variable {N : Type} [Group N]

private theorem cube_in_centralizer (z : N)
    (hc : Nat.card (Subgroup.centralizer ({z} : Set N)) = 27)
    (hexp : ∀ x : N, x ^ 27 = 1 → x ^ 3 = 1)
    (x : N) (hx : x ∈ Subgroup.centralizer ({z} : Set N)) : x ^ 3 = 1 := by
  let y : Subgroup.centralizer ({z} : Set N) := ⟨x, hx⟩
  have hy : y ^ 27 = 1 := by rw [← hc, pow_card_eq_one']
  apply hexp
  exact congrArg (fun a : Subgroup.centralizer ({z} : Set N) => (a : N)) hy

private theorem normalizes_centralizer {z x g : N}
    (hg : MulAut.conj g z = x)
    (h : Subgroup.centralizer ({x} : Set N) = Subgroup.centralizer ({z} : Set N)) :
    g ∈ Subgroup.normalizer (Subgroup.centralizer ({z} : Set N) : Set N) := by
  apply Subgroup.mem_normalizer_iff.mpr
  intro y
  change y ∈ Subgroup.centralizer ({z} : Set N) ↔
    MulAut.conj g y ∈ Subgroup.centralizer ({z} : Set N)
  conv_rhs => rw [← h]
  rw [Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_centralizer_singleton_iff,
    ← hg, ← map_mul, ← map_mul, (MulAut.conj g).injective.eq_iff]

theorem noCentral27 [Finite N] (hn : Nat.card N = 60480)
    (hc : ∀ x : N, orderOf x = 3 → Nat.card (Subgroup.centralizer ({x} : Set N)) = 27)
    (hconj : ∀ x y : N, orderOf x = 3 → orderOf y = 3 → IsConj x y)
    (hexp : ∀ x : N, x ^ 27 = 1 → x ^ 3 = 1) : False := by
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := N) 3 (by rw [hn]; decide)
  let P := Subgroup.centralizer ({z} : Set N)
  have hP : Nat.card P = 27 := hc z hz
  have hz1 : z ≠ 1 := (orderOf_eq_prime_iff.mp hz).2
  obtain ⟨g, hg⟩ := isConj_iff.mp (hconj z z⁻¹ hz (by rw [orderOf_inv, hz]))
  change MulAut.conj g z = z⁻¹ at hg
  have hg2 : MulAut.conj (g ^ 2) z = z := by
    rw [sq, map_mul, MulAut.mul_apply, hg, map_inv, hg, inv_inv]
  let t := g ^ 3
  have ht : t ^ 2 = 1 := by
    have h2 : g ^ 2 ∈ P := Subgroup.mem_centralizer_singleton_iff.mpr
      (mul_inv_eq_iff_eq_mul.mp hg2)
    change (g ^ 3) ^ 2 = 1
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    exact cube_in_centralizer z hP hexp _ h2
  have htz : MulAut.conj t z = z⁻¹ := by
    change MulAut.conj (g ^ (2 + 1)) z = z⁻¹
    rw [pow_succ', map_mul, MulAut.mul_apply, hg2, hg]
  have ht1 : t ≠ 1 := by
    intro he
    rw [he, map_one, MulAut.one_apply] at htz
    have hd := orderOf_dvd_of_pow_eq_one (x := z) (n := 2)
      (by rw [sq, ← mul_inv_cancel z, ← htz])
    rw [hz] at hd
    exact (by decide : ¬ 3 ∣ 2) hd
  let H := Subgroup.normalizer (P : Set N)
  have htH : t ∈ H := by
    apply normalizes_centralizer htz
    ext y
    rw [Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_centralizer_singleton_iff]
    exact ⟨fun h => by simpa only [inv_inv] using (show Commute y z⁻¹ from h).inv_right.eq,
      fun h => (show Commute y z from h).inv_right.eq⟩
  let φ : P →* P := ((MulAut.conj t).toMonoidHom.comp P.subtype).codRestrict P
    (fun x => (Subgroup.mem_normalizer_iff.mp htH x).mp x.property)
  have hfix : MonoidHom.FixedPointFree φ := by
    intro x hx
    by_contra hx1
    have ho : orderOf (x : N) = 3 :=
      orderOf_eq_prime (cube_in_centralizer z hP hexp _ x.property)
        (fun he => hx1 (Subtype.ext he))
    have he : MulAut.conj t (x : N) = x := congrArg Subtype.val hx
    have ht3 := cube_in_centralizer (x : N) (hc x ho) hexp t
      (Subgroup.mem_centralizer_singleton_iff.mpr (mul_inv_eq_iff_eq_mul.mp he))
    rw [pow_succ, ht, one_mul] at ht3
    exact ht1 ht3
  have hinv : Function.Involutive φ := by
    intro x
    apply Subtype.ext
    change MulAut.conj t (MulAut.conj t (x : N)) = x
    rw [← MulAut.mul_apply, ← map_mul, ← sq, ht, map_one, MulAut.one_apply]
  let _ : MulAction H N := MulAction.compHom N (MulAut.conj.comp H.subtype)
  have horb : MulAction.orbit H z = (P : Set N) \ {1} := by
    ext x
    rw [MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨u, rfl⟩
      refine ⟨(Subgroup.mem_normalizer_iff.mp u.property z).mp
        (Subgroup.mem_centralizer_singleton_iff.mpr rfl), ?_⟩
      change MulAut.conj (u : N) z ≠ 1
      exact (map_ne_one_iff _ (MulAut.conj (u : N)).injective).mpr hz1
    · rintro ⟨hx, hx1⟩
      have ho : orderOf x = 3 := orderOf_eq_prime (cube_in_centralizer z hP hexp x hx) hx1
      obtain ⟨u, hu⟩ := isConj_iff.mp (hconj z x hz ho)
      have hle : P ≤ Subgroup.centralizer ({x} : Set N) := by
        intro y hy
        apply Subgroup.mem_centralizer_singleton_iff.mpr
        exact congrArg Subtype.val (hfix.commute_all_of_involutive hinv ⟨y, hy⟩ ⟨x, hx⟩).eq
      have he : P = Subgroup.centralizer ({x} : Set N) :=
        Subgroup.eq_of_le_of_card_ge hle (by rw [hP, hc x ho])
      exact ⟨⟨u, normalizes_centralizer (g := u) hu he.symm⟩, hu⟩
  have hd : (MulAction.stabilizer H z).index ∣ Nat.card N :=
    (MulAction.stabilizer H z).index_dvd_card.trans H.card_subgroup_dvd_card
  rw [MulAction.index_stabilizer, horb, Set.ncard_sdiff_singleton_of_mem P.one_mem,
    ← Nat.card_coe_set_eq] at hd
  change Nat.card P - 1 ∣ Nat.card N at hd
  rw [hP, hn] at hd
  exact (by decide : ¬ 27 - 1 ∣ 60480) hd

end Nine
