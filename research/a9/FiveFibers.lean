import SylowPrimeCongruence

namespace OrderDivisibility

open Subgroup

variable {G : Type} [Group G] [Finite G]

private def centralizerIn (N : Subgroup G) (g : G) : Subgroup N :=
  (Subgroup.centralizer ({g} : Set G)).comap N.subtype

omit [Finite G] in
private theorem commutesIn {N : Subgroup G} {g : G} (n : centralizerIn N g) :
    Commute ((n.val : N) : G) g :=
  Subgroup.mem_centralizer_singleton_iff.mp n.property

private theorem centralizer_card_congr (N : Subgroup G) [N.Normal] (g : G) (hg : orderOf g = 5) :
    Nat.card N ≡ Nat.card (centralizerIn N g) [MOD 5] := by
  let C := Subgroup.zpowers g
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : MulAction C N :=
    MulAction.compHom N ((MulAut.conjNormal (H := N)).comp C.subtype)
  have hC : IsPGroup 5 C := IsPGroup.iff_card.mpr ⟨1, by
    change Nat.card (Subgroup.zpowers g) = 5 ^ 1
    rw [Nat.card_zpowers, hg, pow_one]⟩
  have same := Nat.card_congr (show MulAction.fixedPoints C N ≃ centralizerIn N g from
    Equiv.subtypeEquivRight fun n => by
      constructor
      · intro fixed
        let z : C := ⟨g, Subgroup.mem_zpowers g⟩
        have h := congrArg (fun a : N => (a : G)) (MulAction.mem_fixedPoints.mp fixed z)
        change g * (n : G) * g⁻¹ = n at h
        apply Subgroup.mem_centralizer_singleton_iff.mpr
        calc
          _ = (g * (n : G) * g⁻¹) * g := congrArg (· * g) h.symm
          _ = _ := by simp [mul_assoc]
      · intro mem
        have hc : Commute (n : G) g := Subgroup.mem_centralizer_singleton_iff.mp mem
        intro c
        obtain ⟨k, eq⟩ := Subgroup.mem_zpowers_iff.mp c.property
        apply Subtype.ext
        change (c : G) * (n : G) * (c : G)⁻¹ = n
        rw [← eq, (hc.zpow_right k).symm.eq, mul_assoc, mul_inv_cancel, mul_one])
  exact same ▸ hC.card_modEq_card_fixedPoints N

omit [Finite G] in
private theorem five_image_order (N : Subgroup G) [N.Normal] (z : G) (hz : orderOf z = 5)
    (no5 : ¬ 5 ∣ Nat.card N) : orderOf (QuotientGroup.mk' N z) = 5 := by
  let π := QuotientGroup.mk' N
  have h := orderOf_map_dvd π z
  rw [hz] at h
  apply ((by decide : Nat.Prime 5).eq_one_or_self_of_dvd _ h).resolve_left
  intro trivial
  have mem : z ∈ N := (QuotientGroup.eq_one_iff z).mp (orderOf_eq_one_iff.mp trivial)
  have hN := orderOf_dvd_natCard (⟨z, mem⟩ : N)
  rw [Subgroup.orderOf_mk, hz] at hN
  exact no5 hN

abbrev FiveFibers (N : Subgroup G) [N.Normal] :=
  ((QuotientGroup.mk : G → G ⧸ N) ⁻¹' {x | orderOf x = 5} : Set G)

omit [Finite G] in
theorem card_five_fibers (N : Subgroup G) [N.Normal] :
    Nat.card (FiveFibers N) = Nat.card N * Nat.card (OfOrder (G ⧸ N) 5) :=
  QuotientGroup.card_preimage_mk N {x | orderOf x = 5}

private theorem packingAtFive (N : Subgroup G) [N.Normal] (d e k : ℕ)
    (Ncard : Nat.card N = d) (no5 : ¬ 5 ∣ d) (multiple : d ∣ e) (modulo : e % 5 = 1)
    (fixed : ∀ z : OfOrder G 5, k ≤ Nat.card (centralizerIn N z.val)) :
    Nat.card (OfOrder G 5) * k ≤ Nat.card (FiveFibers N) := by
  let choosing (z : OfOrder G 5) : Fin k ↪ centralizerIn N z.val :=
    (Fin.castLEEmb (fixed z)).trans (Nat.equivFinOfCardPos (Nat.card_pos.ne')).symm.toEmbedding
  let value (x : OfOrder G 5 × Fin k) : G :=
    (((choosing x.1) x.2).val : G) * x.1.val
  have recover (x : OfOrder G 5 × Fin k) : value x ^ e = x.1.val := by
    let n := (choosing x.1) x.2
    have hn : (n.val : G) ^ e = 1 := by
      have h := (orderOf_dvd_natCard n.val).trans (Ncard.symm ▸ multiple)
      rw [← Subgroup.orderOf_coe] at h
      exact orderOf_dvd_iff_pow_eq_one.mp h
    change ((n.val : G) * x.1.val) ^ e = x.1.val
    rw [(commutesIn n).mul_pow, hn, one_mul, ← pow_mod_orderOf, x.1.property, modulo, pow_one]
  let map (x : OfOrder G 5 × Fin k) : FiveFibers N := ⟨value x, by
    let n := (choosing x.1) x.2
    have hN : (QuotientGroup.mk' N) (n.val : G) = 1 :=
      (QuotientGroup.eq_one_iff (n.val : G)).mpr n.val.property
    change orderOf ((QuotientGroup.mk' N) ((n.val : G) * x.1.val)) = 5
    rw [map_mul, hN, one_mul]
    exact five_image_order N _ x.1.property (Ncard.symm ▸ no5)⟩
  have injective : Function.Injective map := by
    intro x y h
    have eq : value x = value y := congrArg Subtype.val h
    have same : x.1 = y.1 := by
      apply Subtype.ext
      rw [← recover x, ← recover y, eq]
    rcases x with ⟨z, i⟩
    rcases y with ⟨w, j⟩
    change z = w at same
    subst w
    have hn : (((choosing z) i).val : G) = (((choosing z) j).val : G) :=
      mul_right_cancel eq
    have h2 : i = j := (choosing z).injective (Subtype.ext (Subtype.ext hn))
    rw [h2]
  simpa only [Nat.card_prod, Nat.card_fin] using Nat.card_le_card_of_injective map injective

theorem packing_five_of_eight (N : Subgroup G) [N.Normal] (hN : Nat.card N = 8) :
    Nat.card (OfOrder G 5) * 8 ≤ Nat.card (FiveFibers N) := by
  refine packingAtFive N 8 16 8 hN (by decide) (by decide) (by decide) ?_
  intro z
  have d := (centralizerIn N z.val).card_subgroup_dvd_card
  rw [hN] at d
  have congr := centralizer_card_congr N z.val z.property
  rw [hN] at congr
  obtain ⟨t, ht, eq⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 2)).mp
    (show Nat.card (centralizerIn N z.val) ∣ 2 ^ 3 from d)
  rw [eq] at congr ⊢
  exact (by decide +kernel : ∀ k : Fin 4, 8 ≡ 2^k.val [MOD 5] → 8 ≤ 2^k.val)
    ⟨t, by omega⟩ congr

theorem packing_five_of_sixtyFour (N : Subgroup G) [N.Normal] (hN : Nat.card N = 64) :
    Nat.card (OfOrder G 5) * 4 ≤ Nat.card (FiveFibers N) := by
  refine packingAtFive N 64 256 4 hN (by decide) (by decide) (by decide) ?_
  intro z
  have congr := centralizer_card_congr N z.val z.property
  rw [hN, Nat.ModEq] at congr
  omega

end OrderDivisibility

#print axioms OrderDivisibility.packing_five_of_eight
#print axioms OrderDivisibility.packing_five_of_sixtyFour
