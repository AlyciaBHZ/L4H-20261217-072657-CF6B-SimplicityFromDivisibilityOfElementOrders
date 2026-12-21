import RootClasses
import RootFibers
import RootCenter
import Mathlib.GroupTheory.Subgroup.Center

namespace Nine

open Subgroup ConjClasses

variable {G : Type} [Group G] [Finite G] {m n u v : ℕ}

theorem central_count (h : Split m n u v) (hg : Nat.card G ∣ m*n) :
    Nat.card {x : G // x^v ∈ center G} =
      Nat.card {x : G // x ∈ center G ∧ x^m = 1} * Nat.card {x : G // x^n = 1} := by
  let C := {x : G // x ∈ center G ∧ x^m = 1}
  let T := {x : G // x^v ∈ center G}
  let f : T → C := fun x => ⟨x.val^v,x.property,(split_powers h hg x.val).2.1⟩
  let _ := Fintype.ofFinite C
  have hf (r : C) : Nat.card {x : T // f x = r} = Nat.card {x : G // x^n = 1} := by
    have hc : centralizer ({r.val} : Set G) = ⊤ :=
      centralizer_eq_top_iff_subset.mpr (Set.singleton_subset_iff.mpr r.property.1)
    have e := fiber_card h hg r.val r.property.2
    rw [hc] at e
    refine Eq.trans (Nat.card_congr (α := {x : T // f x = r})
      (β := {x : G // x^v = r.val}) ?_) (e.trans (Nat.card_congr ?_))
    · exact {
        toFun := fun x => ⟨x.val.val,congrArg Subtype.val x.property⟩
        invFun := fun x => ⟨⟨x.val, x.property.symm ▸ r.property.1⟩,Subtype.ext x.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
      }
    · exact {
        toFun := fun x => ⟨x.val.val,congrArg Subtype.val x.property⟩
        invFun := fun x => ⟨⟨x.val,mem_top _⟩,Subtype.ext x.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
      }
  rw [Nat.card_congr (Equiv.sigmaFiberEquiv f).symm,Nat.card_sigma]
  simp_rw [hf]
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,← Nat.card_eq_fintype_card]

theorem noncentral_count (h : Split m n u v) (hg : Nat.card G ∣ m*n)
    (rec : ∀ r : G, r ∉ center G →
      Nat.card (centralizer ({r} : Set G)) ∣
        m * Nat.card {x : centralizer ({r} : Set G) // x^n = 1}) :
    Nat.card G ∣ m * Nat.card {x : G // x^v ∉ center G} := by
  classical
  let T := {x : G // x^v ∉ center G}
  let f : T → ConjClasses G := fun x => ConjClasses.mk (x.val^v)
  let _ := Fintype.ofFinite (ConjClasses G)
  rw [Nat.card_congr (Equiv.sigmaFiberEquiv f).symm,Nat.card_sigma,Finset.mul_sum]
  apply Finset.dvd_sum
  intro c _
  by_cases he : Nonempty {x : T // f x = c}
  · obtain ⟨⟨x,rfl⟩⟩ := he
    let r := x.val^v
    have hf : Nat.card {y : T // f y = f x} = Nat.card {y : G // ConjClasses.mk (y^v) = ConjClasses.mk r} := by
      apply Nat.card_congr
      have hn (y : G) (hy : ConjClasses.mk (y^v) = ConjClasses.mk r) : y^v ∉ center G := by
        intro hc
        exact x.property (show r ∈ center G from
          ((mk_eq_mk_iff_isConj.mp hy).eq_of_left_mem_center hc) ▸ hc)
      exact {
        toFun := fun y => ⟨y.val.val,y.property⟩
        invFun := fun y => ⟨⟨y.val,hn y.val y.property⟩,y.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
      }
    rw [hf,fiber_class_size,fiber_card h hg r (split_powers h hg x.val).2.1,
      mul_left_comm,← class_size r]
    exact Nat.mul_dvd_mul (dvd_refl _) (rec r x.property)
  · let _ := not_nonempty_iff.mp he
    simp

theorem root_dvd {G : Type} [Group G] [Finite G]
    (h : Split m n u v) (hg : Nat.card G ∣ m*n) :
    Nat.card G ∣ m * Nat.card {x : G // x^n = 1} := by
  classical
  have hnc : Nat.card G ∣ m * Nat.card {x : G // x^v ∉ center G} := by
    apply noncentral_count h hg
    intro r hr
    have ht : centralizer ({r} : Set G) ≠ ⊤ :=
      fun e => hr (centralizer_eq_top_iff_subset.mp e (Set.mem_singleton r))
    have hl : Nat.card (centralizer ({r} : Set G)) < Nat.card G := by
      simpa only [card_top] using card_lt_of_lt (lt_top_iff_ne_top.mpr ht)
    exact root_dvd (G := ↥(centralizer ({r} : Set G))) h
      ((card_subgroup_dvd_card (centralizer ({r} : Set G))).trans hg)
  have hs := Nat.card_congr (Equiv.sumCompl (fun x : G => x^v ∈ center G))
  rw [Nat.card_sum,central_count h hg] at hs
  have hall := dvd_mul_left (Nat.card G) m
  conv_rhs at hall => rw [← hs,mul_add]
  have h₁ := (Nat.dvd_add_left hnc).mp hall
  rw [mul_left_comm] at h₁
  have h₂ : Nat.card G ∣ n * (m * Nat.card {x : G // x^n = 1}) := by
    rw [← mul_assoc,mul_comm n m]
    exact dvd_mul_of_dvd_left hg _
  have ht := Nat.dvd_gcd h₁ h₂
  rwa [Nat.gcd_mul_right,(center_coprime G m n h.cop).gcd_eq_one,one_mul] at ht
termination_by Nat.card G
decreasing_by exact hl

#print axioms root_dvd
end Nine
