/-
  lang/HeckeMult7 — T48/T50, cycle 642: **the theta series of 49a's Hecke character class is multiplicative**: for every
  multiplicative w on ℤ[θ], θ = (1 + √−7)/2,  c_w(n) = Σ_{α ∈ H7, N(α) = n} w(α)  satisfies c_w(mn) = c_w(m)c_w(n) for coprime m, n
  prime to 7.  Enumeration box7 n = HeckeMult.box (4n) (4N = (2a + b)² + 7b²).
  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import lang.Uniq7
import lang.HeckeMultW

namespace HeckeMult7

open FTAChain DetChain LibInt LibGcd YMChain FiniteRecChain Euc7 Prim7 Uniq7

abbrev box7 (n : Nat) : List (Int × Int) := HeckeMult.box (8 * n)

/-- N(z) = n ⇒ |z.1|, |z.2| ≤ 8n  (7a² + (a + 4b)² = 8N, (2a + b)² + 7b² = 4N). -/
theorem abs_le7 (z : Int × Int) (n : Nat) (h : en z = Int.ofNat n) : Int.natAbs z.1 ≤ 8 * n ∧ Int.natAbs z.2 ≤ 8 * n := by
  have hn : nrm z = n := Int.ofNat.inj (by rw [nrm_cast]; exact h)
  have h4 := four_nrm z
  rw [hn] at h4
  have h8 : 7 * (Int.natAbs z.1 * Int.natAbs z.1) + Int.natAbs (z.1 + 4 * z.2) * Int.natAbs (z.1 + 4 * z.2) = 8 * n := Int.ofNat.inj (by
    show 7 * Int.ofNat (Int.natAbs z.1 * Int.natAbs z.1) + Int.ofNat (Int.natAbs (z.1 + 4 * z.2) * Int.natAbs (z.1 + 4 * z.2)) = 8 * Int.ofNat n
    rw [GaussEuclid.nas, GaussEuclid.nas, ← h]; unfold en; lib_int)
  have seven : ∀ X : Nat, X ≤ 7 * (X * X) := fun X => Nat.le_trans (HeckeMult.le_sq X) (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ (Nat.le_add_left 1 6)))
  constructor
  · exact Nat.le_trans (seven _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq h8))
  · exact Nat.le_trans (seven _) (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_of_eq h4.symm) (Nat.mul_le_mul_right n (Nat.le_add_right 4 4))))

def PD7 (n : Nat) (z : Int × Int) : Prop := en z = Int.ofNat n ∧ Prim7 z

theorem prim7_iff (z : Int × Int) :
    (ZMod.md 6 (Int.natAbs (rho z - 1)) = 0 ∨ ZMod.md 6 (Int.natAbs (rho z - 2)) = 0 ∨ ZMod.md 6 (Int.natAbs (rho z - 4)) = 0) ↔ Prim7 z := by
  constructor
  · intro h
    rcases h with h | h | h
    · obtain ⟨e, he⟩ := (HeckeMult.idv_iff 6 _).mpr h
      exact ⟨e, Or.inl (by calc rho z = (rho z - 1) + 1 := by lib_int
                               _ = _ := by rw [he]; rfl)⟩
    · obtain ⟨e, he⟩ := (HeckeMult.idv_iff 6 _).mpr h
      exact ⟨e, Or.inr (Or.inl (by calc rho z = (rho z - 2) + 2 := by lib_int
                                        _ = _ := by rw [he]; rfl))⟩
    · obtain ⟨e, he⟩ := (HeckeMult.idv_iff 6 _).mpr h
      exact ⟨e, Or.inr (Or.inr (by calc rho z = (rho z - 4) + 4 := by lib_int
                                        _ = _ := by rw [he]; rfl))⟩
  · intro ⟨e, h⟩
    rcases h with h | h | h
    · exact Or.inl ((HeckeMult.idv_iff 6 _).mp ⟨e, by rw [h]; show 7 * e + 1 - 1 = 7 * e; lib_int⟩)
    · exact Or.inr (Or.inl ((HeckeMult.idv_iff 6 _).mp ⟨e, by rw [h]; show 7 * e + 2 - 2 = 7 * e; lib_int⟩))
    · exact Or.inr (Or.inr ((HeckeMult.idv_iff 6 _).mp ⟨e, by rw [h]; show 7 * e + 4 - 4 = 7 * e; lib_int⟩))

instance (z : Int × Int) : Decidable (Prim7 z) := decidable_of_iff _ (prim7_iff z)

instance (n : Nat) (z : Int × Int) : Decidable (PD7 n z) := inferInstanceAs (Decidable (_ ∧ _))

theorem zsum7 {A : Type} : ∀ l : List A, sumK (Ring7.ring7 LibInt.intR) (fun _ => (Ring7.ring7 LibInt.intR).zero) l = (Ring7.ring7 LibInt.intR).zero
  | [] => rfl
  | _ :: l => by show (Ring7.ring7 LibInt.intR).add (Ring7.ring7 LibInt.intR).zero (sumK (Ring7.ring7 LibInt.intR) (fun _ => (Ring7.ring7 LibInt.intR).zero) l) = _; rw [zsum7 l]; exact (Ring7.ring7 LibInt.intR).zero_add _

def I7 (n : Nat) (z : Int × Int) : Int × Int := if PD7 n z then (Ring7.ring7 LibInt.intR).one else (Ring7.ring7 LibInt.intR).zero

theorem I7_pos (n : Nat) (z : Int × Int) (h : PD7 n z) : I7 n z = (Ring7.ring7 LibInt.intR).one := ite_pos' _ _ h
theorem I7_neg (n : Nat) (z : Int × Int) (h : ¬ PD7 n z) : I7 n z = (Ring7.ring7 LibInt.intR).zero := ite_neg' _ _ h

/-- c_w(n) = Σ_{α ≡ 1 (3), N(α) = n} w(α). -/
def cw7 (w : Int × Int → Int × Int) (n : Nat) : Int × Int := sumK (Ring7.ring7 LibInt.intR) (fun z => (Ring7.ring7 LibInt.intR).mul (I7 n z) (w z)) (box7 n)

/-- **c_w(mn) = c_w(m) c_w(n)** for coprime m, n prime to 3 and multiplicative w on ℤ[ω]. -/
theorem hecke_mult7 (w : Int × Int → Int × Int) (hw : ∀ α β, w ((Ring7.ring7 LibInt.intR).mul α β) = (Ring7.ring7 LibInt.intR).mul (w α) (w β)) (m n : Nat) (s t : Int) (hst : s * Int.ofNat (m + 1) + t * Int.ofNat (n + 1) = 1)
    (hm : ∀ k, Int.ofNat (m + 1) ≠ 7 * k) (hn : ∀ k, Int.ofNat (n + 1) ≠ 7 * k) :
    cw7 w ((m + 1) * (n + 1)) = (Ring7.ring7 LibInt.intR).mul (cw7 w (m + 1)) (cw7 w (n + 1)) := by
  have hM0 : Int.ofNat (m + 1) ≠ 0 := fun e => Nat.noConfusion (Int.ofNat.inj e)
  -- product of primaries of norms m, n is primary of norm mn
  have hprod : ∀ α β, PD7 (m + 1) α → PD7 (n + 1) β → PD7 ((m + 1) * (n + 1)) ((Ring7.ring7 LibInt.intR).mul α β) := fun α β ⟨h1, p1⟩ ⟨h2, p2⟩ =>
    ⟨by rw [en_mul, h1, h2]; rfl, prim7_mul _ _ p1 p2⟩
  -- Step A: expand c_m c_n with a δ over γ
  have stepA : (Ring7.ring7 LibInt.intR).mul (cw7 w (m + 1)) (cw7 w (n + 1))
      = sumK (Ring7.ring7 LibInt.intR) (fun α => sumK (Ring7.ring7 LibInt.intR) (fun β => sumK (Ring7.ring7 LibInt.intR) (fun γ => (Ring7.ring7 LibInt.intR).mul ((Ring7.ring7 LibInt.intR).mul ((Ring7.ring7 LibInt.intR).mul (I7 (m + 1) α) (I7 (n + 1) β)) (delta (Ring7.ring7 LibInt.intR) γ ((Ring7.ring7 LibInt.intR).mul α β))) (w γ)) (box7 ((m + 1) * (n + 1)))) (box7 (n + 1))) (box7 (m + 1)) := by
    unfold cw7; rw [sumK_mul]
    refine sumK_ext (Ring7.ring7 LibInt.intR) _ _ (fun α => ?_) _
    rw [mul_sumK]
    refine sumK_ext (Ring7.ring7 LibInt.intR) _ _ (fun β => ?_) _
    by_cases hα : PD7 (m + 1) α
    · by_cases hβ : PD7 (n + 1) β
      · rw [I7_pos _ _ hα, I7_pos _ _ hβ]
        have hb := abs_le7 _ _ (hprod α β hα hβ).1
        have e := HeckeMult.pick_box (Ring7.ring7 LibInt.intR) (fun γ => w γ) ((Ring7.ring7 LibInt.intR).mul α β) _ hb.1 hb.2
        rw [show sumK (Ring7.ring7 LibInt.intR) (fun γ => (Ring7.ring7 LibInt.intR).mul ((Ring7.ring7 LibInt.intR).mul ((Ring7.ring7 LibInt.intR).mul (Ring7.ring7 LibInt.intR).one (Ring7.ring7 LibInt.intR).one) (delta (Ring7.ring7 LibInt.intR) γ ((Ring7.ring7 LibInt.intR).mul α β))) (w γ)) (box7 ((m + 1) * (n + 1)))
            = sumK (Ring7.ring7 LibInt.intR) (fun γ => (Ring7.ring7 LibInt.intR).mul (delta (Ring7.ring7 LibInt.intR) γ ((Ring7.ring7 LibInt.intR).mul α β)) (w γ)) (box7 ((m + 1) * (n + 1))) from sumK_ext (Ring7.ring7 LibInt.intR) _ _ (fun γ => by lib_ring) _, e, hw]
        lib_ring
      · rw [I7_neg _ _ hβ]
        rw [sumK_ext (Ring7.ring7 LibInt.intR) _ _ (fun γ => show (Ring7.ring7 LibInt.intR).mul ((Ring7.ring7 LibInt.intR).mul ((Ring7.ring7 LibInt.intR).mul (I7 (m + 1) α) (Ring7.ring7 LibInt.intR).zero) (delta (Ring7.ring7 LibInt.intR) γ ((Ring7.ring7 LibInt.intR).mul α β))) (w γ) = (Ring7.ring7 LibInt.intR).zero by lib_ring)]
        rw [zsum7]; lib_ring
    · rw [I7_neg _ _ hα]
      rw [sumK_ext (Ring7.ring7 LibInt.intR) _ _ (fun γ => show (Ring7.ring7 LibInt.intR).mul ((Ring7.ring7 LibInt.intR).mul ((Ring7.ring7 LibInt.intR).mul (Ring7.ring7 LibInt.intR).zero (I7 (n + 1) β)) (delta (Ring7.ring7 LibInt.intR) γ ((Ring7.ring7 LibInt.intR).mul α β))) (w γ) = (Ring7.ring7 LibInt.intR).zero by lib_ring)]
      rw [zsum7]; lib_ring

  rw [stepA]
  -- swap to Σ_γ Σ_α Σ_β
  rw [sumK_ext (Ring7.ring7 LibInt.intR) _ _ (fun α => sumK_swap (Ring7.ring7 LibInt.intR) _ _ _)]
  rw [sumK_swap (Ring7.ring7 LibInt.intR)]
  unfold cw7
  refine sumK_ext (Ring7.ring7 LibInt.intR) _ _ (fun γ => ?_) _
  have e1 : sumK (Ring7.ring7 LibInt.intR) (fun α => sumK (Ring7.ring7 LibInt.intR) (fun β => (Ring7.ring7 LibInt.intR).mul ((Ring7.ring7 LibInt.intR).mul ((Ring7.ring7 LibInt.intR).mul (I7 (m + 1) α) (I7 (n + 1) β)) (delta (Ring7.ring7 LibInt.intR) γ ((Ring7.ring7 LibInt.intR).mul α β))) (w γ)) (box7 (n + 1))) (box7 (m + 1))
      = (Ring7.ring7 LibInt.intR).mul (sumK (Ring7.ring7 LibInt.intR) (fun α => sumK (Ring7.ring7 LibInt.intR) (fun β => (Ring7.ring7 LibInt.intR).mul ((Ring7.ring7 LibInt.intR).mul (I7 (m + 1) α) (I7 (n + 1) β)) (delta (Ring7.ring7 LibInt.intR) γ ((Ring7.ring7 LibInt.intR).mul α β))) (box7 (n + 1))) (box7 (m + 1))) (w γ) := by
    rw [sumK_mul]; exact sumK_ext (Ring7.ring7 LibInt.intR) _ _ (fun α => by rw [sumK_mul]) _
  rw [e1]
  by_cases hγ : PD7 ((m + 1) * (n + 1)) γ
  · rw [I7_pos _ _ hγ]
    match prim7_split γ m n s t hγ.1 hst hm hn hγ.2 with
    | ⟨α0, β0, h0, pα0, pβ0, nα0, nβ0⟩ =>
      have pt : ∀ α β, (Ring7.ring7 LibInt.intR).mul ((Ring7.ring7 LibInt.intR).mul (I7 (m + 1) α) (I7 (n + 1) β)) (delta (Ring7.ring7 LibInt.intR) γ ((Ring7.ring7 LibInt.intR).mul α β)) = (Ring7.ring7 LibInt.intR).mul (delta (Ring7.ring7 LibInt.intR) α α0) (delta (Ring7.ring7 LibInt.intR) β β0) := by
        intro α β
        by_cases hαβ : PD7 (m + 1) α ∧ PD7 (n + 1) β ∧ γ = (Ring7.ring7 LibInt.intR).mul α β
        · match hαβ with
          | ⟨hα, hβ, hg⟩ =>
            have u := uniq_split7 α β α0 β0 _ _ s t hα.1 nα0 nβ0 hst hM0 hα.2 pα0 (hg.symm.trans h0)
            rw [I7_pos _ _ hα, I7_pos _ _ hβ, ← u.1, ← u.2]
            unfold delta; rw [ite_pos' _ _ hg, ite_pos' _ _ rfl, ite_pos' _ _ rfl]; lib_ring
        · by_cases he : α = α0 ∧ β = β0
          · exfalso; apply hαβ
            rw [he.1, he.2]; exact ⟨⟨nα0, pα0⟩, ⟨nβ0, pβ0⟩, h0⟩
          · have rhs : (Ring7.ring7 LibInt.intR).mul (delta (Ring7.ring7 LibInt.intR) α α0) (delta (Ring7.ring7 LibInt.intR) β β0) = (Ring7.ring7 LibInt.intR).zero := by
              unfold delta
              by_cases h1 : α = α0
              · rw [ite_neg' _ _ (fun h2 => he ⟨h1, h2⟩), ite_pos' _ _ h1]; lib_ring
              · rw [ite_neg' _ _ h1]; lib_ring
            rw [rhs]
            by_cases hα : PD7 (m + 1) α
            · by_cases hβ : PD7 (n + 1) β
              · have hg : ¬ γ = (Ring7.ring7 LibInt.intR).mul α β := fun hg => hαβ ⟨hα, hβ, hg⟩
                unfold delta; rw [ite_neg' _ _ hg]; lib_ring
              · rw [I7_neg _ _ hβ]; lib_ring
            · rw [I7_neg _ _ hα]; lib_ring
      rw [sumK_ext (Ring7.ring7 LibInt.intR) _ _ (fun α => sumK_ext (Ring7.ring7 LibInt.intR) _ _ (fun β => pt α β) _)]
      have ba := abs_le7 α0 _ nα0
      have bb := abs_le7 β0 _ nβ0
      rw [sumK_ext (Ring7.ring7 LibInt.intR) _ _ (fun α => by rw [← mul_sumK, HeckeMult.count_box (Ring7.ring7 LibInt.intR) β0 _ bb.1 bb.2])]
      rw [sumK_ext (Ring7.ring7 LibInt.intR) _ _ (fun α => show (Ring7.ring7 LibInt.intR).mul (delta (Ring7.ring7 LibInt.intR) α α0) (Ring7.ring7 LibInt.intR).one = (Ring7.ring7 LibInt.intR).mul (delta (Ring7.ring7 LibInt.intR) α α0) (Ring7.ring7 LibInt.intR).one from rfl), ← sumK_mul,
        HeckeMult.count_box (Ring7.ring7 LibInt.intR) α0 _ ba.1 ba.2]
      lib_ring
  · rw [I7_neg _ _ hγ]
    have pt : ∀ α β, (Ring7.ring7 LibInt.intR).mul ((Ring7.ring7 LibInt.intR).mul (I7 (m + 1) α) (I7 (n + 1) β)) (delta (Ring7.ring7 LibInt.intR) γ ((Ring7.ring7 LibInt.intR).mul α β)) = (Ring7.ring7 LibInt.intR).zero := by
      intro α β
      by_cases hα : PD7 (m + 1) α
      · by_cases hβ : PD7 (n + 1) β
        · have hg : ¬ γ = (Ring7.ring7 LibInt.intR).mul α β := fun hg => hγ (by rw [hg]; exact hprod α β hα hβ)
          unfold delta; rw [ite_neg' _ _ hg]; lib_ring
        · rw [I7_neg _ _ hβ]; lib_ring
      · rw [I7_neg _ _ hα]; lib_ring
    rw [sumK_ext (Ring7.ring7 LibInt.intR) _ _ (fun α => sumK_ext (Ring7.ring7 LibInt.intR) _ _ (fun β => pt α β) _)]
    rw [sumK_ext (Ring7.ring7 LibInt.intR) _ _ (fun α => zsum7 _), zsum7]

/-- **The Hecke characters α ↦ α^k of ℚ(√−3)**: c_k(mn) = c_k(m) c_k(n). -/
theorem hecke_mult7_pow (k : Nat) (m n : Nat) (s t : Int) (hst : s * Int.ofNat (m + 1) + t * Int.ofNat (n + 1) = 1)
    (hm : ∀ k, Int.ofNat (m + 1) ≠ 7 * k) (hn : ∀ k, Int.ofNat (n + 1) ≠ 7 * k) :
    cw7 (fun z => Frobenius.pw (Ring7.ring7 LibInt.intR) z k) ((m + 1) * (n + 1)) =
      (Ring7.ring7 LibInt.intR).mul (cw7 (fun z => Frobenius.pw (Ring7.ring7 LibInt.intR) z k) (m + 1)) (cw7 (fun z => Frobenius.pw (Ring7.ring7 LibInt.intR) z k) (n + 1)) :=
  hecke_mult7 _ (fun α β => Frobenius.pw_mul _ α β k) m n s t hst hm hn

end HeckeMult7

#print axioms HeckeMult7.abs_le7
#print axioms HeckeMult7.prim7_iff
#print axioms HeckeMult7.zsum7
#print axioms HeckeMult7.I7_pos
#print axioms HeckeMult7.I7_neg
#print axioms HeckeMult7.hecke_mult7
#print axioms HeckeMult7.hecke_mult7_pow
#print axioms HeckeMult7.cw7
