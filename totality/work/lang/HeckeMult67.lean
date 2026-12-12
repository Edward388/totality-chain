/-
  lang/HeckeMult67 — T48/T50, T48: **the theta series of ℚ(√−67)'s Hecke character class is multiplicative**: for every
  multiplicative w on ℤ[θ], θ = (1 + √−67)/2,  c_w(n) = Σ_{α ∈ H67, N(α) = n} w(α)  satisfies c_w(mn) = c_w(m)c_w(n) for coprime m, n
  prime to 67.  Enumeration box67 n = HeckeMult.box (68n).
  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import lang.Uniq67
import lang.HeckeMultW

namespace HeckeMult67

open FTAChain DetChain LibInt LibGcd YMChain FiniteRecChain Euc67 Prim67 Uniq67

abbrev box67 (n : Nat) : List (Int × Int) := HeckeMult.box (68 * n)

/-- N(z) = n ⇒ |z.1|, |z.2| ≤ 68n  (67a² + (a + 34b)² = 68N, (2a + b)² + 67b² = 4N). -/
theorem abs_le67 (z : Int × Int) (n : Nat) (h : en z = Int.ofNat n) : Int.natAbs z.1 ≤ 68 * n ∧ Int.natAbs z.2 ≤ 68 * n := by
  have hn : nrm z = n := Int.ofNat.inj (by rw [nrm_cast]; exact h)
  have h4 := four_nrm z
  rw [hn] at h4
  have h8 : 67 * (Int.natAbs z.1 * Int.natAbs z.1) + Int.natAbs (z.1 + 34 * z.2) * Int.natAbs (z.1 + 34 * z.2) = 68 * n := Int.ofNat.inj (by
    show 67 * Int.ofNat (Int.natAbs z.1 * Int.natAbs z.1) + Int.ofNat (Int.natAbs (z.1 + 34 * z.2) * Int.natAbs (z.1 + 34 * z.2)) = 68 * Int.ofNat n
    rw [GaussEuclid.nas, GaussEuclid.nas, ← h]; unfold en; lib_int)
  have seven : ∀ X : Nat, X ≤ 67 * (X * X) := fun X => Nat.le_trans (HeckeMult.le_sq X) (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ (Nat.le_add_left 1 66)))
  constructor
  · exact Nat.le_trans (seven _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq h8))
  · exact Nat.le_trans (seven _) (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_of_eq h4.symm) (Nat.mul_le_mul_right n (Nat.le_add_right 4 64))))

def PD67 (n : Nat) (z : Int × Int) : Prop := en z = Int.ofNat n ∧ Prim67 z

instance (n : Nat) (z : Int × Int) : Decidable (PD67 n z) := inferInstanceAs (Decidable (_ ∧ _))

theorem zsum67 {A : Type} : ∀ l : List A, sumK (Ring67.ring67 LibInt.intR) (fun _ => (Ring67.ring67 LibInt.intR).zero) l = (Ring67.ring67 LibInt.intR).zero
  | [] => rfl
  | _ :: l => by show (Ring67.ring67 LibInt.intR).add (Ring67.ring67 LibInt.intR).zero (sumK (Ring67.ring67 LibInt.intR) (fun _ => (Ring67.ring67 LibInt.intR).zero) l) = _; rw [zsum67 l]; exact (Ring67.ring67 LibInt.intR).zero_add _

def I67 (n : Nat) (z : Int × Int) : Int × Int := if PD67 n z then (Ring67.ring67 LibInt.intR).one else (Ring67.ring67 LibInt.intR).zero

theorem I67_pos (n : Nat) (z : Int × Int) (h : PD67 n z) : I67 n z = (Ring67.ring67 LibInt.intR).one := ite_pos' _ _ h
theorem I67_neg (n : Nat) (z : Int × Int) (h : ¬ PD67 n z) : I67 n z = (Ring67.ring67 LibInt.intR).zero := ite_neg' _ _ h

/-- c_w(n) = Σ_{α ≡ 1 (3), N(α) = n} w(α). -/
def cw67 (w : Int × Int → Int × Int) (n : Nat) : Int × Int := sumK (Ring67.ring67 LibInt.intR) (fun z => (Ring67.ring67 LibInt.intR).mul (I67 n z) (w z)) (box67 n)

/-- **c_w(mn) = c_w(m) c_w(n)** for coprime m, n prime to 3 and multiplicative w on ℤ[ω]. -/
theorem hecke_mult67 (w : Int × Int → Int × Int) (hw : ∀ α β, w ((Ring67.ring67 LibInt.intR).mul α β) = (Ring67.ring67 LibInt.intR).mul (w α) (w β)) (m n : Nat) (s t : Int) (hst : s * Int.ofNat (m + 1) + t * Int.ofNat (n + 1) = 1)
    (hm : ∀ k, Int.ofNat (m + 1) ≠ 67 * k) (hn : ∀ k, Int.ofNat (n + 1) ≠ 67 * k) :
    cw67 w ((m + 1) * (n + 1)) = (Ring67.ring67 LibInt.intR).mul (cw67 w (m + 1)) (cw67 w (n + 1)) := by
  have hM0 : Int.ofNat (m + 1) ≠ 0 := fun e => Nat.noConfusion (Int.ofNat.inj e)
  -- product of primaries of norms m, n is primary of norm mn
  have hprod : ∀ α β, PD67 (m + 1) α → PD67 (n + 1) β → PD67 ((m + 1) * (n + 1)) ((Ring67.ring67 LibInt.intR).mul α β) := fun α β ⟨h1, p1⟩ ⟨h2, p2⟩ =>
    ⟨by rw [en_mul, h1, h2]; rfl, prim_mul _ _ p1 p2⟩
  -- Step A: expand c_m c_n with a δ over γ
  have stepA : (Ring67.ring67 LibInt.intR).mul (cw67 w (m + 1)) (cw67 w (n + 1))
      = sumK (Ring67.ring67 LibInt.intR) (fun α => sumK (Ring67.ring67 LibInt.intR) (fun β => sumK (Ring67.ring67 LibInt.intR) (fun γ => (Ring67.ring67 LibInt.intR).mul ((Ring67.ring67 LibInt.intR).mul ((Ring67.ring67 LibInt.intR).mul (I67 (m + 1) α) (I67 (n + 1) β)) (delta (Ring67.ring67 LibInt.intR) γ ((Ring67.ring67 LibInt.intR).mul α β))) (w γ)) (box67 ((m + 1) * (n + 1)))) (box67 (n + 1))) (box67 (m + 1)) := by
    unfold cw67; rw [sumK_mul]
    refine sumK_ext (Ring67.ring67 LibInt.intR) _ _ (fun α => ?_) _
    rw [mul_sumK]
    refine sumK_ext (Ring67.ring67 LibInt.intR) _ _ (fun β => ?_) _
    by_cases hα : PD67 (m + 1) α
    · by_cases hβ : PD67 (n + 1) β
      · rw [I67_pos _ _ hα, I67_pos _ _ hβ]
        have hb := abs_le67 _ _ (hprod α β hα hβ).1
        have e := HeckeMult.pick_box (Ring67.ring67 LibInt.intR) (fun γ => w γ) ((Ring67.ring67 LibInt.intR).mul α β) _ hb.1 hb.2
        rw [show sumK (Ring67.ring67 LibInt.intR) (fun γ => (Ring67.ring67 LibInt.intR).mul ((Ring67.ring67 LibInt.intR).mul ((Ring67.ring67 LibInt.intR).mul (Ring67.ring67 LibInt.intR).one (Ring67.ring67 LibInt.intR).one) (delta (Ring67.ring67 LibInt.intR) γ ((Ring67.ring67 LibInt.intR).mul α β))) (w γ)) (box67 ((m + 1) * (n + 1)))
            = sumK (Ring67.ring67 LibInt.intR) (fun γ => (Ring67.ring67 LibInt.intR).mul (delta (Ring67.ring67 LibInt.intR) γ ((Ring67.ring67 LibInt.intR).mul α β)) (w γ)) (box67 ((m + 1) * (n + 1))) from sumK_ext (Ring67.ring67 LibInt.intR) _ _ (fun γ => by lib_ring) _, e, hw]
        lib_ring
      · rw [I67_neg _ _ hβ]
        rw [sumK_ext (Ring67.ring67 LibInt.intR) _ _ (fun γ => show (Ring67.ring67 LibInt.intR).mul ((Ring67.ring67 LibInt.intR).mul ((Ring67.ring67 LibInt.intR).mul (I67 (m + 1) α) (Ring67.ring67 LibInt.intR).zero) (delta (Ring67.ring67 LibInt.intR) γ ((Ring67.ring67 LibInt.intR).mul α β))) (w γ) = (Ring67.ring67 LibInt.intR).zero by lib_ring)]
        rw [zsum67]; lib_ring
    · rw [I67_neg _ _ hα]
      rw [sumK_ext (Ring67.ring67 LibInt.intR) _ _ (fun γ => show (Ring67.ring67 LibInt.intR).mul ((Ring67.ring67 LibInt.intR).mul ((Ring67.ring67 LibInt.intR).mul (Ring67.ring67 LibInt.intR).zero (I67 (n + 1) β)) (delta (Ring67.ring67 LibInt.intR) γ ((Ring67.ring67 LibInt.intR).mul α β))) (w γ) = (Ring67.ring67 LibInt.intR).zero by lib_ring)]
      rw [zsum67]; lib_ring

  rw [stepA]
  -- swap to Σ_γ Σ_α Σ_β
  rw [sumK_ext (Ring67.ring67 LibInt.intR) _ _ (fun α => sumK_swap (Ring67.ring67 LibInt.intR) _ _ _)]
  rw [sumK_swap (Ring67.ring67 LibInt.intR)]
  unfold cw67
  refine sumK_ext (Ring67.ring67 LibInt.intR) _ _ (fun γ => ?_) _
  have e1 : sumK (Ring67.ring67 LibInt.intR) (fun α => sumK (Ring67.ring67 LibInt.intR) (fun β => (Ring67.ring67 LibInt.intR).mul ((Ring67.ring67 LibInt.intR).mul ((Ring67.ring67 LibInt.intR).mul (I67 (m + 1) α) (I67 (n + 1) β)) (delta (Ring67.ring67 LibInt.intR) γ ((Ring67.ring67 LibInt.intR).mul α β))) (w γ)) (box67 (n + 1))) (box67 (m + 1))
      = (Ring67.ring67 LibInt.intR).mul (sumK (Ring67.ring67 LibInt.intR) (fun α => sumK (Ring67.ring67 LibInt.intR) (fun β => (Ring67.ring67 LibInt.intR).mul ((Ring67.ring67 LibInt.intR).mul (I67 (m + 1) α) (I67 (n + 1) β)) (delta (Ring67.ring67 LibInt.intR) γ ((Ring67.ring67 LibInt.intR).mul α β))) (box67 (n + 1))) (box67 (m + 1))) (w γ) := by
    rw [sumK_mul]; exact sumK_ext (Ring67.ring67 LibInt.intR) _ _ (fun α => by rw [sumK_mul]) _
  rw [e1]
  by_cases hγ : PD67 ((m + 1) * (n + 1)) γ
  · rw [I67_pos _ _ hγ]
    match prim67_split γ m n s t hγ.1 hst hm hn hγ.2 with
    | ⟨α0, β0, h0, pα0, pβ0, nα0, nβ0⟩ =>
      have pt : ∀ α β, (Ring67.ring67 LibInt.intR).mul ((Ring67.ring67 LibInt.intR).mul (I67 (m + 1) α) (I67 (n + 1) β)) (delta (Ring67.ring67 LibInt.intR) γ ((Ring67.ring67 LibInt.intR).mul α β)) = (Ring67.ring67 LibInt.intR).mul (delta (Ring67.ring67 LibInt.intR) α α0) (delta (Ring67.ring67 LibInt.intR) β β0) := by
        intro α β
        by_cases hαβ : PD67 (m + 1) α ∧ PD67 (n + 1) β ∧ γ = (Ring67.ring67 LibInt.intR).mul α β
        · match hαβ with
          | ⟨hα, hβ, hg⟩ =>
            have u := uniq_split67 α β α0 β0 _ _ s t hα.1 nα0 nβ0 hst hM0 hα.2 pα0 (hg.symm.trans h0)
            rw [I67_pos _ _ hα, I67_pos _ _ hβ, ← u.1, ← u.2]
            unfold delta; rw [ite_pos' _ _ hg, ite_pos' _ _ rfl, ite_pos' _ _ rfl]; lib_ring
        · by_cases he : α = α0 ∧ β = β0
          · exfalso; apply hαβ
            rw [he.1, he.2]; exact ⟨⟨nα0, pα0⟩, ⟨nβ0, pβ0⟩, h0⟩
          · have rhs : (Ring67.ring67 LibInt.intR).mul (delta (Ring67.ring67 LibInt.intR) α α0) (delta (Ring67.ring67 LibInt.intR) β β0) = (Ring67.ring67 LibInt.intR).zero := by
              unfold delta
              by_cases h1 : α = α0
              · rw [ite_neg' _ _ (fun h2 => he ⟨h1, h2⟩), ite_pos' _ _ h1]; lib_ring
              · rw [ite_neg' _ _ h1]; lib_ring
            rw [rhs]
            by_cases hα : PD67 (m + 1) α
            · by_cases hβ : PD67 (n + 1) β
              · have hg : ¬ γ = (Ring67.ring67 LibInt.intR).mul α β := fun hg => hαβ ⟨hα, hβ, hg⟩
                unfold delta; rw [ite_neg' _ _ hg]; lib_ring
              · rw [I67_neg _ _ hβ]; lib_ring
            · rw [I67_neg _ _ hα]; lib_ring
      rw [sumK_ext (Ring67.ring67 LibInt.intR) _ _ (fun α => sumK_ext (Ring67.ring67 LibInt.intR) _ _ (fun β => pt α β) _)]
      have ba := abs_le67 α0 _ nα0
      have bb := abs_le67 β0 _ nβ0
      rw [sumK_ext (Ring67.ring67 LibInt.intR) _ _ (fun α => by rw [← mul_sumK, HeckeMult.count_box (Ring67.ring67 LibInt.intR) β0 _ bb.1 bb.2])]
      rw [sumK_ext (Ring67.ring67 LibInt.intR) _ _ (fun α => show (Ring67.ring67 LibInt.intR).mul (delta (Ring67.ring67 LibInt.intR) α α0) (Ring67.ring67 LibInt.intR).one = (Ring67.ring67 LibInt.intR).mul (delta (Ring67.ring67 LibInt.intR) α α0) (Ring67.ring67 LibInt.intR).one from rfl), ← sumK_mul,
        HeckeMult.count_box (Ring67.ring67 LibInt.intR) α0 _ ba.1 ba.2]
      lib_ring
  · rw [I67_neg _ _ hγ]
    have pt : ∀ α β, (Ring67.ring67 LibInt.intR).mul ((Ring67.ring67 LibInt.intR).mul (I67 (m + 1) α) (I67 (n + 1) β)) (delta (Ring67.ring67 LibInt.intR) γ ((Ring67.ring67 LibInt.intR).mul α β)) = (Ring67.ring67 LibInt.intR).zero := by
      intro α β
      by_cases hα : PD67 (m + 1) α
      · by_cases hβ : PD67 (n + 1) β
        · have hg : ¬ γ = (Ring67.ring67 LibInt.intR).mul α β := fun hg => hγ (by rw [hg]; exact hprod α β hα hβ)
          unfold delta; rw [ite_neg' _ _ hg]; lib_ring
        · rw [I67_neg _ _ hβ]; lib_ring
      · rw [I67_neg _ _ hα]; lib_ring
    rw [sumK_ext (Ring67.ring67 LibInt.intR) _ _ (fun α => sumK_ext (Ring67.ring67 LibInt.intR) _ _ (fun β => pt α β) _)]
    rw [sumK_ext (Ring67.ring67 LibInt.intR) _ _ (fun α => zsum67 _), zsum67]

/-- **The Hecke characters α ↦ α^k of ℚ(√−3)**: c_k(mn) = c_k(m) c_k(n). -/
theorem hecke_mult67_pow (k : Nat) (m n : Nat) (s t : Int) (hst : s * Int.ofNat (m + 1) + t * Int.ofNat (n + 1) = 1)
    (hm : ∀ k, Int.ofNat (m + 1) ≠ 67 * k) (hn : ∀ k, Int.ofNat (n + 1) ≠ 67 * k) :
    cw67 (fun z => Frobenius.pw (Ring67.ring67 LibInt.intR) z k) ((m + 1) * (n + 1)) =
      (Ring67.ring67 LibInt.intR).mul (cw67 (fun z => Frobenius.pw (Ring67.ring67 LibInt.intR) z k) (m + 1)) (cw67 (fun z => Frobenius.pw (Ring67.ring67 LibInt.intR) z k) (n + 1)) :=
  hecke_mult67 _ (fun α β => Frobenius.pw_mul _ α β k) m n s t hst hm hn

end HeckeMult67

#print axioms HeckeMult67.abs_le67
#print axioms HeckeMult67.zsum67
#print axioms HeckeMult67.I67_pos
#print axioms HeckeMult67.I67_neg
#print axioms HeckeMult67.hecke_mult67
#print axioms HeckeMult67.hecke_mult67_pow
#print axioms HeckeMult67.cw67
