/-
  lang/HeckeMult163 — T48/T50, T48: **the theta series of ℚ(√−163)'s Hecke character class is multiplicative**: for every
  multiplicative w on ℤ[θ], θ = (1 + √−163)/2,  c_w(n) = Σ_{α ∈ H163, N(α) = n} w(α)  satisfies c_w(mn) = c_w(m)c_w(n) for coprime m, n
  prime to 163.  Enumeration box163 n = HeckeMult.box (164n).
  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import lang.Uniq163
import lang.HeckeMultW

namespace HeckeMult163

open FTAChain DetChain LibInt LibGcd YMChain FiniteRecChain Euc163 Prim163 Uniq163

abbrev box163 (n : Nat) : List (Int × Int) := HeckeMult.box (164 * n)

/-- D a² + (a + c b)² = E (a² + ab + t b²) when 2c = E, c² = E t, D + 1 = E. -/
theorem sqgen (a b c D E t : Int) (h1 : 2 * c = E) (h2 : c * c = E * t) (h3 : D + 1 = E) :
    D * (a * a) + (a + c * b) * (a + c * b) = E * (a * a + a * b + t * (b * b)) := by
  calc D * (a * a) + (a + c * b) * (a + c * b) = (D + 1) * (a * a) + (2 * c) * (a * b) + (c * c) * (b * b) := by lib_int
    _ = E * (a * a) + E * (a * b) + (E * t) * (b * b) := by rw [h3, h1, h2]
    _ = _ := by lib_int

/-- N(z) = n ⇒ |z.1|, |z.2| ≤ 164n  (163a² + (a + 82b)² = 164N, (2a + b)² + 163b² = 4N). -/
theorem abs_le163 (z : Int × Int) (n : Nat) (h : en z = Int.ofNat n) : Int.natAbs z.1 ≤ 164 * n ∧ Int.natAbs z.2 ≤ 164 * n := by
  have hn : nrm z = n := Int.ofNat.inj (by rw [nrm_cast]; exact h)
  have h4 := four_nrm z
  rw [hn] at h4
  have h8 : 163 * (Int.natAbs z.1 * Int.natAbs z.1) + Int.natAbs (z.1 + 82 * z.2) * Int.natAbs (z.1 + 82 * z.2) = 164 * n := Int.ofNat.inj (by
    show 163 * Int.ofNat (Int.natAbs z.1 * Int.natAbs z.1) + Int.ofNat (Int.natAbs (z.1 + 82 * z.2) * Int.natAbs (z.1 + 82 * z.2)) = 164 * Int.ofNat n
    rw [GaussEuclid.nas, GaussEuclid.nas, ← h]; unfold en; exact sqgen _ _ 82 163 164 41 rfl rfl rfl)
  have seven : ∀ X : Nat, X ≤ 163 * (X * X) := fun X => Nat.le_trans (HeckeMult.le_sq X) (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ (Nat.le_add_left 1 162)))
  constructor
  · exact Nat.le_trans (seven _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq h8))
  · exact Nat.le_trans (seven _) (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_of_eq h4.symm) (Nat.mul_le_mul_right n (Nat.le_add_right 4 160))))

def PD163 (n : Nat) (z : Int × Int) : Prop := en z = Int.ofNat n ∧ Prim163 z

instance (n : Nat) (z : Int × Int) : Decidable (PD163 n z) := inferInstanceAs (Decidable (_ ∧ _))

theorem zsum163 {A : Type} : ∀ l : List A, sumK (Ring163.ring163 LibInt.intR) (fun _ => (Ring163.ring163 LibInt.intR).zero) l = (Ring163.ring163 LibInt.intR).zero
  | [] => rfl
  | _ :: l => by show (Ring163.ring163 LibInt.intR).add (Ring163.ring163 LibInt.intR).zero (sumK (Ring163.ring163 LibInt.intR) (fun _ => (Ring163.ring163 LibInt.intR).zero) l) = _; rw [zsum163 l]; exact (Ring163.ring163 LibInt.intR).zero_add _

def I163 (n : Nat) (z : Int × Int) : Int × Int := if PD163 n z then (Ring163.ring163 LibInt.intR).one else (Ring163.ring163 LibInt.intR).zero

theorem I163_pos (n : Nat) (z : Int × Int) (h : PD163 n z) : I163 n z = (Ring163.ring163 LibInt.intR).one := ite_pos' _ _ h
theorem I163_neg (n : Nat) (z : Int × Int) (h : ¬ PD163 n z) : I163 n z = (Ring163.ring163 LibInt.intR).zero := ite_neg' _ _ h

/-- c_w(n) = Σ_{α ≡ 1 (3), N(α) = n} w(α). -/
def cw163 (w : Int × Int → Int × Int) (n : Nat) : Int × Int := sumK (Ring163.ring163 LibInt.intR) (fun z => (Ring163.ring163 LibInt.intR).mul (I163 n z) (w z)) (box163 n)

/-- **c_w(mn) = c_w(m) c_w(n)** for coprime m, n prime to 3 and multiplicative w on ℤ[ω]. -/
theorem hecke_mult163 (w : Int × Int → Int × Int) (hw : ∀ α β, w ((Ring163.ring163 LibInt.intR).mul α β) = (Ring163.ring163 LibInt.intR).mul (w α) (w β)) (m n : Nat) (s t : Int) (hst : s * Int.ofNat (m + 1) + t * Int.ofNat (n + 1) = 1)
    (hm : ∀ k, Int.ofNat (m + 1) ≠ 163 * k) (hn : ∀ k, Int.ofNat (n + 1) ≠ 163 * k) :
    cw163 w ((m + 1) * (n + 1)) = (Ring163.ring163 LibInt.intR).mul (cw163 w (m + 1)) (cw163 w (n + 1)) := by
  have hM0 : Int.ofNat (m + 1) ≠ 0 := fun e => Nat.noConfusion (Int.ofNat.inj e)
  -- product of primaries of norms m, n is primary of norm mn
  have hprod : ∀ α β, PD163 (m + 1) α → PD163 (n + 1) β → PD163 ((m + 1) * (n + 1)) ((Ring163.ring163 LibInt.intR).mul α β) := fun α β ⟨h1, p1⟩ ⟨h2, p2⟩ =>
    ⟨by rw [en_mul, h1, h2]; rfl, prim_mul _ _ p1 p2⟩
  -- Step A: expand c_m c_n with a δ over γ
  have stepA : (Ring163.ring163 LibInt.intR).mul (cw163 w (m + 1)) (cw163 w (n + 1))
      = sumK (Ring163.ring163 LibInt.intR) (fun α => sumK (Ring163.ring163 LibInt.intR) (fun β => sumK (Ring163.ring163 LibInt.intR) (fun γ => (Ring163.ring163 LibInt.intR).mul ((Ring163.ring163 LibInt.intR).mul ((Ring163.ring163 LibInt.intR).mul (I163 (m + 1) α) (I163 (n + 1) β)) (delta (Ring163.ring163 LibInt.intR) γ ((Ring163.ring163 LibInt.intR).mul α β))) (w γ)) (box163 ((m + 1) * (n + 1)))) (box163 (n + 1))) (box163 (m + 1)) := by
    unfold cw163; rw [sumK_mul]
    refine sumK_ext (Ring163.ring163 LibInt.intR) _ _ (fun α => ?_) _
    rw [mul_sumK]
    refine sumK_ext (Ring163.ring163 LibInt.intR) _ _ (fun β => ?_) _
    by_cases hα : PD163 (m + 1) α
    · by_cases hβ : PD163 (n + 1) β
      · rw [I163_pos _ _ hα, I163_pos _ _ hβ]
        have hb := abs_le163 _ _ (hprod α β hα hβ).1
        have e := HeckeMult.pick_box (Ring163.ring163 LibInt.intR) (fun γ => w γ) ((Ring163.ring163 LibInt.intR).mul α β) _ hb.1 hb.2
        rw [show sumK (Ring163.ring163 LibInt.intR) (fun γ => (Ring163.ring163 LibInt.intR).mul ((Ring163.ring163 LibInt.intR).mul ((Ring163.ring163 LibInt.intR).mul (Ring163.ring163 LibInt.intR).one (Ring163.ring163 LibInt.intR).one) (delta (Ring163.ring163 LibInt.intR) γ ((Ring163.ring163 LibInt.intR).mul α β))) (w γ)) (box163 ((m + 1) * (n + 1)))
            = sumK (Ring163.ring163 LibInt.intR) (fun γ => (Ring163.ring163 LibInt.intR).mul (delta (Ring163.ring163 LibInt.intR) γ ((Ring163.ring163 LibInt.intR).mul α β)) (w γ)) (box163 ((m + 1) * (n + 1))) from sumK_ext (Ring163.ring163 LibInt.intR) _ _ (fun γ => by lib_ring) _, e, hw]
        lib_ring
      · rw [I163_neg _ _ hβ]
        rw [sumK_ext (Ring163.ring163 LibInt.intR) _ _ (fun γ => show (Ring163.ring163 LibInt.intR).mul ((Ring163.ring163 LibInt.intR).mul ((Ring163.ring163 LibInt.intR).mul (I163 (m + 1) α) (Ring163.ring163 LibInt.intR).zero) (delta (Ring163.ring163 LibInt.intR) γ ((Ring163.ring163 LibInt.intR).mul α β))) (w γ) = (Ring163.ring163 LibInt.intR).zero by lib_ring)]
        rw [zsum163]; lib_ring
    · rw [I163_neg _ _ hα]
      rw [sumK_ext (Ring163.ring163 LibInt.intR) _ _ (fun γ => show (Ring163.ring163 LibInt.intR).mul ((Ring163.ring163 LibInt.intR).mul ((Ring163.ring163 LibInt.intR).mul (Ring163.ring163 LibInt.intR).zero (I163 (n + 1) β)) (delta (Ring163.ring163 LibInt.intR) γ ((Ring163.ring163 LibInt.intR).mul α β))) (w γ) = (Ring163.ring163 LibInt.intR).zero by lib_ring)]
      rw [zsum163]; lib_ring

  rw [stepA]
  -- swap to Σ_γ Σ_α Σ_β
  rw [sumK_ext (Ring163.ring163 LibInt.intR) _ _ (fun α => sumK_swap (Ring163.ring163 LibInt.intR) _ _ _)]
  rw [sumK_swap (Ring163.ring163 LibInt.intR)]
  unfold cw163
  refine sumK_ext (Ring163.ring163 LibInt.intR) _ _ (fun γ => ?_) _
  have e1 : sumK (Ring163.ring163 LibInt.intR) (fun α => sumK (Ring163.ring163 LibInt.intR) (fun β => (Ring163.ring163 LibInt.intR).mul ((Ring163.ring163 LibInt.intR).mul ((Ring163.ring163 LibInt.intR).mul (I163 (m + 1) α) (I163 (n + 1) β)) (delta (Ring163.ring163 LibInt.intR) γ ((Ring163.ring163 LibInt.intR).mul α β))) (w γ)) (box163 (n + 1))) (box163 (m + 1))
      = (Ring163.ring163 LibInt.intR).mul (sumK (Ring163.ring163 LibInt.intR) (fun α => sumK (Ring163.ring163 LibInt.intR) (fun β => (Ring163.ring163 LibInt.intR).mul ((Ring163.ring163 LibInt.intR).mul (I163 (m + 1) α) (I163 (n + 1) β)) (delta (Ring163.ring163 LibInt.intR) γ ((Ring163.ring163 LibInt.intR).mul α β))) (box163 (n + 1))) (box163 (m + 1))) (w γ) := by
    rw [sumK_mul]; exact sumK_ext (Ring163.ring163 LibInt.intR) _ _ (fun α => by rw [sumK_mul]) _
  rw [e1]
  by_cases hγ : PD163 ((m + 1) * (n + 1)) γ
  · rw [I163_pos _ _ hγ]
    match prim163_split γ m n s t hγ.1 hst hm hn hγ.2 with
    | ⟨α0, β0, h0, pα0, pβ0, nα0, nβ0⟩ =>
      have pt : ∀ α β, (Ring163.ring163 LibInt.intR).mul ((Ring163.ring163 LibInt.intR).mul (I163 (m + 1) α) (I163 (n + 1) β)) (delta (Ring163.ring163 LibInt.intR) γ ((Ring163.ring163 LibInt.intR).mul α β)) = (Ring163.ring163 LibInt.intR).mul (delta (Ring163.ring163 LibInt.intR) α α0) (delta (Ring163.ring163 LibInt.intR) β β0) := by
        intro α β
        by_cases hαβ : PD163 (m + 1) α ∧ PD163 (n + 1) β ∧ γ = (Ring163.ring163 LibInt.intR).mul α β
        · match hαβ with
          | ⟨hα, hβ, hg⟩ =>
            have u := uniq_split163 α β α0 β0 _ _ s t hα.1 nα0 nβ0 hst hM0 hα.2 pα0 (hg.symm.trans h0)
            rw [I163_pos _ _ hα, I163_pos _ _ hβ, ← u.1, ← u.2]
            unfold delta; rw [ite_pos' _ _ hg, ite_pos' _ _ rfl, ite_pos' _ _ rfl]; lib_ring
        · by_cases he : α = α0 ∧ β = β0
          · exfalso; apply hαβ
            rw [he.1, he.2]; exact ⟨⟨nα0, pα0⟩, ⟨nβ0, pβ0⟩, h0⟩
          · have rhs : (Ring163.ring163 LibInt.intR).mul (delta (Ring163.ring163 LibInt.intR) α α0) (delta (Ring163.ring163 LibInt.intR) β β0) = (Ring163.ring163 LibInt.intR).zero := by
              unfold delta
              by_cases h1 : α = α0
              · rw [ite_neg' _ _ (fun h2 => he ⟨h1, h2⟩), ite_pos' _ _ h1]; lib_ring
              · rw [ite_neg' _ _ h1]; lib_ring
            rw [rhs]
            by_cases hα : PD163 (m + 1) α
            · by_cases hβ : PD163 (n + 1) β
              · have hg : ¬ γ = (Ring163.ring163 LibInt.intR).mul α β := fun hg => hαβ ⟨hα, hβ, hg⟩
                unfold delta; rw [ite_neg' _ _ hg]; lib_ring
              · rw [I163_neg _ _ hβ]; lib_ring
            · rw [I163_neg _ _ hα]; lib_ring
      rw [sumK_ext (Ring163.ring163 LibInt.intR) _ _ (fun α => sumK_ext (Ring163.ring163 LibInt.intR) _ _ (fun β => pt α β) _)]
      have ba := abs_le163 α0 _ nα0
      have bb := abs_le163 β0 _ nβ0
      rw [sumK_ext (Ring163.ring163 LibInt.intR) _ _ (fun α => by rw [← mul_sumK, HeckeMult.count_box (Ring163.ring163 LibInt.intR) β0 _ bb.1 bb.2])]
      rw [sumK_ext (Ring163.ring163 LibInt.intR) _ _ (fun α => show (Ring163.ring163 LibInt.intR).mul (delta (Ring163.ring163 LibInt.intR) α α0) (Ring163.ring163 LibInt.intR).one = (Ring163.ring163 LibInt.intR).mul (delta (Ring163.ring163 LibInt.intR) α α0) (Ring163.ring163 LibInt.intR).one from rfl), ← sumK_mul,
        HeckeMult.count_box (Ring163.ring163 LibInt.intR) α0 _ ba.1 ba.2]
      lib_ring
  · rw [I163_neg _ _ hγ]
    have pt : ∀ α β, (Ring163.ring163 LibInt.intR).mul ((Ring163.ring163 LibInt.intR).mul (I163 (m + 1) α) (I163 (n + 1) β)) (delta (Ring163.ring163 LibInt.intR) γ ((Ring163.ring163 LibInt.intR).mul α β)) = (Ring163.ring163 LibInt.intR).zero := by
      intro α β
      by_cases hα : PD163 (m + 1) α
      · by_cases hβ : PD163 (n + 1) β
        · have hg : ¬ γ = (Ring163.ring163 LibInt.intR).mul α β := fun hg => hγ (by rw [hg]; exact hprod α β hα hβ)
          unfold delta; rw [ite_neg' _ _ hg]; lib_ring
        · rw [I163_neg _ _ hβ]; lib_ring
      · rw [I163_neg _ _ hα]; lib_ring
    rw [sumK_ext (Ring163.ring163 LibInt.intR) _ _ (fun α => sumK_ext (Ring163.ring163 LibInt.intR) _ _ (fun β => pt α β) _)]
    rw [sumK_ext (Ring163.ring163 LibInt.intR) _ _ (fun α => zsum163 _), zsum163]

/-- **The Hecke characters α ↦ α^k of ℚ(√−3)**: c_k(mn) = c_k(m) c_k(n). -/
theorem hecke_mult163_pow (k : Nat) (m n : Nat) (s t : Int) (hst : s * Int.ofNat (m + 1) + t * Int.ofNat (n + 1) = 1)
    (hm : ∀ k, Int.ofNat (m + 1) ≠ 163 * k) (hn : ∀ k, Int.ofNat (n + 1) ≠ 163 * k) :
    cw163 (fun z => Frobenius.pw (Ring163.ring163 LibInt.intR) z k) ((m + 1) * (n + 1)) =
      (Ring163.ring163 LibInt.intR).mul (cw163 (fun z => Frobenius.pw (Ring163.ring163 LibInt.intR) z k) (m + 1)) (cw163 (fun z => Frobenius.pw (Ring163.ring163 LibInt.intR) z k) (n + 1)) :=
  hecke_mult163 _ (fun α β => Frobenius.pw_mul _ α β k) m n s t hst hm hn

end HeckeMult163

#print axioms HeckeMult163.sqgen
#print axioms HeckeMult163.abs_le163
#print axioms HeckeMult163.zsum163
#print axioms HeckeMult163.I163_pos
#print axioms HeckeMult163.I163_neg
#print axioms HeckeMult163.hecke_mult163
#print axioms HeckeMult163.hecke_mult163_pow
#print axioms HeckeMult163.cw163
