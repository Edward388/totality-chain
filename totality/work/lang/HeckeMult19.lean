/-
  lang/HeckeMult19 — T48/T50, cycle 662: **the theta series of 361a's Hecke character class is multiplicative**: for every
  multiplicative w on ℤ[θ], θ = (1 + √−19)/2,  c_w(n) = Σ_{α ∈ H19, N(α) = n} w(α)  satisfies c_w(mn) = c_w(m)c_w(n) for coprime m, n
  prime to 19.  Enumeration box19 n = HeckeMult.box (20n).
  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import lang.Uniq19
import lang.HeckeMultW

namespace HeckeMult19

open FTAChain DetChain LibInt LibGcd YMChain FiniteRecChain Euc19 Prim19 Uniq19

abbrev box19 (n : Nat) : List (Int × Int) := HeckeMult.box (20 * n)

/-- N(z) = n ⇒ |z.1|, |z.2| ≤ 20n  (19a² + (a + 10b)² = 20N, (2a + b)² + 19b² = 4N). -/
theorem abs_le19 (z : Int × Int) (n : Nat) (h : en z = Int.ofNat n) : Int.natAbs z.1 ≤ 20 * n ∧ Int.natAbs z.2 ≤ 20 * n := by
  have hn : nrm z = n := Int.ofNat.inj (by rw [nrm_cast]; exact h)
  have h4 := four_nrm z
  rw [hn] at h4
  have h8 : 19 * (Int.natAbs z.1 * Int.natAbs z.1) + Int.natAbs (z.1 + 10 * z.2) * Int.natAbs (z.1 + 10 * z.2) = 20 * n := Int.ofNat.inj (by
    show 19 * Int.ofNat (Int.natAbs z.1 * Int.natAbs z.1) + Int.ofNat (Int.natAbs (z.1 + 10 * z.2) * Int.natAbs (z.1 + 10 * z.2)) = 20 * Int.ofNat n
    rw [GaussEuclid.nas, GaussEuclid.nas, ← h]; unfold en; lib_int)
  have seven : ∀ X : Nat, X ≤ 19 * (X * X) := fun X => Nat.le_trans (HeckeMult.le_sq X) (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ (Nat.le_add_left 1 18)))
  constructor
  · exact Nat.le_trans (seven _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq h8))
  · exact Nat.le_trans (seven _) (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_of_eq h4.symm) (Nat.mul_le_mul_right n (Nat.le_add_right 4 16))))

def PD19 (n : Nat) (z : Int × Int) : Prop := en z = Int.ofNat n ∧ Prim19 z

theorem prim19_iff (z : Int × Int) :
    (ZMod.md 18 (Int.natAbs (rho z - 1)) = 0 ∨ ZMod.md 18 (Int.natAbs (rho z - 4)) = 0 ∨ ZMod.md 18 (Int.natAbs (rho z - 5)) = 0 ∨ ZMod.md 18 (Int.natAbs (rho z - 6)) = 0 ∨ ZMod.md 18 (Int.natAbs (rho z - 7)) = 0 ∨ ZMod.md 18 (Int.natAbs (rho z - 9)) = 0 ∨ ZMod.md 18 (Int.natAbs (rho z - 11)) = 0 ∨ ZMod.md 18 (Int.natAbs (rho z - 16)) = 0 ∨ ZMod.md 18 (Int.natAbs (rho z - 17)) = 0) ↔ Prim19 z := by
  constructor
  · intro h
    rcases h with h | h | h | h | h | h | h | h | h
    · obtain ⟨e, he⟩ := (HeckeMult.idv_iff 18 _).mpr h
      exact ⟨e, (Or.inl (by calc rho z = (rho z - 1) + 1 := by lib_int
          _ = _ := by rw [he]; rfl))⟩
    · obtain ⟨e, he⟩ := (HeckeMult.idv_iff 18 _).mpr h
      exact ⟨e, (Or.inr (Or.inl (by calc rho z = (rho z - 4) + 4 := by lib_int
          _ = _ := by rw [he]; rfl)))⟩
    · obtain ⟨e, he⟩ := (HeckeMult.idv_iff 18 _).mpr h
      exact ⟨e, (Or.inr (Or.inr (Or.inl (by calc rho z = (rho z - 5) + 5 := by lib_int
          _ = _ := by rw [he]; rfl))))⟩
    · obtain ⟨e, he⟩ := (HeckeMult.idv_iff 18 _).mpr h
      exact ⟨e, (Or.inr (Or.inr (Or.inr (Or.inl (by calc rho z = (rho z - 6) + 6 := by lib_int
          _ = _ := by rw [he]; rfl)))))⟩
    · obtain ⟨e, he⟩ := (HeckeMult.idv_iff 18 _).mpr h
      exact ⟨e, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by calc rho z = (rho z - 7) + 7 := by lib_int
          _ = _ := by rw [he]; rfl))))))⟩
    · obtain ⟨e, he⟩ := (HeckeMult.idv_iff 18 _).mpr h
      exact ⟨e, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by calc rho z = (rho z - 9) + 9 := by lib_int
          _ = _ := by rw [he]; rfl)))))))⟩
    · obtain ⟨e, he⟩ := (HeckeMult.idv_iff 18 _).mpr h
      exact ⟨e, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by calc rho z = (rho z - 11) + 11 := by lib_int
          _ = _ := by rw [he]; rfl))))))))⟩
    · obtain ⟨e, he⟩ := (HeckeMult.idv_iff 18 _).mpr h
      exact ⟨e, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by calc rho z = (rho z - 16) + 16 := by lib_int
          _ = _ := by rw [he]; rfl)))))))))⟩
    · obtain ⟨e, he⟩ := (HeckeMult.idv_iff 18 _).mpr h
      exact ⟨e, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by calc rho z = (rho z - 17) + 17 := by lib_int
          _ = _ := by rw [he]; rfl)))))))))⟩
  · intro ⟨e, h⟩
    rcases h with h | h | h | h | h | h | h | h | h
    · exact (Or.inl ((HeckeMult.idv_iff 18 _).mp ⟨e, by rw [h]; show 19 * e + 1 - 1 = 19 * e; lib_int⟩))
    · exact (Or.inr (Or.inl ((HeckeMult.idv_iff 18 _).mp ⟨e, by rw [h]; show 19 * e + 4 - 4 = 19 * e; lib_int⟩)))
    · exact (Or.inr (Or.inr (Or.inl ((HeckeMult.idv_iff 18 _).mp ⟨e, by rw [h]; show 19 * e + 5 - 5 = 19 * e; lib_int⟩))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inl ((HeckeMult.idv_iff 18 _).mp ⟨e, by rw [h]; show 19 * e + 6 - 6 = 19 * e; lib_int⟩)))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((HeckeMult.idv_iff 18 _).mp ⟨e, by rw [h]; show 19 * e + 7 - 7 = 19 * e; lib_int⟩))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((HeckeMult.idv_iff 18 _).mp ⟨e, by rw [h]; show 19 * e + 9 - 9 = 19 * e; lib_int⟩)))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((HeckeMult.idv_iff 18 _).mp ⟨e, by rw [h]; show 19 * e + 11 - 11 = 19 * e; lib_int⟩))))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((HeckeMult.idv_iff 18 _).mp ⟨e, by rw [h]; show 19 * e + 16 - 16 = 19 * e; lib_int⟩)))))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((HeckeMult.idv_iff 18 _).mp ⟨e, by rw [h]; show 19 * e + 17 - 17 = 19 * e; lib_int⟩)))))))))

instance (z : Int × Int) : Decidable (Prim19 z) := decidable_of_iff _ (prim19_iff z)

instance (n : Nat) (z : Int × Int) : Decidable (PD19 n z) := inferInstanceAs (Decidable (_ ∧ _))

theorem zsum19 {A : Type} : ∀ l : List A, sumK (Ring19.ring19 LibInt.intR) (fun _ => (Ring19.ring19 LibInt.intR).zero) l = (Ring19.ring19 LibInt.intR).zero
  | [] => rfl
  | _ :: l => by show (Ring19.ring19 LibInt.intR).add (Ring19.ring19 LibInt.intR).zero (sumK (Ring19.ring19 LibInt.intR) (fun _ => (Ring19.ring19 LibInt.intR).zero) l) = _; rw [zsum19 l]; exact (Ring19.ring19 LibInt.intR).zero_add _

def I19 (n : Nat) (z : Int × Int) : Int × Int := if PD19 n z then (Ring19.ring19 LibInt.intR).one else (Ring19.ring19 LibInt.intR).zero

theorem I19_pos (n : Nat) (z : Int × Int) (h : PD19 n z) : I19 n z = (Ring19.ring19 LibInt.intR).one := ite_pos' _ _ h
theorem I19_neg (n : Nat) (z : Int × Int) (h : ¬ PD19 n z) : I19 n z = (Ring19.ring19 LibInt.intR).zero := ite_neg' _ _ h

/-- c_w(n) = Σ_{α ≡ 1 (3), N(α) = n} w(α). -/
def cw19 (w : Int × Int → Int × Int) (n : Nat) : Int × Int := sumK (Ring19.ring19 LibInt.intR) (fun z => (Ring19.ring19 LibInt.intR).mul (I19 n z) (w z)) (box19 n)

/-- **c_w(mn) = c_w(m) c_w(n)** for coprime m, n prime to 3 and multiplicative w on ℤ[ω]. -/
theorem hecke_mult19 (w : Int × Int → Int × Int) (hw : ∀ α β, w ((Ring19.ring19 LibInt.intR).mul α β) = (Ring19.ring19 LibInt.intR).mul (w α) (w β)) (m n : Nat) (s t : Int) (hst : s * Int.ofNat (m + 1) + t * Int.ofNat (n + 1) = 1)
    (hm : ∀ k, Int.ofNat (m + 1) ≠ 19 * k) (hn : ∀ k, Int.ofNat (n + 1) ≠ 19 * k) :
    cw19 w ((m + 1) * (n + 1)) = (Ring19.ring19 LibInt.intR).mul (cw19 w (m + 1)) (cw19 w (n + 1)) := by
  have hM0 : Int.ofNat (m + 1) ≠ 0 := fun e => Nat.noConfusion (Int.ofNat.inj e)
  -- product of primaries of norms m, n is primary of norm mn
  have hprod : ∀ α β, PD19 (m + 1) α → PD19 (n + 1) β → PD19 ((m + 1) * (n + 1)) ((Ring19.ring19 LibInt.intR).mul α β) := fun α β ⟨h1, p1⟩ ⟨h2, p2⟩ =>
    ⟨by rw [en_mul, h1, h2]; rfl, prim_mul _ _ p1 p2⟩
  -- Step A: expand c_m c_n with a δ over γ
  have stepA : (Ring19.ring19 LibInt.intR).mul (cw19 w (m + 1)) (cw19 w (n + 1))
      = sumK (Ring19.ring19 LibInt.intR) (fun α => sumK (Ring19.ring19 LibInt.intR) (fun β => sumK (Ring19.ring19 LibInt.intR) (fun γ => (Ring19.ring19 LibInt.intR).mul ((Ring19.ring19 LibInt.intR).mul ((Ring19.ring19 LibInt.intR).mul (I19 (m + 1) α) (I19 (n + 1) β)) (delta (Ring19.ring19 LibInt.intR) γ ((Ring19.ring19 LibInt.intR).mul α β))) (w γ)) (box19 ((m + 1) * (n + 1)))) (box19 (n + 1))) (box19 (m + 1)) := by
    unfold cw19; rw [sumK_mul]
    refine sumK_ext (Ring19.ring19 LibInt.intR) _ _ (fun α => ?_) _
    rw [mul_sumK]
    refine sumK_ext (Ring19.ring19 LibInt.intR) _ _ (fun β => ?_) _
    by_cases hα : PD19 (m + 1) α
    · by_cases hβ : PD19 (n + 1) β
      · rw [I19_pos _ _ hα, I19_pos _ _ hβ]
        have hb := abs_le19 _ _ (hprod α β hα hβ).1
        have e := HeckeMult.pick_box (Ring19.ring19 LibInt.intR) (fun γ => w γ) ((Ring19.ring19 LibInt.intR).mul α β) _ hb.1 hb.2
        rw [show sumK (Ring19.ring19 LibInt.intR) (fun γ => (Ring19.ring19 LibInt.intR).mul ((Ring19.ring19 LibInt.intR).mul ((Ring19.ring19 LibInt.intR).mul (Ring19.ring19 LibInt.intR).one (Ring19.ring19 LibInt.intR).one) (delta (Ring19.ring19 LibInt.intR) γ ((Ring19.ring19 LibInt.intR).mul α β))) (w γ)) (box19 ((m + 1) * (n + 1)))
            = sumK (Ring19.ring19 LibInt.intR) (fun γ => (Ring19.ring19 LibInt.intR).mul (delta (Ring19.ring19 LibInt.intR) γ ((Ring19.ring19 LibInt.intR).mul α β)) (w γ)) (box19 ((m + 1) * (n + 1))) from sumK_ext (Ring19.ring19 LibInt.intR) _ _ (fun γ => by lib_ring) _, e, hw]
        lib_ring
      · rw [I19_neg _ _ hβ]
        rw [sumK_ext (Ring19.ring19 LibInt.intR) _ _ (fun γ => show (Ring19.ring19 LibInt.intR).mul ((Ring19.ring19 LibInt.intR).mul ((Ring19.ring19 LibInt.intR).mul (I19 (m + 1) α) (Ring19.ring19 LibInt.intR).zero) (delta (Ring19.ring19 LibInt.intR) γ ((Ring19.ring19 LibInt.intR).mul α β))) (w γ) = (Ring19.ring19 LibInt.intR).zero by lib_ring)]
        rw [zsum19]; lib_ring
    · rw [I19_neg _ _ hα]
      rw [sumK_ext (Ring19.ring19 LibInt.intR) _ _ (fun γ => show (Ring19.ring19 LibInt.intR).mul ((Ring19.ring19 LibInt.intR).mul ((Ring19.ring19 LibInt.intR).mul (Ring19.ring19 LibInt.intR).zero (I19 (n + 1) β)) (delta (Ring19.ring19 LibInt.intR) γ ((Ring19.ring19 LibInt.intR).mul α β))) (w γ) = (Ring19.ring19 LibInt.intR).zero by lib_ring)]
      rw [zsum19]; lib_ring

  rw [stepA]
  -- swap to Σ_γ Σ_α Σ_β
  rw [sumK_ext (Ring19.ring19 LibInt.intR) _ _ (fun α => sumK_swap (Ring19.ring19 LibInt.intR) _ _ _)]
  rw [sumK_swap (Ring19.ring19 LibInt.intR)]
  unfold cw19
  refine sumK_ext (Ring19.ring19 LibInt.intR) _ _ (fun γ => ?_) _
  have e1 : sumK (Ring19.ring19 LibInt.intR) (fun α => sumK (Ring19.ring19 LibInt.intR) (fun β => (Ring19.ring19 LibInt.intR).mul ((Ring19.ring19 LibInt.intR).mul ((Ring19.ring19 LibInt.intR).mul (I19 (m + 1) α) (I19 (n + 1) β)) (delta (Ring19.ring19 LibInt.intR) γ ((Ring19.ring19 LibInt.intR).mul α β))) (w γ)) (box19 (n + 1))) (box19 (m + 1))
      = (Ring19.ring19 LibInt.intR).mul (sumK (Ring19.ring19 LibInt.intR) (fun α => sumK (Ring19.ring19 LibInt.intR) (fun β => (Ring19.ring19 LibInt.intR).mul ((Ring19.ring19 LibInt.intR).mul (I19 (m + 1) α) (I19 (n + 1) β)) (delta (Ring19.ring19 LibInt.intR) γ ((Ring19.ring19 LibInt.intR).mul α β))) (box19 (n + 1))) (box19 (m + 1))) (w γ) := by
    rw [sumK_mul]; exact sumK_ext (Ring19.ring19 LibInt.intR) _ _ (fun α => by rw [sumK_mul]) _
  rw [e1]
  by_cases hγ : PD19 ((m + 1) * (n + 1)) γ
  · rw [I19_pos _ _ hγ]
    match prim19_split γ m n s t hγ.1 hst hm hn hγ.2 with
    | ⟨α0, β0, h0, pα0, pβ0, nα0, nβ0⟩ =>
      have pt : ∀ α β, (Ring19.ring19 LibInt.intR).mul ((Ring19.ring19 LibInt.intR).mul (I19 (m + 1) α) (I19 (n + 1) β)) (delta (Ring19.ring19 LibInt.intR) γ ((Ring19.ring19 LibInt.intR).mul α β)) = (Ring19.ring19 LibInt.intR).mul (delta (Ring19.ring19 LibInt.intR) α α0) (delta (Ring19.ring19 LibInt.intR) β β0) := by
        intro α β
        by_cases hαβ : PD19 (m + 1) α ∧ PD19 (n + 1) β ∧ γ = (Ring19.ring19 LibInt.intR).mul α β
        · match hαβ with
          | ⟨hα, hβ, hg⟩ =>
            have u := uniq_split19 α β α0 β0 _ _ s t hα.1 nα0 nβ0 hst hM0 hα.2 pα0 (hg.symm.trans h0)
            rw [I19_pos _ _ hα, I19_pos _ _ hβ, ← u.1, ← u.2]
            unfold delta; rw [ite_pos' _ _ hg, ite_pos' _ _ rfl, ite_pos' _ _ rfl]; lib_ring
        · by_cases he : α = α0 ∧ β = β0
          · exfalso; apply hαβ
            rw [he.1, he.2]; exact ⟨⟨nα0, pα0⟩, ⟨nβ0, pβ0⟩, h0⟩
          · have rhs : (Ring19.ring19 LibInt.intR).mul (delta (Ring19.ring19 LibInt.intR) α α0) (delta (Ring19.ring19 LibInt.intR) β β0) = (Ring19.ring19 LibInt.intR).zero := by
              unfold delta
              by_cases h1 : α = α0
              · rw [ite_neg' _ _ (fun h2 => he ⟨h1, h2⟩), ite_pos' _ _ h1]; lib_ring
              · rw [ite_neg' _ _ h1]; lib_ring
            rw [rhs]
            by_cases hα : PD19 (m + 1) α
            · by_cases hβ : PD19 (n + 1) β
              · have hg : ¬ γ = (Ring19.ring19 LibInt.intR).mul α β := fun hg => hαβ ⟨hα, hβ, hg⟩
                unfold delta; rw [ite_neg' _ _ hg]; lib_ring
              · rw [I19_neg _ _ hβ]; lib_ring
            · rw [I19_neg _ _ hα]; lib_ring
      rw [sumK_ext (Ring19.ring19 LibInt.intR) _ _ (fun α => sumK_ext (Ring19.ring19 LibInt.intR) _ _ (fun β => pt α β) _)]
      have ba := abs_le19 α0 _ nα0
      have bb := abs_le19 β0 _ nβ0
      rw [sumK_ext (Ring19.ring19 LibInt.intR) _ _ (fun α => by rw [← mul_sumK, HeckeMult.count_box (Ring19.ring19 LibInt.intR) β0 _ bb.1 bb.2])]
      rw [sumK_ext (Ring19.ring19 LibInt.intR) _ _ (fun α => show (Ring19.ring19 LibInt.intR).mul (delta (Ring19.ring19 LibInt.intR) α α0) (Ring19.ring19 LibInt.intR).one = (Ring19.ring19 LibInt.intR).mul (delta (Ring19.ring19 LibInt.intR) α α0) (Ring19.ring19 LibInt.intR).one from rfl), ← sumK_mul,
        HeckeMult.count_box (Ring19.ring19 LibInt.intR) α0 _ ba.1 ba.2]
      lib_ring
  · rw [I19_neg _ _ hγ]
    have pt : ∀ α β, (Ring19.ring19 LibInt.intR).mul ((Ring19.ring19 LibInt.intR).mul (I19 (m + 1) α) (I19 (n + 1) β)) (delta (Ring19.ring19 LibInt.intR) γ ((Ring19.ring19 LibInt.intR).mul α β)) = (Ring19.ring19 LibInt.intR).zero := by
      intro α β
      by_cases hα : PD19 (m + 1) α
      · by_cases hβ : PD19 (n + 1) β
        · have hg : ¬ γ = (Ring19.ring19 LibInt.intR).mul α β := fun hg => hγ (by rw [hg]; exact hprod α β hα hβ)
          unfold delta; rw [ite_neg' _ _ hg]; lib_ring
        · rw [I19_neg _ _ hβ]; lib_ring
      · rw [I19_neg _ _ hα]; lib_ring
    rw [sumK_ext (Ring19.ring19 LibInt.intR) _ _ (fun α => sumK_ext (Ring19.ring19 LibInt.intR) _ _ (fun β => pt α β) _)]
    rw [sumK_ext (Ring19.ring19 LibInt.intR) _ _ (fun α => zsum19 _), zsum19]

/-- **The Hecke characters α ↦ α^k of ℚ(√−3)**: c_k(mn) = c_k(m) c_k(n). -/
theorem hecke_mult19_pow (k : Nat) (m n : Nat) (s t : Int) (hst : s * Int.ofNat (m + 1) + t * Int.ofNat (n + 1) = 1)
    (hm : ∀ k, Int.ofNat (m + 1) ≠ 19 * k) (hn : ∀ k, Int.ofNat (n + 1) ≠ 19 * k) :
    cw19 (fun z => Frobenius.pw (Ring19.ring19 LibInt.intR) z k) ((m + 1) * (n + 1)) =
      (Ring19.ring19 LibInt.intR).mul (cw19 (fun z => Frobenius.pw (Ring19.ring19 LibInt.intR) z k) (m + 1)) (cw19 (fun z => Frobenius.pw (Ring19.ring19 LibInt.intR) z k) (n + 1)) :=
  hecke_mult19 _ (fun α β => Frobenius.pw_mul _ α β k) m n s t hst hm hn

end HeckeMult19

#print axioms HeckeMult19.abs_le19
#print axioms HeckeMult19.prim19_iff
#print axioms HeckeMult19.zsum19
#print axioms HeckeMult19.I19_pos
#print axioms HeckeMult19.I19_neg
#print axioms HeckeMult19.hecke_mult19
#print axioms HeckeMult19.hecke_mult19_pow
#print axioms HeckeMult19.cw19
