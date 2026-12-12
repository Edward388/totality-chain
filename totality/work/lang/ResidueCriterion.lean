/-
  lang/ResidueCriterion — T43, cycle 228: the cubic and quartic residue criteria for every prime q, in both directions.

  CubicRecip, CubicRecipSplit and QuartRecip compute the image of χ(q) (or χ̄(q), χ(q)χ̄(−1)) in 𝔽_q[ω], 𝔽_q[i]. Since the reduction
  map is injective on the values {0, 1, ω, ω²} resp. {0, ±1, ±i} (1 ≠ 0 in 𝔽_q, and −1 ≠ 1 for q odd), these become criteria:
    cubic_inert_iff    q = 3k + 2:  q is a cube mod p        ⇔  J^{k+1} p^k = 1           in 𝔽_q[ω]
    cubic_split_iff    q = 3m + 4:  q is a cube mod p        ⇔  (J p)^{m+1} = 1           in 𝔽_q[ω]
    quart_split_iff    q = 4k + 5:  q is a quartic residue   ⇔  J^{2k+2} p^{k+1} = 1      in 𝔽_q[i]
    quart_inert_iff    q = 4k + 3:  q is a quartic residue   ⇔  J^{2k+2} p^k = χ(−1)      in 𝔽_q[i]
  (p = 6n + 7 resp. 4n + 5, q ≠ p.) The tables of CubicFive … QuartSeven5 are these criteria evaluated over 𝔽_q.
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.QuartFive

namespace ResidueCriterion

open FTAChain ZMod DetChain Frobenius CubicChar JacobiSum JacobiNorm CubicRecip CubicRecipSplit QuartChar QuartJacobi QuartRecip
open LibRing (castZ castN)

section Gen
variable {R : Type} (T : CRing R)

theorem castZ_zero : castZ T 0 = T.zero := rfl

theorem castZ_one : castZ T 1 = T.one := add_zero' T T.one

theorem castZ_m1 : castZ T (-1) = T.neg T.one := by
  rw [HasseDavenport.castZ_neg, castZ_one]

theorem neg_one_ne (hT : T.one ≠ T.zero) : T.neg T.one ≠ T.zero := fun e => hT (by
  calc T.one = T.neg (T.neg T.one) := by lib_ring
    _ = T.zero := by rw [e]; lib_ring)

/-- the three non-trivial values of a cubic character reduce to elements ≠ 1. -/
theorem ph_00 (hT : T.one ≠ T.zero) : ph T (0, 0) ≠ (Cyclo3.cyc3 T).one := fun e => hT (congrArg Prod.fst e).symm
theorem ph_01 (hT : T.one ≠ T.zero) : ph T (0, 1) ≠ (Cyclo3.cyc3 T).one := fun e => hT ((castZ_one T).symm.trans (congrArg Prod.snd e))
theorem ph_mm (hT : T.one ≠ T.zero) : ph T (-1, -1) ≠ (Cyclo3.cyc3 T).one := fun e => neg_one_ne T hT ((castZ_m1 T).symm.trans (congrArg Prod.snd e))

theorem ph4_00 (hT : T.one ≠ T.zero) : ph4 T (0, 0) ≠ (Cyclo4.cyc4 T).one := fun e => hT (congrArg Prod.fst e).symm
theorem ph4_0m (hT : T.one ≠ T.zero) : ph4 T (0, -1) ≠ (Cyclo4.cyc4 T).one := fun e => neg_one_ne T hT ((castZ_m1 T).symm.trans (congrArg Prod.snd e))
theorem ph4_0p (hT : T.one ≠ T.zero) : ph4 T (0, 1) ≠ (Cyclo4.cyc4 T).one := fun e => hT ((castZ_one T).symm.trans (congrArg Prod.snd e))
theorem ph4_m0 (h2 : T.add T.one T.one ≠ T.zero) : ph4 T (-1, 0) ≠ (Cyclo4.cyc4 T).one := fun e => h2 (by
  have e1 : T.neg T.one = T.one := (castZ_m1 T).symm.trans (congrArg Prod.fst e)
  calc T.add T.one T.one = T.add T.one (T.neg T.one) := by rw [e1]
    _ = T.zero := T.add_neg _)

end Gen

theorem two_ne (J : Nat) (h : 1 ≤ J) : (ring (J + 1)).add (ring (J + 1)).one (ring (J + 1)).one ≠ (ring (J + 1)).zero := fun e => by
  have hv := congrArg Subtype.val e
  have h1 : md (J + 1) 1 = 1 := md_small _ 1 (Nat.lt_succ_of_le (Nat.le_succ_of_le h))
  have v : ((ring (J + 1)).add (ring (J + 1)).one (ring (J + 1)).one).val = 2 := by
    show md (J + 1) (md (J + 1) 1 + md (J + 1) 1) = 2
    rw [h1]; exact md_small _ 2 (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 0) h)))
  rw [v] at hv
  exact Nat.noConfusion hv

variable (n k : Nat)

/-- **Cubic residue criterion at an inert prime q = 3k + 2**: q is a cube mod p ⇔ J^{k+1} p^k = 1 in 𝔽_q[ω]. -/
theorem cubic_inert_iff (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (hq : ∀ d, Dv d (3 * k + 1 + 1) → d = 1 ∨ d = 3 * k + 1 + 1)
    (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one)
    (hQ : nsm (ring (6 * n + 5 + 1)) (3 * k + 1 + 1) (ring (6 * n + 5 + 1)).one ≠ (ring (6 * n + 5 + 1)).zero) :
    chi3 n w (nsm (ring (6 * n + 5 + 1)) (3 * k + 1 + 1) (ring (6 * n + 5 + 1)).one) = (1, 0) ↔
    (Cyclo3.cyc3 (ring (3 * k + 1))).mul (pw (Cyclo3.cyc3 (ring (3 * k + 1))) (ph (ring (3 * k + 1)) (J n w)) (k + 1)) (pw (Cyclo3.cyc3 (ring (3 * k + 1))) (ph (ring (3 * k + 1)) (Pe n)) k) = (Cyclo3.cyc3 (ring (3 * k + 1))).one := by
  have hc := cubic_recip_inert n k hpr hq w hw1 hw3 hQ
  have hT := PowerSum.one_ne_zero' (3 * k)
  constructor
  · intro h; rw [h] at hc; exact hc.symm.trans (ph_one _)
  · intro h
    have h1 := hc.trans h
    rcases CubicFive.chi_cases n w (nsm (ring (6 * n + 5 + 1)) (3 * k + 1 + 1) (ring (6 * n + 5 + 1)).one) with e | e | e | e
    · rw [e] at h1; exact absurd h1 (ph_00 _ hT)
    · exact e
    · rw [e] at h1; exact absurd h1 (ph_01 _ hT)
    · rw [e] at h1; exact absurd h1 (ph_mm _ hT)

/-- **Cubic residue criterion at a split prime q = 3k + 4**: q is a cube mod p ⇔ (J p)^{k+1} = 1 in 𝔽_q[ω]. -/
theorem cubic_split_iff (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (hq : ∀ d, Dv d (3 * k + 2 + 1 + 1) → d = 1 ∨ d = 3 * k + 2 + 1 + 1)
    (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one)
    (hQ : nsm (ring (6 * n + 5 + 1)) (3 * k + 2 + 1 + 1) (ring (6 * n + 5 + 1)).one ≠ (ring (6 * n + 5 + 1)).zero) :
    chi3 n w (nsm (ring (6 * n + 5 + 1)) (3 * k + 2 + 1 + 1) (ring (6 * n + 5 + 1)).one) = (1, 0) ↔
    (Cyclo3.cyc3 (ring (3 * k + 2 + 1))).mul (pw (Cyclo3.cyc3 (ring (3 * k + 2 + 1))) (ph (ring (3 * k + 2 + 1)) (J n w)) (k + 1)) (pw (Cyclo3.cyc3 (ring (3 * k + 2 + 1))) (ph (ring (3 * k + 2 + 1)) (Pe n)) (k + 1)) = (Cyclo3.cyc3 (ring (3 * k + 2 + 1))).one := by
  have hc := cubic_recip_split n k hpr hq w hw1 hw3 hQ
  have hT := PowerSum.one_ne_zero' (3 * k + 2)
  unfold cb at hc
  constructor
  · intro h; rw [h] at hc; exact hc.symm.trans (ph_one _)
  · intro h
    have h1 := hc.trans h
    rcases CubicFive.chi_cases n w (nsm (ring (6 * n + 5 + 1)) (3 * k + 2 + 1 + 1) (ring (6 * n + 5 + 1)).one) with e | e | e | e
    · rw [e] at h1; exact absurd h1 (ph_00 _ hT)
    · exact e
    · rw [e] at h1; exact absurd h1 (ph_mm _ hT)
    · rw [e] at h1; exact absurd h1 (ph_01 _ hT)

theorem chi4_cases (ι x : Zp (4 * n + 3 + 1)) : chi4 n ι x = (0, 0) ∨ chi4 n ι x = (1, 0) ∨ chi4 n ι x = (0, 1) ∨ chi4 n ι x = (-1, 0) ∨ chi4 n ι x = (0, -1) := by
  unfold chi4
  by_cases h1 : x = (ring (4 * n + 3 + 1)).zero
  · exact Or.inl (ite_t _ _ h1)
  · rw [ite_f _ _ h1]
    by_cases h2 : pw (ring (4 * n + 3 + 1)) x (n + 1) = (ring (4 * n + 3 + 1)).one
    · exact Or.inr (Or.inl (ite_t _ _ h2))
    · rw [ite_f _ _ h2]
      by_cases h3 : pw (ring (4 * n + 3 + 1)) x (n + 1) = ι
      · exact Or.inr (Or.inr (Or.inl (ite_t _ _ h3)))
      · rw [ite_f _ _ h3]
        by_cases h4 : pw (ring (4 * n + 3 + 1)) x (n + 1) = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one
        · exact Or.inr (Or.inr (Or.inr (Or.inl (ite_t _ _ h4))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (ite_f _ _ h4))))

/-- the reduction of χ(x) is 1 only if χ(x) = 1 (q odd). -/
theorem ph4_eq_one (J' : Nat) (hJ : 1 ≤ J') (ι x : Zp (4 * n + 3 + 1)) (h : ph4 (ring (J' + 1)) (chi4 n ι x) = (Cyclo4.cyc4 (ring (J' + 1))).one) : chi4 n ι x = (1, 0) := by
  have hT := PowerSum.one_ne_zero' J'
  rcases chi4_cases n ι x with e | e | e | e | e
  · rw [e] at h; exact absurd h (ph4_00 _ hT)
  · exact e
  · rw [e] at h; exact absurd h (ph4_0p _ hT)
  · rw [e] at h; exact absurd h (ph4_m0 _ (two_ne J' hJ))
  · rw [e] at h; exact absurd h (ph4_0m _ hT)

/-- the same for the conjugate χ̄(x). -/
theorem ph4c_eq_one (J' : Nat) (hJ : 1 ≤ J') (ι x : Zp (4 * n + 3 + 1)) (h : ph4 (ring (J' + 1)) (gconj (chi4 n ι x)) = (Cyclo4.cyc4 (ring (J' + 1))).one) : chi4 n ι x = (1, 0) := by
  have hT := PowerSum.one_ne_zero' J'
  rcases chi4_cases n ι x with e | e | e | e | e
  · rw [e] at h; exact absurd h (ph4_00 _ hT)
  · exact e
  · rw [e] at h; exact absurd h (ph4_0m _ hT)
  · rw [e] at h; exact absurd h (ph4_m0 _ (two_ne J' hJ))
  · rw [e] at h; exact absurd h (ph4_0p _ hT)

/-- **Quartic residue criterion at a split prime q = 4k + 5**: q is a quartic residue mod p ⇔ J^{2k+2} p^{k+1} = 1 in 𝔽_q[i]. -/
theorem quart_split_iff (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (hq : ∀ d, Dv d (4 * k + 3 + 1 + 1) → d = 1 ∨ d = 4 * k + 3 + 1 + 1)
    (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)
    (hQ : nsm (ring (4 * n + 3 + 1)) (4 * k + 3 + 1 + 1) (ring (4 * n + 3 + 1)).one ≠ (ring (4 * n + 3 + 1)).zero) :
    chi4 n ι (nsm (ring (4 * n + 3 + 1)) (4 * k + 3 + 1 + 1) (ring (4 * n + 3 + 1)).one) = (1, 0) ↔
    (Cyclo4.cyc4 (ring (4 * k + 3 + 1))).mul (pw (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) ((Cyclo4.cyc4 (ring (4 * k + 3 + 1))).mul ((Cyclo4.cyc4 (ring (4 * k + 3 + 1))).mul (ph4 (ring (4 * k + 3 + 1)) (Jq n (chi4 n ι))) (ph4 (ring (4 * k + 3 + 1)) (Jq n (chi4 n ι)))) (ph4 (ring (4 * k + 3 + 1)) (Cyclo4.cyc4 LibInt.intR).one)) (k + 1)) (pw (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) (ph4 (ring (4 * k + 3 + 1)) (Ppq n)) (k + 1)) = (Cyclo4.cyc4 (ring (4 * k + 3 + 1))).one := by
  have hc := quart_recip_split n k hpr hq ι hi hQ
  rw [show chib n ι (nsm (ring (4 * n + 3 + 1)) (4 * k + 3 + 1 + 1) (ring (4 * n + 3 + 1)).one) = gconj (chi4 n ι (nsm (ring (4 * n + 3 + 1)) (4 * k + 3 + 1 + 1) (ring (4 * n + 3 + 1)).one)) from chi_ivq n hpr ι hi _] at hc
  constructor
  · intro h; rw [h] at hc; exact hc.symm.trans (ph4_one _)
  · intro h
    exact ph4c_eq_one n (4 * k + 3) (Nat.le_add_left 1 _) ι _ (hc.trans h)

/-- **Quartic residue criterion at an inert prime q = 4k + 3**: q is a quartic residue mod p ⇔ J^{2k+2} p^k = χ(−1) in 𝔽_q[i]. -/
theorem quart_inert_iff (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (hq : ∀ d, Dv d (4 * k + 1 + 1 + 1) → d = 1 ∨ d = 4 * k + 1 + 1 + 1)
    (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)
    (hQ : nsm (ring (4 * n + 3 + 1)) (4 * k + 1 + 1 + 1) (ring (4 * n + 3 + 1)).one ≠ (ring (4 * n + 3 + 1)).zero) :
    chi4 n ι (nsm (ring (4 * n + 3 + 1)) (4 * k + 1 + 1 + 1) (ring (4 * n + 3 + 1)).one) = (1, 0) ↔
    (Cyclo4.cyc4 (ring (4 * k + 1 + 1))).mul (pw (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) ((Cyclo4.cyc4 (ring (4 * k + 1 + 1))).mul ((Cyclo4.cyc4 (ring (4 * k + 1 + 1))).mul (ph4 (ring (4 * k + 1 + 1)) (Jq n (chi4 n ι))) (ph4 (ring (4 * k + 1 + 1)) (Jq n (chi4 n ι)))) (ph4 (ring (4 * k + 1 + 1)) (Cyclo4.cyc4 LibInt.intR).one)) (k + 1)) (pw (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (ph4 (ring (4 * k + 1 + 1)) (Ppq n)) k)
      = ph4 (ring (4 * k + 1 + 1)) (chib n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) := by
  have hc := quart_recip_inert n k hpr hq ι hi hQ
  -- s = χ̄(−1) is a unit: s² = 1
  have hs : (Cyclo4.cyc4 (ring (4 * k + 1 + 1))).mul (ph4 (ring (4 * k + 1 + 1)) (chib n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one))) (ph4 (ring (4 * k + 1 + 1)) (chib n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one))) = (Cyclo4.cyc4 (ring (4 * k + 1 + 1))).one := by
    rw [← ph4_mul, ← chib_mul n hpr ι hi, show (ring (4 * n + 3 + 1)).mul ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) = (ring (4 * n + 3 + 1)).one by lib_ring,
      chib_one n hpr ι hi, ph4_one]
  generalize ph4 (ring (4 * k + 1 + 1)) (chib n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)) = s at hc hs ⊢
  constructor
  · intro h
    rw [h, show ph4 (ring (4 * k + 1 + 1)) ((1 : Int), (0 : Int)) = (Cyclo4.cyc4 (ring (4 * k + 1 + 1))).one from ph4_one _] at hc
    rw [← hc]; exact (Cyclo4.cyc4 (ring (4 * k + 1 + 1))).one_mul s
  · intro h
    have h1 := hc.trans h
    apply ph4_eq_one n (4 * k + 1) (Nat.le_add_left 1 _) ι
    calc _ = (Cyclo4.cyc4 (ring (4 * k + 1 + 1))).mul ((Cyclo4.cyc4 (ring (4 * k + 1 + 1))).mul (ph4 (ring (4 * k + 1 + 1)) (chi4 n ι (nsm (ring (4 * n + 3 + 1)) (4 * k + 1 + 1 + 1) (ring (4 * n + 3 + 1)).one))) s) s := by
            rw [(Cyclo4.cyc4 (ring (4 * k + 1 + 1))).mul_assoc, hs]; lib_ring
      _ = (Cyclo4.cyc4 (ring (4 * k + 1 + 1))).one := by rw [h1, hs]

end ResidueCriterion

#print axioms ResidueCriterion.castZ_zero
#print axioms ResidueCriterion.castZ_one
#print axioms ResidueCriterion.castZ_m1
#print axioms ResidueCriterion.neg_one_ne
#print axioms ResidueCriterion.ph_00
#print axioms ResidueCriterion.ph_01
#print axioms ResidueCriterion.ph_mm
#print axioms ResidueCriterion.ph4_00
#print axioms ResidueCriterion.ph4_0m
#print axioms ResidueCriterion.ph4_0p
#print axioms ResidueCriterion.ph4_m0
#print axioms ResidueCriterion.two_ne
#print axioms ResidueCriterion.cubic_inert_iff
#print axioms ResidueCriterion.cubic_split_iff
#print axioms ResidueCriterion.chi4_cases
#print axioms ResidueCriterion.ph4_eq_one
#print axioms ResidueCriterion.ph4c_eq_one
#print axioms ResidueCriterion.quart_split_iff
#print axioms ResidueCriterion.quart_inert_iff
