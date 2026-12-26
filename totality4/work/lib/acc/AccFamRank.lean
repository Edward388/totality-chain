/-
  lib/acc/AccFamRank.lean — T46 shared library, P vs NP cell 5' (round 624). The bound of AccFamBig with 2^B replaced
  by 2^(rank): in an XOR of MOD_3 gates (0/1 weights) computing b2, let L mark gates below r whose input columns
  determine the columns of every large gate (more than s inputs): inputs b, c < n that lie in the same L-gates lie in
  the same large gates. Then n <= (M + 4) 2^|L| and M*M <= M + r*s*s for some M (fam_rank). This holds in particular
  when every large gate's indicator vector is, mod 3, a combination of the indicator vectors of the L-gates
  (lin_det); so a basis of the large gates' indicator space over F_3 can serve as L, and the number of large gates
  no longer enters, only their rank.
    blt_lt, lin_det, clsN, fam_rank
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFamBig
namespace LibAccFamRank
set_option autoImplicit false
open LibAccDelta3 (T3)
open LibAccSubXor (ev cntB)
open LibAccSubXorTop (xsF b2f)
open LibAccFacetCount (cntS)
open LibAccDep2Sep (gsum gsum_congr)
open LibAccHashCnt (ind gsum_const)
open LibAccHashAvg (gsum_le)
open LibAccMod3Gates (sz sz_gsum)
open LibAccLiveSum (kil)
open LibAccFamKill (ne_of_F)
open LibAccFamBig (cnt cnt_congr' cls pw cls_size cls_hom step rmv rmv_self rmv_sub rmv_keep Lg gsum_cnt' and_split)
open LibMod (md)

theorem blt_lt (a b : Nat) (h : Nat.blt a b = true) : a < b := Nat.le_of_ble_eq_true h

/-- Mod-3 combinations determine columns: if the indicator of gate g is, at every input below n, congruent mod 3
to a fixed combination of the indicators of the L-gates below r, then inputs with equal L-columns have equal
g-columns. -/
theorem lin_det (S : Nat → Nat → Bool) (L : Nat → Bool) (lam : Nat → Nat) (n r g : Nat)
    (hl : ∀ b, b < n → md 3 (ind (S g b)) = md 3 (gsum (fun u => cond (L u) (lam u * ind (S u b)) 0) r))
    (b c : Nat) (hb : b < n) (hc : c < n) (h : ∀ u, u < r → L u = true → S u b = S u c) : S g b = S g c := by
  have e : gsum (fun u => cond (L u) (lam u * ind (S u b)) 0) r = gsum (fun u => cond (L u) (lam u * ind (S u c)) 0) r :=
    gsum_congr _ _ r (fun u hu => by
      cases hL : L u
      · rfl
      · show lam u * ind (S u b) = lam u * ind (S u c)
        rw [h u hu hL])
  have e2 : md 3 (ind (S g b)) = md 3 (ind (S g c)) := by rw [hl b hb, hl c hc, e]
  revert e2
  cases S g b <;> cases S g c <;> intro e2 <;> first | rfl | exact Nat.noConfusion e2

/-- The class restricted to inputs below n. -/
def clsN (S : Nat → Nat → Bool) (L : Nat → Bool) (n r : Nat) (b : Nat) : Bool := cls S L n r b && Nat.blt b n

/-- **Only the rank of the large gates counts.** -/
theorem fam_rank (n r s : Nat) (S : Nat → Nat → Bool) (t : Nat → T3)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => ev (t g) (cntS (S g) y n)) r y = b2f (cntB y n))
    (L : Nat → Bool)
    (hdet : ∀ g, g < r → Nat.ble (s + 1) (sz (S g) n) = true → ∀ b c, b < n → c < n →
      (∀ u, u < r → L u = true → S u b = S u c) → S g b = S g c) :
    ∃ M, n ≤ (M + 4) * pw L r ∧ M * M ≤ M + r * (s * s) := by
  have hsz := cls_size S L n r
  have hcol : ∀ b c, cls S L n r b = true → cls S L n r c = true → ∀ u, u < r → L u = true → S u b = S u c :=
    fun b c hb hc u hu hL => (cls_hom S L n u r b hu hL hb).trans (cls_hom S L n u r c hu hL hc).symm
  have hcnt : cnt (clsN S L n r) n = cnt (cls S L n r) n :=
    cnt_congr' _ _ n (fun j hj => by
      show (cls S L n r j && Nat.blt j n) = cls S L n r j
      rw [LibAccOneBig.blt_t j n hj]; cases cls S L n r j <;> rfl)
  rw [← hcnt] at hsz
  have hcl : ∀ b, clsN S L n r b = true → cls S L n r b = true ∧ b < n := fun b hb =>
    ⟨(and_split _ _ hb).1, blt_lt b n (and_split _ _ hb).2⟩
  generalize clsN S L n r = C at hsz hcl
  cases Nat.lt_or_ge (cnt C n) 4 with
  | inl h4 => exact ⟨0, Nat.le_trans hsz (Nat.mul_le_mul_right _ (Nat.le_of_lt h4)), Nat.zero_le _⟩
  | inr h4 =>
    obtain ⟨u1, n1, c1, k1, e1⟩ := step C n 3 h4
    obtain ⟨u2, n2, c2, k2, e2⟩ := step (rmv C u1) n 2 k1
    obtain ⟨u3, n3, c3, k3, e3⟩ := step (rmv (rmv C u1) u2) n 1 k2
    obtain ⟨u4, n4, c4, _, e4⟩ := step (rmv (rmv (rmv C u1) u2) u3) n 0 k3
    have subF : ∀ b, rmv (rmv (rmv (rmv C u1) u2) u3) u4 b = true → C b = true := fun b hb =>
      rmv_sub _ _ _ (rmv_sub _ _ _ (rmv_sub _ _ _ (rmv_sub _ _ _ hb)))
    have m2 : C u2 = true := rmv_sub _ _ _ c2
    have m3 : C u3 = true := rmv_sub _ _ _ (rmv_sub _ _ _ c3)
    have m4 : C u4 = true := rmv_sub _ _ _ (rmv_sub _ _ _ (rmv_sub _ _ _ c4))
    have same : ∀ g, Lg S n r s g = true → ∀ b, C b = true → S g b = S g u1 := by
      intro g hg b hb
      obtain ⟨hgr, hbig⟩ := and_split _ _ hg
      obtain ⟨cb, bn⟩ := hcl b hb
      obtain ⟨cu, un⟩ := hcl u1 c1
      exact hdet g (blt_lt g r hgr) hbig b u1 bn un (hcol b u1 cb cu)
    have f1 := rmv_keep _ u4 u1 (rmv_keep _ u3 u1 (rmv_keep _ u2 u1 (rmv_self C u1)))
    have f2 := rmv_keep _ u4 u2 (rmv_keep _ u3 u2 (rmv_self (rmv C u1) u2))
    have f3 := rmv_keep _ u4 u3 (rmv_self (rmv (rmv C u1) u2) u3)
    have f4 := rmv_self (rmv (rmv (rmv C u1) u2) u3) u4
    have d21 : u2 ≠ u1 := ne_of_F _ u2 u1 c2 (rmv_self C u1)
    have d31 : u3 ≠ u1 := ne_of_F _ u3 u1 c3 (rmv_keep _ u2 u1 (rmv_self C u1))
    have d32 : u3 ≠ u2 := ne_of_F _ u3 u2 c3 (rmv_self (rmv C u1) u2)
    have d41 : u4 ≠ u1 := ne_of_F _ u4 u1 c4 (rmv_keep _ u3 u1 (rmv_keep _ u2 u1 (rmv_self C u1)))
    have d42 : u4 ≠ u2 := ne_of_F _ u4 u2 c4 (rmv_keep _ u3 u2 (rmv_self (rmv C u1) u2))
    have d43 : u4 ≠ u3 := ne_of_F _ u4 u3 c4 (rmv_self (rmv (rmv C u1) u2) u3)
    have hU : ∀ g, (Lg S n r s g && S g u1) = true →
        S g u1 = true ∧ S g u2 = true ∧ S g u3 = true ∧ S g u4 = true := by
      intro g hg
      obtain ⟨hL, hq⟩ := and_split _ _ hg
      exact ⟨hq, (same g hL u2 m2).trans hq, (same g hL u3 m3).trans hq, (same g hL u4 m4).trans hq⟩
    obtain ⟨y, hy⟩ := LibAccFamKill.fam_sum n r S t hC (Lg S n r s) (fun g => S g u1)
      (rmv (rmv (rmv (rmv C u1) u2) u3) u4) (fun _ => false) (fun _ _ => rfl)
      (fun g hg b hb => same g hg b (subF b hb)) u1 u2 u3 u4 n1 n2 n3 n4 rfl rfl rfl rfl f1 f2 f3 f4
      d21 d31 d32 d41 d42 d43 hU
    refine ⟨gsum (fun b => ind (rmv (rmv (rmv (rmv C u1) u2) u3) u4 b)) n, ?_, ?_⟩
    · rw [gsum_cnt']
      rw [← e1, ← e2, ← e3, ← e4] at hsz
      exact hsz
    · refine Nat.le_trans hy (Nat.add_le_add_left (Nat.le_trans (gsum_le _ (fun _ => s * s) r (fun g hg => ?_))
        (Nat.le_of_eq (gsum_const _ r))) _)
      have bd : gsum (fun b => ind (((!Lg S n r s g && S g b) && kil (t g) (cntS (S g) y n))
          && rmv (rmv (rmv (rmv C u1) u2) u3) u4 b)) n ≤ s := by
        cases e : Lg S n r s g
        · have e2 : (Nat.blt g r && Nat.ble (s + 1) (sz (S g) n)) = false := e
          rw [LibAccOneBig.blt_t g r hg] at e2
          have l : sz (S g) n ≤ s := Nat.le_of_lt_succ (LibAccPairSum.ble_false _ _ e2)
          refine Nat.le_trans (gsum_le _ (fun b => ind (S g b)) n (fun b _ => ?_))
            (Nat.le_trans (Nat.le_of_eq (sz_gsum (S g) n)) l)
          show ind (((true && S g b) && kil (t g) (cntS (S g) y n)) && rmv (rmv (rmv (rmv C u1) u2) u3) u4 b) ≤ ind (S g b)
          cases S g b <;> cases kil (t g) (cntS (S g) y n) <;> cases rmv (rmv (rmv (rmv C u1) u2) u3) u4 b <;> decide
        · refine Nat.le_trans (gsum_le _ (fun _ => 0) n (fun b _ => Nat.le_refl 0))
            (Nat.le_trans (Nat.le_of_eq (gsum_const 0 n)) (Nat.le_trans (Nat.le_of_eq (Nat.mul_zero n)) (Nat.zero_le s)))
      exact Nat.mul_le_mul bd bd

end LibAccFamRank

#print axioms LibAccFamRank.blt_lt
#print axioms LibAccFamRank.lin_det
#print axioms LibAccFamRank.clsN
#print axioms LibAccFamRank.fam_rank
