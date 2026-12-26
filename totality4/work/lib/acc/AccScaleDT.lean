/-
  lib/acc/AccScaleDT.lean — T46 shared library, P vs NP cell 5' (round 1057, all scales at any depth with thresholds).
  One index for all gates: propagated reach (GFT, GallT; through small gates only, so independent of the hashed set)
  and big indicators (GBT, GbigT, NBig); the separated count of AccFailDT is at most NBig + (bad gates for X) + 1
  (bad_mono, cnt0_mkLZ, fb_le, fb_allT). AccScaleSumRm.all_failR: a MOD_6 circuit of any depth computing OR_n with
  thresholds per layer satisfies n K0 J <= 40 K0 (total propagated reach) + 20 (NBig + 2)(n! + 1) + |E| K0 J
  (scaleDT), E = inputs reached by band gates.
    GNT, GFT, GBT, GallT, GbigT, NBig (definitions); bad_mono, cnt0_mkLZ, fb_le, fb_allT, scaleDT
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFailDT
import lib.acc.AccScaleD
namespace LibAccScaleDT
set_option autoImplicit false
open LibMod
open LibAccDep2Sep (gsum gsum_congr cntS selF)
open LibAccDep3Red (bv)
open LibAccDepGen (Lay up)
open LibAccHashSum (fact gsum_add)
open LibAccHashCnt (ind)
open LibAccHashAvg (cX inX gsum_le)
open LibAccScaleSum (bad Sc)
open LibAccDep2Wire (Ns cntS_eq)
open LibAccDep3Fail (gsum_split)
open LibAccDep3Scale (ind_or cX_le)
open LibAccLayAff (SLay cnt0)
open LibAccSepL (FB)
open LibAccFailD (rnext)
open LibAccFailDZ (ZLay mkLZ)
open LibAccFailDT (TLay tl tc bigT bandT mkZ B0 Z0 Q1 Et failDT)

def GNT (r : Nat) : List TLay → Nat
  | [] => 0
  | (_, _, _) :: L => tc r L + GNT r L

/-- propagated reach of the gates of all upper layers (one index). -/
def GFT (n r : Nat) : List TLay → (Nat → Nat → Bool) → Nat → Nat → Bool
  | [], _ => fun _ _ => false
  | ((R, w, _), lo, hi) :: L, Q => fun k =>
    cond (Nat.blt k (tc r L)) (rnext R w Q k)
      (GFT n r L (fun i j => !(bigT n hi (rnext R w Q) i || bandT n (tc r L) lo hi (rnext R w Q) i) && rnext R w Q i j)
        (k - tc r L))

/-- big indicator of the gates of all upper layers (one index). -/
def GBT (n r : Nat) : List TLay → (Nat → Nat → Bool) → Nat → Bool
  | [], _ => fun _ => false
  | ((R, w, _), lo, hi) :: L, Q => fun k =>
    cond (Nat.blt k (tc r L)) (bigT n hi (rnext R w Q) k)
      (GBT n r L (fun i j => !(bigT n hi (rnext R w Q) i || bandT n (tc r L) lo hi (rnext R w Q) i) && rnext R w Q i j)
        (k - tc r L))

theorem bad_mono (N P X : Nat → Bool) (n : Nat) (h : ∀ j, j < n → P j = true → X j = true) :
    ind (bad N P n) ≤ ind (bad N X n) := by
  have c : cX (fun j => N j && P j) n ≤ cX (fun j => N j && X j) n :=
    cX_le _ _ n (fun j hj e => by
      cases hN : N j <;> cases hP : P j <;> rw [hN, hP] at e
      · exact absurd e (fun q => Bool.noConfusion q)
      · exact absurd e (fun q => Bool.noConfusion q)
      · exact absurd e (fun q => Bool.noConfusion q)
      · show (true && X j) = true; rw [h j hj hP]; rfl)
  show ind (Nat.ble 2 (cX (fun j => N j && P j) n)) ≤ ind (Nat.ble 2 (cX (fun j => N j && X j) n))
  cases e : Nat.ble 2 (cX (fun j => N j && P j) n) with
  | false => exact Nat.zero_le _
  | true =>
    rw [Nat.ble_eq_true_of_le (Nat.le_trans (Nat.le_of_ble_eq_true e) c)]
    exact Nat.le_refl _

theorem cnt0_mkLZ (P : Nat → Bool) (n r : Nat) : ∀ (L : List TLay) (Q : Nat → Nat → Bool),
    cnt0 r (mkLZ P n (mkZ n r L Q) Q) = tc r L
  | [], _ => rfl
  | ((_, _, _), _, _) :: _, _ => rfl

theorem fb_le (P X : Nat → Bool) (n r : Nat) (hPX : ∀ j, j < n → P j = true → X j = true) :
    ∀ (L : List TLay) (Q : Nat → Nat → Bool),
    FB r (mkLZ P n (mkZ n r L Q) Q) ≤ gsum (fun k => ind (GBT n r L Q k) + ind (bad (GFT n r L Q k) X n)) (GNT r L) + 1
  | [], _ => Nat.le_refl _
  | ((R, w, h), lo, hi) :: L, Q => by
    show cntS (fun i => bigT n hi (rnext R w Q) i || bad (rnext R w Q i) P n)
        (cnt0 r (mkLZ P n (mkZ n r L _) _)) + FB r (mkLZ P n (mkZ n r L _) _) ≤
      gsum (fun k => ind (GBT n r (((R, w, h), lo, hi) :: L) Q k) + ind (bad (GFT n r (((R, w, h), lo, hi) :: L) Q k) X n))
        (tc r L + GNT r L) + 1
    rw [cnt0_mkLZ, cntS_eq, gsum_split, Nat.add_assoc]
    refine Nat.add_le_add ?_ ?_
    · refine gsum_le _ _ _ (fun k hk => Nat.le_trans (ind_or _ _) ?_)
      show _ ≤ ind (cond (Nat.blt k (tc r L)) (bigT n hi (rnext R w Q) k) _) +
        ind (bad (cond (Nat.blt k (tc r L)) (rnext R w Q k) _) X n)
      rw [LibAccSignQ.blt_lt hk]
      exact Nat.add_le_add_left (bad_mono _ P X n hPX) _
    · refine Nat.le_trans (fb_le P X n r hPX L _) (Nat.add_le_add_right (Nat.le_of_eq ?_) 1)
      refine gsum_congr _ _ _ (fun i _ => ?_)
      show _ = ind (cond (Nat.blt (tc r L + i) (tc r L)) _ (GBT n r L _ (tc r L + i - tc r L))) +
        ind (bad (cond (Nat.blt (tc r L + i) (tc r L)) _ (GFT n r L _ (tc r L + i - tc r L))) X n)
      rw [LibAccSignQ.blt_ge, LibAccSep3.add_sub_l]; rfl

def GallT (n r lo0 hi0 : Nat) (ab : Nat → Nat → Nat) (L : List TLay) (k : Nat) : Nat → Bool :=
  cond (Nat.blt k (tc r L)) (Ns ab k) (GFT n r L (Q1 n (tc r L) lo0 hi0 ab) (k - tc r L))

def GbigT (n r lo0 hi0 : Nat) (ab : Nat → Nat → Nat) (L : List TLay) (k : Nat) : Bool :=
  cond (Nat.blt k (tc r L)) (B0 n hi0 ab k) (GBT n r L (Q1 n (tc r L) lo0 hi0 ab) (k - tc r L))

/-- number of big gates (all layers). -/
def NBig (n r lo0 hi0 : Nat) (ab : Nat → Nat → Nat) (L : List TLay) : Nat :=
  gsum (fun k => ind (GbigT n r lo0 hi0 ab L k)) (tc r L + GNT r L)

theorem fb_allT (P X : Nat → Bool) (n r lo0 hi0 : Nat) (ab hb : Nat → Nat → Nat) (L : List TLay)
    (hPX : ∀ j, j < n → P j = true → X j = true) :
    FB r ((((cntS P n), (fun t i => ab t (selF P n i)), hb), fun t => B0 n hi0 ab t || bad (Ns ab t) P n) ::
      mkLZ P n (mkZ n r L (Q1 n (tc r L) lo0 hi0 ab)) (Q1 n (tc r L) lo0 hi0 ab)) ≤
    NBig n r lo0 hi0 ab L + gsum (fun k => ind (bad (GallT n r lo0 hi0 ab L k) X n)) (tc r L + GNT r L) + 1 := by
  show cntS (fun t => B0 n hi0 ab t || bad (Ns ab t) P n) (cnt0 r (mkLZ P n (mkZ n r L _) _)) +
      FB r (mkLZ P n (mkZ n r L _) _) ≤ _
  rw [cnt0_mkLZ, cntS_eq]
  have h1 := fb_le P X n r hPX L (Q1 n (tc r L) lo0 hi0 ab)
  have h0 : gsum (fun t => ind (B0 n hi0 ab t || bad (Ns ab t) P n)) (tc r L) ≤
      gsum (fun k => ind (B0 n hi0 ab k) + ind (bad (Ns ab k) X n)) (tc r L) :=
    gsum_le _ _ _ (fun k _ => Nat.le_trans (ind_or _ _) (Nat.add_le_add_left (bad_mono _ P X n hPX) _))
  refine Nat.le_trans (Nat.add_le_add h0 h1) (Nat.le_of_eq ?_)
  have e : NBig n r lo0 hi0 ab L + gsum (fun k => ind (bad (GallT n r lo0 hi0 ab L k) X n)) (tc r L + GNT r L) =
      gsum (fun k => ind (GbigT n r lo0 hi0 ab L k) + ind (bad (GallT n r lo0 hi0 ab L k) X n)) (tc r L + GNT r L) :=
    (gsum_add _ _ _).symm
  rw [e, gsum_split]
  have a : gsum (fun k => ind (B0 n hi0 ab k) + ind (bad (Ns ab k) X n)) (tc r L) =
      gsum (fun k => ind (GbigT n r lo0 hi0 ab L k) + ind (bad (GallT n r lo0 hi0 ab L k) X n)) (tc r L) :=
    gsum_congr _ _ _ (fun k hk => by
      show _ = ind (cond (Nat.blt k (tc r L)) _ _) + ind (bad (cond (Nat.blt k (tc r L)) _ _) X n)
      rw [LibAccSignQ.blt_lt hk]; rfl)
  have b : gsum (fun k => ind (GBT n r L (Q1 n (tc r L) lo0 hi0 ab) k) +
        ind (bad (GFT n r L (Q1 n (tc r L) lo0 hi0 ab) k) X n)) (GNT r L) =
      gsum (fun i => ind (GbigT n r lo0 hi0 ab L (tc r L + i)) + ind (bad (GallT n r lo0 hi0 ab L (tc r L + i)) X n))
        (GNT r L) :=
    gsum_congr _ _ _ (fun i _ => by
      show _ = ind (cond (Nat.blt (tc r L + i) (tc r L)) _ (GBT n r L _ (tc r L + i - tc r L))) +
        ind (bad (cond (Nat.blt (tc r L + i) (tc r L)) _ (GFT n r L _ (tc r L + i - tc r L))) X n)
      rw [LibAccSignQ.blt_ge, LibAccSep3.add_sub_l]; rfl)
  rw [a, b, Nat.add_assoc]

/-- **All scales at any depth with thresholds (OR).** n K0 J <= 40 K0 (total propagated reach) + 20 (NBig + 2)(n! + 1)
    + |E| K0 J, E = inputs reached by band gates, NBig = number of big gates. -/
theorem scaleDT (n r lo0 hi0 K0 J : Nat) (ab hb : Nat → Nat → Nat) (L : List TLay) (T : Nat → Bool)
    (hK : ∀ j, j < J → K0 * 2 ^ j ≤ fact n + 1)
    (hc : ∀ x, T (md 6 (gsum (up (tl L) (fun t => bv n ab hb t x)) r)) = LibAccDavCover.anyT x n) :
    n * K0 * J ≤ 4 * 10 * K0 * gsum (fun k => cX (GallT n r lo0 hi0 ab L k) n) (tc r L + GNT r L) +
      2 * (NBig n r lo0 hi0 ab L + 2) * 10 * (fact n + 1) + cX (Et n r lo0 hi0 ab L) n * K0 * J :=
  LibAccScaleSumRm.all_failR (GallT n r lo0 hi0 ab L) (Et n r lo0 hi0 ab L) (tc r L + GNT r L) n K0 J 10
    (NBig n r lo0 hi0 ab L) hK
    (fun j _ a b _ _ => by
      have q := failDT n r lo0 hi0 ab hb L T (inX (fact n) (K0 * 2 ^ j) a b) hc
      have f := fb_allT (fun i => inX (fact n) (K0 * 2 ^ j) a b i && !(Et n r lo0 hi0 ab L i)) (inX (fact n) (K0 * 2 ^ j) a b)
        n r lo0 hi0 ab hb L (fun i _ e => (LibAccDep3Fail.pj _ _ i e).1)
      have q2 := Nat.le_trans q (Nat.add_le_add_right (Nat.mul_le_mul_left 10 f) _)
      show _ ≤ 10 * (gsum (fun i => ind (bad (GallT n r lo0 hi0 ab L i) (inX (fact n) (K0 * 2 ^ j) a b) n)) (tc r L + GNT r L)
        + NBig n r lo0 hi0 ab L + 2) + _
      generalize gsum (fun i => ind (bad (GallT n r lo0 hi0 ab L i) (inX (fact n) (K0 * 2 ^ j) a b) n)) (tc r L + GNT r L) = s at q2
      generalize cX (inX (fact n) (K0 * 2 ^ j) a b) n = c at q2
      generalize cX (fun i => Et n r lo0 hi0 ab L i && inX (fact n) (K0 * 2 ^ j) a b i) n = e at q2
      generalize NBig n r lo0 hi0 ab L = B at q2
      refine Nat.le_trans (Nat.succ_le_succ q2) ?_
      have e2 : 10 * (s + B + 2) + e = (10 * (B + s + 1) + e + 1) + 9 := by lib_nat
      rw [e2]
      exact Nat.le_add_right _ _)

end LibAccScaleDT

#print axioms LibAccScaleDT.bad_mono
#print axioms LibAccScaleDT.cnt0_mkLZ
#print axioms LibAccScaleDT.fb_le
#print axioms LibAccScaleDT.fb_allT
#print axioms LibAccScaleDT.scaleDT
