/-
  lib/acc/AccScaleD.lean — T46 shared library, P vs NP cell 5' (round 1052, all scales at any depth for OR).
  The separated count of AccFailD is the number of bad gates over one index of all gates (Gall: bottom gates reach
  their inputs, upper gates their rnext reach; GF, GN, cntL, cnt0_mk, fb_eq, fb_all). With AccScaleSumRm.all_failR:
  a MOD_6 circuit of any depth computing OR_n satisfies n K0 J <= 40 K0 (sum over all gates of the number of inputs
  reached) + 40 (n! + 1) for every K0, J with K0 2^j <= n! + 1 (scaleD).
    cntL, GN, GF, Gall (definitions); cnt0_mk, fb_eq, fb_all, cx_false, scaleD
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFailD
import lib.acc.AccDep3Scale
namespace LibAccScaleD
set_option autoImplicit false
open LibMod
open LibAccDep2Sep (gsum gsum_congr cntS selF)
open LibAccDep3Red (bv)
open LibAccDepGen (Lay up)
open LibAccHashSum (fact)
open LibAccHashCnt (ind)
open LibAccHashAvg (cX inX)
open LibAccScaleSum (bad Sc)
open LibAccDep2Wire (Ns cntS_eq)
open LibAccDep3Fail (gsum_split)
open LibAccLayAff (SLay cnt0)
open LibAccSepL (FB)
open LibAccFailD (rnext mkL failD)

/-- number of gates of the lowest layer of L (r if L is empty). -/
def cntL (r : Nat) : List Lay → Nat
  | [] => r
  | (R, _, _) :: _ => R

/-- number of gates in the upper layers (the top values included). -/
def GN (r : Nat) : List Lay → Nat
  | [] => 0
  | (_, _, _) :: L => cntL r L + GN r L

/-- reach sets of all upper-layer gates, one index. -/
def GF (r : Nat) : List Lay → (Nat → Nat → Bool) → Nat → Nat → Bool
  | [], _ => fun _ _ => false
  | (R, w, _) :: L, Q => fun k => cond (Nat.blt k (cntL r L)) (rnext R w Q k) (GF r L (rnext R w Q) (k - cntL r L))

theorem cnt0_mk (X : Nat → Bool) (n r : Nat) : ∀ (L : List Lay) (Q : Nat → Nat → Bool), cnt0 r (mkL X n L Q) = cntL r L
  | [], _ => rfl
  | (_, _, _) :: _, _ => rfl

theorem fb_eq (X : Nat → Bool) (n r : Nat) : ∀ (L : List Lay) (Q : Nat → Nat → Bool),
    FB r (mkL X n L Q) = gsum (fun k => ind (bad (GF r L Q k) X n)) (GN r L) + 1
  | [], _ => rfl
  | (R, w, h) :: L, Q => by
    show cntS (fun i => bad (rnext R w Q i) X n) (cnt0 r (mkL X n L (rnext R w Q))) + FB r (mkL X n L (rnext R w Q)) =
      gsum (fun k => ind (bad (GF r ((R, w, h) :: L) Q k) X n)) (cntL r L + GN r L) + 1
    rw [fb_eq X n r L (rnext R w Q), cnt0_mk, cntS_eq, gsum_split]
    have e1 : gsum (fun i => ind (bad (rnext R w Q i) X n)) (cntL r L) =
        gsum (fun k => ind (bad (GF r ((R, w, h) :: L) Q k) X n)) (cntL r L) :=
      gsum_congr _ _ _ (fun k hk => by
        show ind (bad (rnext R w Q k) X n) = ind (bad (cond (Nat.blt k (cntL r L)) (rnext R w Q k) _) X n)
        rw [LibAccSignQ.blt_lt hk]; rfl)
    have e2 : gsum (fun k => ind (bad (GF r L (rnext R w Q) k) X n)) (GN r L) =
        gsum (fun i => ind (bad (GF r ((R, w, h) :: L) Q (cntL r L + i)) X n)) (GN r L) :=
      gsum_congr _ _ _ (fun i _ => by
        show _ = ind (bad (cond (Nat.blt (cntL r L + i) (cntL r L)) _ (GF r L (rnext R w Q) (cntL r L + i - cntL r L))) X n)
        rw [LibAccSignQ.blt_ge, LibAccSep3.add_sub_l]; rfl)
    rw [e1, e2, Nat.add_assoc]

/-- all gates: bottom gates (reach = their inputs) then the upper-layer gates. -/
def Gall (r : Nat) (ab : Nat → Nat → Nat) (L : List Lay) (k : Nat) : Nat → Bool :=
  cond (Nat.blt k (cntL r L)) (Ns ab k) (GF r L (Ns ab) (k - cntL r L))

theorem fb_all (X : Nat → Bool) (n r : Nat) (ab hb : Nat → Nat → Nat) (L : List Lay) :
    FB r ((((cntS X n), (fun t i => ab t (selF X n i)), hb), fun t => bad (Ns ab t) X n) :: mkL X n L (Ns ab)) =
      gsum (fun k => ind (bad (Gall r ab L k) X n)) (cntL r L + GN r L) + 1 := by
  show cntS (fun t => bad (Ns ab t) X n) (cnt0 r (mkL X n L (Ns ab))) + FB r (mkL X n L (Ns ab)) = _
  rw [fb_eq, cnt0_mk, cntS_eq, gsum_split]
  have e1 : gsum (fun t => ind (bad (Ns ab t) X n)) (cntL r L) =
      gsum (fun k => ind (bad (Gall r ab L k) X n)) (cntL r L) :=
    gsum_congr _ _ _ (fun k hk => by
      show _ = ind (bad (cond (Nat.blt k (cntL r L)) (Ns ab k) _) X n)
      rw [LibAccSignQ.blt_lt hk]; rfl)
  have e2 : gsum (fun k => ind (bad (GF r L (Ns ab) k) X n)) (GN r L) =
      gsum (fun i => ind (bad (Gall r ab L (cntL r L + i)) X n)) (GN r L) :=
    gsum_congr _ _ _ (fun i _ => by
      show _ = ind (bad (cond (Nat.blt (cntL r L + i) (cntL r L)) _ (GF r L (Ns ab) (cntL r L + i - cntL r L))) X n)
      rw [LibAccSignQ.blt_ge, LibAccSep3.add_sub_l]; rfl)
  rw [e1, e2, Nat.add_assoc]

theorem cx_false (X : Nat → Bool) (n : Nat) : cX (fun i => false && X i) n = 0 := by
  show gsum (fun i => ind (false && X i)) n = 0
  exact LibAccHashAvg.gsum_zero n

/-- **All scales at any depth (OR).** A MOD_6 circuit of any depth computing OR_n: n K0 J <= 40 K0 (total reach
    size) + 40 (n! + 1), where total reach size = sum over all gates of the number of inputs it reaches. -/
theorem scaleD (n r K0 J : Nat) (ab hb : Nat → Nat → Nat) (L : List Lay) (T : Nat → Bool)
    (hK : ∀ j, j < J → K0 * 2 ^ j ≤ fact n + 1)
    (hc : ∀ x, T (md 6 (gsum (up L (fun t => bv n ab hb t x)) r)) = LibAccDavCover.anyT x n) :
    n * K0 * J ≤ 4 * 10 * K0 * gsum (fun k => cX (Gall r ab L k) n) (cntL r L + GN r L) + 2 * (0 + 2) * 10 * (fact n + 1) +
      cX (fun _ => false) n * K0 * J :=
  LibAccScaleSumRm.all_failR (Gall r ab L) (fun _ => false) (cntL r L + GN r L) n K0 J 10 0 hK
    (fun j _ a b _ _ => by
      have q := failD n r ab hb L T (inX (fact n) (K0 * 2 ^ j) a b) hc
      rw [fb_all] at q
      rw [cx_false]
      show _ ≤ 10 * (gsum (fun k => ind (bad (Gall r ab L k) (inX (fact n) (K0 * 2 ^ j) a b) n)) (cntL r L + GN r L) + 0 + 2) + 0
      generalize gsum (fun k => ind (bad (Gall r ab L k) (inX (fact n) (K0 * 2 ^ j) a b) n)) (cntL r L + GN r L) = s at q
      generalize cX (inX (fact n) (K0 * 2 ^ j) a b) n = c at q
      refine Nat.le_trans (Nat.succ_le_succ q) ?_
      have e : 10 * (s + 0 + 2) + 0 = (10 * (s + 1) + 1) + 9 := by lib_nat
      rw [e]
      exact Nat.le_add_right _ _)

end LibAccScaleD

#print axioms LibAccScaleD.cnt0_mk
#print axioms LibAccScaleD.fb_eq
#print axioms LibAccScaleD.fb_all
#print axioms LibAccScaleD.cx_false
#print axioms LibAccScaleD.scaleD
