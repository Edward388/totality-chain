/-
  lib/acc/AccFailDZ.lean — T46 shared library, P vs NP cell 5' (round 1055, depth-d failure count with big and
  excluded gates). Each layer carries a big set B (separated) and an excluded set Z (band gates: not separated, not
  propagated, and required to reach no input of P — ZOK). Reach goes only through gates outside B and Z, so the
  reach family is independent of P (mkLZ, zl, lays_mkLZ, rn_mkLZ). failDZ: |P| <= 10 F, F - 1 = gates that are big or
  whose reach meets P at least twice. With Z = band gates and P = X minus their reach this is the general-depth form
  of AccDep3Fail.dep3_fail.
    ZLay, zl, mkLZ, ZOK (definitions); lays_mkLZ, rn_mkLZ, failDZ
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFailDB
namespace LibAccFailDZ
set_option autoImplicit false
open LibMod
open LibAccDep2Sep (gsum cntS selF)
open LibAccDep2Sub (sel_mem)
open LibAccSep3X (sel_inj)
open LibAccDep3Red (bv)
open LibAccDepGen (Lay up)
open LibAccHashAvg (cX)
open LibAccScaleSum (bad)
open LibAccDep2Wire (Ns cntS_eq)
open LibAccDep3Fail (orR orR_intro bad_two ns_of and_t)
open LibAccLayAff (SLay lays cnt0)
open LibAccSepL (FB)
open LibAccReachN (RN)
open LibAccFailD (rnext rn_mono)
open LibAccFailDB (or_ff)

/-- a layer with a big set B (separated) and an excluded set Z (not propagated, must miss P). -/
abbrev ZLay := Lay × (Nat → Bool) × (Nat → Bool)

def zl : List ZLay → List Lay
  | [] => []
  | (l, _, _) :: L => l :: zl L

/-- separated layers; reach goes only through gates outside B and Z. -/
def mkLZ (P : Nat → Bool) (n : Nat) : List ZLay → (Nat → Nat → Bool) → List SLay
  | [], _ => []
  | ((R, w, h), B, Z) :: L, Q =>
    ((R, w, h), fun i => B i || bad (rnext R w Q i) P n) :: mkLZ P n L (fun i j => !(B i || Z i) && rnext R w Q i j)

/-- excluded gates reach no input of P. -/
def ZOK (P : Nat → Bool) (n : Nat) : List ZLay → (Nat → Nat → Bool) → Prop
  | [], _ => True
  | ((R, w, _), B, Z) :: L, Q =>
    (∀ i j, j < n → Z i = true → rnext R w Q i j = true → P j = false) ∧
    ZOK P n L (fun i j => !(B i || Z i) && rnext R w Q i j)

theorem lays_mkLZ (P : Nat → Bool) (n : Nat) : ∀ (L : List ZLay) (Q : Nat → Nat → Bool), lays (mkLZ P n L Q) = zl L
  | [], _ => rfl
  | ((R, w, h), B, Z) :: L, Q => by
    show (R, w, h) :: lays (mkLZ P n L _) = (R, w, h) :: zl L
    rw [lays_mkLZ P n L]

theorem rn_mkLZ (P : Nat → Bool) (n r : Nat) : ∀ (L : List ZLay) (Q : Nat → Nat → Bool), ZOK P n L Q →
    RN (cntS P n) r (mkLZ P n L Q) (fun t i => i < cntS P n → Q t (selF P n i) = true)
  | [], _, _ => trivial
  | ((R, w, h), B, Z) :: L, Q, ⟨hz, hZ⟩ => by
    refine ⟨fun i _ e j j' hj hj' ⟨t, ht, a, b⟩ ⟨t', ht', a', b'⟩ => ?_, ?_⟩
    · have e2 := (or_ff _ _ e).2
      have m := sel_mem P n j hj
      have m' := sel_mem P n j' hj'
      have g1 : rnext R w Q i (selF P n j) = true := orR_intro _ R t ht (and_t _ _ (ns_of w i t a) (b hj))
      have g2 : rnext R w Q i (selF P n j') = true := orR_intro _ R t' ht' (and_t _ _ (ns_of w i t' a') (b' hj'))
      exact sel_inj P n j j' hj hj' (bad_two _ P n _ _ e2 m.1 m'.1 (and_t _ _ g1 m.2.1) (and_t _ _ g2 m'.2.1))
    · refine rn_mono _ r _ _ _ (fun i j ⟨e, t, ht, a, b⟩ hjj => ?_) (rn_mkLZ P n r L _ hZ)
      have m := sel_mem P n j hjj
      have g : rnext R w Q i (selF P n j) = true := orR_intro _ R t ht (and_t _ _ (ns_of w i t a) (b hjj))
      show (!(B i || Z i) && rnext R w Q i (selF P n j)) = true
      rw [(or_ff _ _ e).1, g]
      cases ez : Z i with
      | false => rfl
      | true =>
        have := hz i (selF P n j) m.1 ez g
        rw [m.2.1] at this
        exact absurd this (fun q => Bool.noConfusion q)

/-- **Failure count at any depth with big and excluded gates (OR).** Bottom layer with big set B0 and excluded set Z0,
    upper layers with (B, Z); if the excluded gates reach no input of P (ZOK, Z0 bottom condition), then
    |P| <= 10 F, F - 1 = gates that are big or whose reach (through gates neither big nor excluded) meets P twice. -/
theorem failDZ (n r : Nat) (ab hb : Nat → Nat → Nat) (B0 Z0 : Nat → Bool) (L : List ZLay) (T : Nat → Bool)
    (P : Nat → Bool)
    (hz0 : ∀ t j, j < n → Z0 t = true → Ns ab t j = true → P j = false)
    (hZ : ZOK P n L (fun t j => !(B0 t || Z0 t) && Ns ab t j))
    (hc : ∀ x, T (md 6 (gsum (up (zl L) (fun t => bv n ab hb t x)) r)) = LibAccDavCover.anyT x n) :
    cX P n ≤ 10 * FB r ((((cntS P n), (fun t i => ab t (selF P n i)), hb), fun t => B0 t || bad (Ns ab t) P n) ::
      mkLZ P n L (fun t j => !(B0 t || Z0 t) && Ns ab t j)) := by
  show gsum (fun j => LibAccHashCnt.ind (P j)) n ≤ _
  rw [← cntS_eq P n]
  match Nat.lt_or_ge (cntS P n) (10 * FB r ((((cntS P n), (fun t i => ab t (selF P n i)), hb),
      fun t => B0 t || bad (Ns ab t) P n) :: mkLZ P n L (fun t j => !(B0 t || Z0 t) && Ns ab t j)) + 1) with
  | .inl l => exact Nat.le_of_lt_succ l
  | .inr g =>
    exfalso
    refine LibAccReachN.sepLXR n r ab hb (fun t => B0 t || bad (Ns ab t) P n)
      (mkLZ P n L (fun t j => !(B0 t || Z0 t) && Ns ab t j)) T P ?_ g ?_
    · refine ⟨fun t _ e j j' hj hj' ⟨s, _, a, b⟩ ⟨s', _, a', b'⟩ => ?_, ?_⟩
      · have e2 := (or_ff _ _ e).2
        have m := sel_mem P n j hj
        have m' := sel_mem P n j' hj'
        rw [← b] at a
        rw [← b'] at a'
        exact sel_inj P n j j' hj hj' (bad_two _ P n _ _ e2 m.1 m'.1 (and_t _ _ (ns_of ab t _ a) m.2.1)
          (and_t _ _ (ns_of ab t _ a') m'.2.1))
      · refine rn_mono _ r _ _ _ (fun t j ⟨e, s, _, a, b⟩ hjj => ?_) (rn_mkLZ P n r L _ hZ)
        rw [← b] at a
        have m := sel_mem P n j hjj
        have g : Ns ab t (selF P n j) = true := ns_of ab t _ a
        show (!(B0 t || Z0 t) && Ns ab t (selF P n j)) = true
        rw [(or_ff _ _ e).1, g]
        cases ez : Z0 t with
        | false => rfl
        | true =>
          have := hz0 t (selF P n j) m.1 ez g
          rw [m.2.1] at this
          exact absurd this (fun q => Bool.noConfusion q)
    · intro x
      rw [lays_mkLZ]
      exact hc x

end LibAccFailDZ

#print axioms LibAccFailDZ.lays_mkLZ
#print axioms LibAccFailDZ.rn_mkLZ
#print axioms LibAccFailDZ.failDZ
