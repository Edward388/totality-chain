/-
  lib/acc/AccFailDB.lean — T46 shared library, P vs NP cell 5' (round 1054, depth-d failure count with big gates).
  As AccFailD.failD, but each layer comes with a chosen big set B (given in the SLay list, B0 at the bottom): big gates
  are separated outright and reach is propagated only through gates that are not big, so the reach family does not
  depend on the input set P (mkLB, lays_mkB, rn_mkB, or_ff). For any input set P, |P| <= 10 F, F - 1 = gates that
  are big or whose reach meets P at least twice (failDB). With P = X minus the inputs of band gates this is the depth-d
  form of AccDep3Fail.dep3_fail.
    mkLB (definition); or_ff, lays_mkB, rn_mkB, failDB
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFailD
namespace LibAccFailDB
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

theorem or_ff (b c : Bool) (h : (b || c) = false) : b = false ∧ c = false := by
  cases b <;> cases c <;> first | exact ⟨rfl, rfl⟩ | exact absurd h (fun q => Bool.noConfusion q)

/-- upper layers with chosen big sets B (given with each layer) and the bad gates separated; reach is propagated
    only through gates outside B (so it does not depend on P). -/
def mkLB (P : Nat → Bool) (n : Nat) : List SLay → (Nat → Nat → Bool) → List SLay
  | [], _ => []
  | ((R, w, h), B) :: L, Q =>
    ((R, w, h), fun i => B i || bad (rnext R w Q i) P n) :: mkLB P n L (fun i j => !B i && rnext R w Q i j)

theorem lays_mkB (P : Nat → Bool) (n : Nat) : ∀ (L : List SLay) (Q : Nat → Nat → Bool), lays (mkLB P n L Q) = lays L
  | [], _ => rfl
  | ((R, w, h), B) :: L, Q => by
    show (R, w, h) :: lays (mkLB P n L _) = (R, w, h) :: lays L
    rw [lays_mkB P n L]

theorem rn_mkB (P : Nat → Bool) (n r : Nat) : ∀ (L : List SLay) (Q : Nat → Nat → Bool),
    RN (cntS P n) r (mkLB P n L Q) (fun t i => Q t (selF P n i) = true)
  | [], _ => trivial
  | ((R, w, h), B) :: L, Q => by
    refine ⟨fun i _ e j j' hj hj' ⟨t, ht, a, b⟩ ⟨t', ht', a', b'⟩ => ?_, ?_⟩
    · have e2 := (or_ff _ _ e).2
      have m := sel_mem P n j hj
      have m' := sel_mem P n j' hj'
      have g1 : rnext R w Q i (selF P n j) = true := orR_intro _ R t ht (and_t _ _ (ns_of w i t a) b)
      have g2 : rnext R w Q i (selF P n j') = true := orR_intro _ R t' ht' (and_t _ _ (ns_of w i t' a') b')
      exact sel_inj P n j j' hj hj' (bad_two _ P n _ _ e2 m.1 m'.1 (and_t _ _ g1 m.2.1) (and_t _ _ g2 m'.2.1))
    · refine rn_mono _ r _ _ _ (fun i j ⟨e, t, ht, a, b⟩ => ?_) (rn_mkB P n r L (fun i j => !B i && rnext R w Q i j))
      show (!B i && rnext R w Q i (selF P n j)) = true
      rw [(or_ff _ _ e).1]
      exact orR_intro _ R t ht (and_t _ _ (ns_of w i t a) b)

/-- **Failure count at any depth with chosen big gates (OR).** For any input set P and any big sets (B0 at the
    bottom, one per upper layer in L), |P| <= 10 F, F - 1 = number of gates that are big or whose reach (through
    gates that are not big) meets P at least twice. -/
theorem failDB (n r : Nat) (ab hb : Nat → Nat → Nat) (B0 : Nat → Bool) (L : List SLay) (T : Nat → Bool)
    (P : Nat → Bool)
    (hc : ∀ x, T (md 6 (gsum (up (lays L) (fun t => bv n ab hb t x)) r)) = LibAccDavCover.anyT x n) :
    cX P n ≤ 10 * FB r ((((cntS P n), (fun t i => ab t (selF P n i)), hb), fun t => B0 t || bad (Ns ab t) P n) ::
      mkLB P n L (fun t j => !B0 t && Ns ab t j)) := by
  show gsum (fun j => LibAccHashCnt.ind (P j)) n ≤ _
  rw [← cntS_eq P n]
  match Nat.lt_or_ge (cntS P n) (10 * FB r ((((cntS P n), (fun t i => ab t (selF P n i)), hb),
      fun t => B0 t || bad (Ns ab t) P n) :: mkLB P n L (fun t j => !B0 t && Ns ab t j)) + 1) with
  | .inl l => exact Nat.le_of_lt_succ l
  | .inr g =>
    exfalso
    refine LibAccReachN.sepLXR n r ab hb (fun t => B0 t || bad (Ns ab t) P n) (mkLB P n L (fun t j => !B0 t && Ns ab t j))
      T P ?_ g ?_
    · refine ⟨fun t _ e j j' hj hj' ⟨s, _, a, b⟩ ⟨s', _, a', b'⟩ => ?_, ?_⟩
      · have e2 := (or_ff _ _ e).2
        have m := sel_mem P n j hj
        have m' := sel_mem P n j' hj'
        rw [← b] at a
        rw [← b'] at a'
        exact sel_inj P n j j' hj hj' (bad_two _ P n _ _ e2 m.1 m'.1 (and_t _ _ (ns_of ab t _ a) m.2.1)
          (and_t _ _ (ns_of ab t _ a') m'.2.1))
      · refine rn_mono _ r _ _ _ (fun t j ⟨e, s, _, a, b⟩ => ?_) (rn_mkB P n r L (fun t j => !B0 t && Ns ab t j))
        rw [← b] at a
        show (!B0 t && Ns ab t (selF P n j)) = true
        rw [(or_ff _ _ e).1]
        exact ns_of ab t _ a
    · intro x
      rw [lays_mkB]
      exact hc x

end LibAccFailDB

#print axioms LibAccFailDB.or_ff
#print axioms LibAccFailDB.lays_mkB
#print axioms LibAccFailDB.rn_mkB
#print axioms LibAccFailDB.failDB
