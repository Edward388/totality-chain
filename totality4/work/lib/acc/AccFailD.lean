/-
  lib/acc/AccFailD.lean — T46 shared library, P vs NP cell 5' (round 1051, depth-d failure count for OR).
  Reach sets of upper-layer gates (rnext: a gate reaches what its nonzero-weight lower gates reach) and the layers
  with the bad gates separated (mkL: reach meets X at least twice). The reach condition of AccReachN holds for the
  restriction to X (rn_mk, rn_mono, lays_mk; AccDep3Fail.bad_two, AccSep3X.sel_inj), so AccReachN.sepLXR gives:
  a MOD_6 circuit of any depth computing OR_n has |X| <= 10 F for every input set X, F - 1 = number of bad gates
  (failD).
    rnext, mkL (definitions); lays_mk, rn_mono, rn_mk, failD
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccReachN
import lib.acc.AccDep3Fail
namespace LibAccFailD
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

/-- reach of the gates of a layer (weights w over R lower gates whose reach is Q). -/
def rnext (R : Nat) (w : Nat → Nat → Nat) (Q : Nat → Nat → Bool) (i j : Nat) : Bool := orR (fun t => Ns w i t && Q t j) R

/-- upper layers with their bad gates (reach meets X at least twice) separated. -/
def mkL (X : Nat → Bool) (n : Nat) : List Lay → (Nat → Nat → Bool) → List SLay
  | [], _ => []
  | (R, w, h) :: L, Q => ((R, w, h), fun i => bad (rnext R w Q i) X n) :: mkL X n L (rnext R w Q)

theorem lays_mk (X : Nat → Bool) (n : Nat) : ∀ (L : List Lay) (Q : Nat → Nat → Bool), lays (mkL X n L Q) = L
  | [], _ => rfl
  | (R, w, h) :: L, Q => by
    show (R, w, h) :: lays (mkL X n L (rnext R w Q)) = (R, w, h) :: L
    rw [lays_mk X n L]

theorem rn_mono (n r : Nat) : ∀ (L : List SLay) (Q Q2 : Nat → Nat → Prop), (∀ t j, Q t j → Q2 t j) → RN n r L Q2 → RN n r L Q
  | [], _, _, _, _ => trivial
  | ((R, w, _), S) :: L, Q, Q2, hQ, ⟨h1, h2⟩ => by
    refine ⟨fun i hi e j j' hj hj' ⟨t, ht, a, b⟩ ⟨t', ht', a', b'⟩ => h1 i hi e j j' hj hj' ⟨t, ht, a, hQ t j b⟩ ⟨t', ht', a', hQ t' j' b'⟩, ?_⟩
    exact rn_mono n r L _ _ (fun i j ⟨e, t, ht, a, b⟩ => ⟨e, t, ht, a, hQ t j b⟩) h2

/-- the reach condition holds for the restriction to X when the bad gates are separated. -/
theorem rn_mk (X : Nat → Bool) (n r : Nat) : ∀ (L : List Lay) (Q : Nat → Nat → Bool),
    RN (cntS X n) r (mkL X n L Q) (fun t i => Q t (selF X n i) = true)
  | [], _ => trivial
  | (R, w, h) :: L, Q => by
    refine ⟨fun i _ e j j' hj hj' ⟨t, ht, a, b⟩ ⟨t', ht', a', b'⟩ => ?_, ?_⟩
    · have m := sel_mem X n j hj
      have m' := sel_mem X n j' hj'
      have g1 : rnext R w Q i (selF X n j) = true := orR_intro _ R t ht (and_t _ _ (ns_of w i t a) b)
      have g2 : rnext R w Q i (selF X n j') = true := orR_intro _ R t' ht' (and_t _ _ (ns_of w i t' a') b')
      exact sel_inj X n j j' hj hj' (bad_two _ X n _ _ e m.1 m'.1 (and_t _ _ g1 m.2.1) (and_t _ _ g2 m'.2.1))
    · refine rn_mono _ r _ _ _ (fun i j ⟨_, t, ht, a, b⟩ => ?_) (rn_mk X n r L (rnext R w Q))
      exact orR_intro _ R t ht (and_t _ _ (ns_of w i t a) b)

/-- **Failure count at any depth (OR).** A MOD_6 circuit with bottom layer (ab, hb) on n inputs, upper layers L and a
    MOD_6 top over r values computing OR_n: for every input set X, |X| <= 10 F where F - 1 is the number of gates
    (bottom and upper) whose reach set meets X at least twice. -/
theorem failD (n r : Nat) (ab hb : Nat → Nat → Nat) (L : List Lay) (T : Nat → Bool) (X : Nat → Bool)
    (hc : ∀ x, T (md 6 (gsum (up L (fun t => bv n ab hb t x)) r)) = LibAccDavCover.anyT x n) :
    cX X n ≤ 10 * FB r ((((cntS X n), (fun t i => ab t (selF X n i)), hb), fun t => bad (Ns ab t) X n) ::
      mkL X n L (Ns ab)) := by
  show gsum (fun j => LibAccHashCnt.ind (X j)) n ≤ _
  rw [← cntS_eq X n]
  match Nat.lt_or_ge (cntS X n) (10 * FB r ((((cntS X n), (fun t i => ab t (selF X n i)), hb),
      fun t => bad (Ns ab t) X n) :: mkL X n L (Ns ab)) + 1) with
  | .inl l => exact Nat.le_of_lt_succ l
  | .inr g =>
    exfalso
    refine LibAccReachN.sepLXR n r ab hb (fun t => bad (Ns ab t) X n) (mkL X n L (Ns ab)) T X ?_ g ?_
    · refine ⟨fun t _ e j j' hj hj' ⟨s, _, a, b⟩ ⟨s', _, a', b'⟩ => ?_, ?_⟩
      · have m := sel_mem X n j hj
        have m' := sel_mem X n j' hj'
        rw [← b] at a
        rw [← b'] at a'
        exact sel_inj X n j j' hj hj' (bad_two _ X n _ _ e m.1 m'.1 (and_t _ _ (ns_of ab t _ a) m.2.1)
          (and_t _ _ (ns_of ab t _ a') m'.2.1))
      · refine rn_mono _ r _ _ _ (fun t j ⟨_, s, _, a, b⟩ => ?_) (rn_mk X n r L (Ns ab))
        rw [← b] at a
        exact ns_of ab t _ a
    · intro x
      rw [lays_mk]
      exact hc x

end LibAccFailD

#print axioms LibAccFailD.lays_mk
#print axioms LibAccFailD.rn_mono
#print axioms LibAccFailD.rn_mk
#print axioms LibAccFailD.failD
