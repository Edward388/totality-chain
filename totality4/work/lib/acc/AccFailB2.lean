/-
  lib/acc/AccFailB2.lean — T46 shared library, P vs NP cell 5' (round 1359, depth-d failure count for the second
  count bit). failDZ_b2 and failDT_b2 are AccFailDZ.failDZ and AccFailDT.failDT with the target OR_n replaced by the
  second count bit b2v (AccSepLB2) and AccReachN.sepLXR replaced by AccSepLB2.sepLXR_b2: the linear bound
  |P| <= 10 F becomes |P| < (28 F + 11)(10 F + 1), and |X| <= 10 F + |X ∩ E| becomes
  |X| < (28 F + 11)(10 F + 1) + |X ∩ E|.
    shift, failDZ_b2, failDT_b2
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFailDT
import lib.acc.AccSepLB2
namespace LibAccFailB2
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
open LibAccDep3Fail (orR orR_intro bad_two ns_of and_t cX_split)
open LibAccLayAff (SLay lays cnt0)
open LibAccSepL (FB)
open LibAccReachN (RN)
open LibAccFailD (rnext rn_mono)
open LibAccFailDB (or_ff)
open LibAccFailDZ (ZLay zl mkLZ ZOK lays_mkLZ rn_mkLZ)
open LibAccFailDT (TLay tl tc mkZ B0 Z0 Q1 Et EZ zl_mkZ band_lt zok_mkZ)
open LibAccSepLB2 (b2v sepLXR_b2)

theorem shift (a c Q : Nat) (h : a + 1 ≤ Q) : a + c + 1 ≤ Q + c := by
  have h2 := Nat.add_le_add_right h c
  rw [show a + c + 1 = a + 1 + c by lib_nat]
  exact h2

/-- **Failure count with big and excluded gates, second count bit.** -/
theorem failDZ_b2 (n r : Nat) (ab hb : Nat → Nat → Nat) (B0 Z0 : Nat → Bool) (L : List ZLay) (T : Nat → Bool)
    (P : Nat → Bool)
    (hz0 : ∀ t j, j < n → Z0 t = true → Ns ab t j = true → P j = false)
    (hZ : ZOK P n L (fun t j => !(B0 t || Z0 t) && Ns ab t j))
    (hc : ∀ x, T (md 6 (gsum (up (zl L) (fun t => bv n ab hb t x)) r)) = b2v x n) :
    cX P n + 1 ≤ (28 * FB r ((((cntS P n), (fun t i => ab t (selF P n i)), hb), fun t => B0 t || bad (Ns ab t) P n) ::
      mkLZ P n L (fun t j => !(B0 t || Z0 t) && Ns ab t j)) + 11) *
      (10 * FB r ((((cntS P n), (fun t i => ab t (selF P n i)), hb), fun t => B0 t || bad (Ns ab t) P n) ::
      mkLZ P n L (fun t j => !(B0 t || Z0 t) && Ns ab t j)) + 1) := by
  show gsum (fun j => LibAccHashCnt.ind (P j)) n + 1 ≤ _
  rw [← cntS_eq P n]
  match Nat.lt_or_ge (cntS P n) ((28 * FB r ((((cntS P n), (fun t i => ab t (selF P n i)), hb),
      fun t => B0 t || bad (Ns ab t) P n) :: mkLZ P n L (fun t j => !(B0 t || Z0 t) && Ns ab t j)) + 11) *
      (10 * FB r ((((cntS P n), (fun t i => ab t (selF P n i)), hb),
      fun t => B0 t || bad (Ns ab t) P n) :: mkLZ P n L (fun t j => !(B0 t || Z0 t) && Ns ab t j)) + 1)) with
  | .inl l => exact l
  | .inr g =>
    exfalso
    refine sepLXR_b2 n r ab hb (fun t => B0 t || bad (Ns ab t) P n)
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

/-- **Failure count at any depth with thresholds, second count bit.** -/
theorem failDT_b2 (n r lo0 hi0 : Nat) (ab hb : Nat → Nat → Nat) (L : List TLay) (T : Nat → Bool) (X : Nat → Bool)
    (hc : ∀ x, T (md 6 (gsum (up (tl L) (fun t => bv n ab hb t x)) r)) = b2v x n) :
    cX X n + 1 ≤ (28 * FB r ((((cntS (fun j => X j && !(Et n r lo0 hi0 ab L j)) n),
        (fun t i => ab t (selF (fun j => X j && !(Et n r lo0 hi0 ab L j)) n i)), hb),
        fun t => B0 n hi0 ab t || bad (Ns ab t) (fun j => X j && !(Et n r lo0 hi0 ab L j)) n) ::
      mkLZ (fun j => X j && !(Et n r lo0 hi0 ab L j)) n (mkZ n r L (Q1 n (tc r L) lo0 hi0 ab))
        (Q1 n (tc r L) lo0 hi0 ab)) + 11) *
      (10 * FB r ((((cntS (fun j => X j && !(Et n r lo0 hi0 ab L j)) n),
        (fun t i => ab t (selF (fun j => X j && !(Et n r lo0 hi0 ab L j)) n i)), hb),
        fun t => B0 n hi0 ab t || bad (Ns ab t) (fun j => X j && !(Et n r lo0 hi0 ab L j)) n) ::
      mkLZ (fun j => X j && !(Et n r lo0 hi0 ab L j)) n (mkZ n r L (Q1 n (tc r L) lo0 hi0 ab))
        (Q1 n (tc r L) lo0 hi0 ab)) + 1) +
      cX (fun j => Et n r lo0 hi0 ab L j && X j) n := by
  rw [cX_split X (Et n r lo0 hi0 ab L) n]
  refine shift _ _ _ ?_
  have pf : ∀ j, Et n r lo0 hi0 ab L j = true → (X j && !(Et n r lo0 hi0 ab L j)) = false := by
    intro j e; rw [e]; cases X j <;> rfl
  refine failDZ_b2 n r ab hb (B0 n hi0 ab) (Z0 n (tc r L) lo0 hi0 ab) (mkZ n r L (Q1 n (tc r L) lo0 hi0 ab)) T _
    (fun t j _ hz hn => pf j ?_) (zok_mkZ _ n r L _ (fun j _ e => pf j ?_)) ?_
  · show (orR _ (tc r L) || _) = true
    rw [orR_intro _ (tc r L) t (band_lt _ _ _ _ _ t hz) (by rw [hz, hn]; rfl)]; rfl
  · show (orR _ (tc r L) || EZ n r L _ j) = true
    rw [e]; cases orR (fun t => Z0 n (tc r L) lo0 hi0 ab t && Ns ab t j) (tc r L) <;> rfl
  · intro x; rw [zl_mkZ]; exact hc x

end LibAccFailB2

#print axioms LibAccFailB2.shift
#print axioms LibAccFailB2.failDZ_b2
#print axioms LibAccFailB2.failDT_b2
