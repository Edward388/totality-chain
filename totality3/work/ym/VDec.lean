/-
  ym/VDec — T45, G56e-4b5f (a): the one-step M-decrease of w_M·A(M) for A(M) = M²α + β (w_{M+1}/w_M = Z^{2M+1}).
    geoH    1 − Z^{2M+1} = (1 − Z)·H(M),  H(M) = Σ_{i≤2M} Z^i
    H_ge    (2M+1)·Z^M ≤ H(M)            (AM–GM pairs, 0 ≤ Z ≤ 1)
    dec     0 ≤ a, (α ≤ 0 or Z^{M+1}α ≤ (1 − Z)a)  ⇒  Z^{2M+1}·(a + (2M+1)α) ≤ a
  (a = A(M), A(M+1) = a + (2M+1)α).  Lean 4 core only, no axioms.
-/
import ym.VFour
import ym.TeleAM

namespace VDec

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def H (Z : R) : Nat → R
  | 0 => K.one
  | M + 1 => K.add (K.add K.one (K.mul Z (H Z M))) (pwR K Z (2 * M + 2))

theorem geoH (Z : R) : ∀ M, K.add K.one (K.neg (pwR K Z (2 * M + 1))) = K.mul (K.add K.one (K.neg Z)) (H K Z M)
  | 0 => by
    show K.add K.one (K.neg (K.mul K.one Z)) = K.mul (K.add K.one (K.neg Z)) K.one
    lib_ring
  | M + 1 => by
    have ih := geoH Z M
    have e1 : pwR K Z (2 * (M + 1) + 1) = K.mul (K.mul (pwR K Z (2 * M + 1)) Z) Z := by
      rw [show 2 * (M + 1) + 1 = 2 * M + 1 + 1 + 1 by lib_nat]; rfl
    have e2 : pwR K Z (2 * M + 2) = K.mul (pwR K Z (2 * M + 1)) Z := by
      rw [show 2 * M + 2 = 2 * M + 1 + 1 by lib_nat]; rfl
    show K.add K.one (K.neg (pwR K Z (2 * (M + 1) + 1)))
      = K.mul (K.add K.one (K.neg Z)) (K.add (K.add K.one (K.mul Z (H K Z M))) (pwR K Z (2 * M + 2)))
    rw [e1, e2]
    generalize pwR K Z (2 * M + 1) = P at ih ⊢
    generalize H K Z M = h at ih ⊢
    have : K.mul (K.add K.one (K.neg Z)) (K.add (K.add K.one (K.mul Z h)) (K.mul P Z))
        = K.add (K.add (K.add K.one (K.neg Z)) (K.mul Z (K.mul (K.add K.one (K.neg Z)) h))) (K.mul (K.add K.one (K.neg Z)) (K.mul P Z)) := by
      lib_ring
    rw [this, ← ih]
    lib_ring

theorem H_ge (h1 : O.le K.zero K.one) (Z : R) (hZ0 : O.le K.zero Z) :
    ∀ M, O.le (K.mul (cN K (2 * M + 1)) (pwR K Z M)) (H K Z M)
  | 0 => by
    show O.le (K.mul (cN K (2 * 0 + 1)) K.one) K.one
    rw [show 2 * 0 + 1 = 1 from rfl]
    exact N0Close.le_eq K O _ _ (by unfold SU2Char.cN; ring_z)
  | M + 1 => by
    have ih := H_ge h1 Z hZ0 M
    have a := O.mul_le_mul_right _ _ _ ih hZ0
    have e3 : pwR K Z (M + 1) = K.mul (pwR K Z M) Z := rfl
    have a' : O.le (K.mul (cN K (2 * M + 1)) (pwR K Z (M + 1))) (K.mul (H K Z M) Z) :=
      O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by rw [e3]; lib_ring)) a
    have sq := TeleAM.sq_nn K O K.one (pwR K Z (M + 1))
    have t := O.add_le_add _ _ _ _ a' sq
    have t2 := O.add_le_add _ _ _ _ t (O.le_refl (K.mul (cN K 2) (pwR K Z (M + 1))))
    have e : pwR K Z (2 * M + 2) = K.mul (pwR K Z (M + 1)) (pwR K Z (M + 1)) := by
      rw [show 2 * M + 2 = (M + 1) + (M + 1) by lib_nat, GKS.pwR_add]
    show O.le (K.mul (cN K (2 * (M + 1) + 1)) (pwR K Z (M + 1)))
      (K.add (K.add K.one (K.mul Z (H K Z M))) (pwR K Z (2 * M + 2)))
    rw [e, show 2 * (M + 1) + 1 = 2 * M + 1 + 2 by lib_nat, SU2Char.cN_add]
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ t2 (N0Close.le_eq K O _ _ ?_))
    · lib_ring
    · generalize H K Z M = h
      generalize pwR K Z (M + 1) = P
      unfold SU2Char.cN
      ring_z

theorem dec (h1 : O.le K.zero K.one) (Z : R) (hZ0 : O.le K.zero Z) (hZ1 : O.le Z K.one) (M : Nat) (a α : R)
    (ha : O.le K.zero a)
    (hc : O.le α K.zero ∨ O.le (K.mul (pwR K Z (M + 1)) α) (K.mul (K.add K.one (K.neg Z)) a)) :
    O.le (K.mul (pwR K Z (2 * M + 1)) (K.add a (K.mul (cN K (2 * M + 1)) α))) a := by
  have pz : O.le K.zero (pwR K Z (2 * M + 1)) := NegBin.pw_nn K O Z hZ0 h1 _
  have p1 : O.le (pwR K Z (2 * M + 1)) K.one := ConeBound.pw_anti K O h1 Z hZ0 hZ1 (2 * M + 1) 0 (Nat.zero_le _)
  have cn := BDom.cnn K O h1 (2 * M + 1)
  cases hc with
  | inl hα =>
    have m1 := O.mul_le_mul_right _ _ _ hα cn
    have nα : O.le (K.mul (cN K (2 * M + 1)) α) K.zero :=
      O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring)) (O.le_trans _ _ _ m1 (N0Close.le_eq K O _ _ (by lib_ring)))
    have ale : O.le (K.add a (K.mul (cN K (2 * M + 1)) α)) a :=
      O.le_trans _ _ _ (O.add_le_add _ _ _ _ (O.le_refl a) nα) (N0Close.le_eq K O _ _ (by lib_ring))
    cases O.le_total K.zero (K.add a (K.mul (cN K (2 * M + 1)) α)) with
    | inl hp =>
      have m := O.mul_le_mul_right _ _ _ p1 hp
      exact O.le_trans _ _ _ m (O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring)) ale)
    | inr hn =>
      have m := O.mul_le_mul_right _ _ _ hn pz
      exact O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring)) (O.le_trans _ _ _ m (O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring)) ha))
  | inr hb =>
    have g := geoH K Z M
    have hg := H_ge K O h1 Z hZ0 M
    have u0 : O.le K.zero (K.mul (K.add K.one (K.neg Z)) a) := O.mul_nonneg _ _ (AltSum.le_sub K O _ _ hZ1) ha
    have nz : O.le K.zero (K.mul (cN K (2 * M + 1)) (pwR K Z M)) := O.mul_nonneg _ _ cn (NegBin.pw_nn K O Z hZ0 h1 M)
    have k1 := O.mul_le_mul_right _ _ _ hg u0
    have k2 := O.mul_le_mul_right _ _ _ hb nz
    have k := O.le_trans _ _ _ k2 (O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring)) k1)
    have s := O.add_le_add _ _ _ _ (O.le_refl (K.mul (pwR K Z (2 * M + 1)) a)) k
    have eZ : pwR K Z (2 * M + 1) = K.mul (pwR K Z M) (pwR K Z (M + 1)) := by
      rw [show 2 * M + 1 = M + (M + 1) by lib_nat, GKS.pwR_add]
    have g' : K.mul (H K Z M) (K.mul (K.add K.one (K.neg Z)) a)
        = K.mul (K.add K.one (K.neg (pwR K Z (2 * M + 1)))) a := by
      rw [g]; lib_ring
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s (N0Close.le_eq K O _ _ ?_))
    · rw [eZ]; lib_ring
    · rw [g']; lib_ring

end VDec

#print axioms VDec.geoH
#print axioms VDec.H_ge
#print axioms VDec.dec
