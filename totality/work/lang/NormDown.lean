/-
  lang/NormDown — iterated norms down a tower (LGL P2d-0, T4, good shift). A norm-down for a ring map
  φ : S → T is a map nrm : T → S with
      nrm x · v = 1 ⇒ x a unit,   x a unit ⇒ nrm x a unit,
      for every list P over T a list P' over S with nrm(P(φ s)) = P'(s) for all s ∈ S,   nrm 0 = 0.
  The identity is one (ndId); norm-downs compose (ndComp); a quotient A = S[y]/(G) with deg G ≥ 1 gives one by
  the Trager norm (ndQuot: lang/NormUnit, lang/EvalSelf); hence the universal splitting ring (fuel n ≤ deg G)
  has one for its structure map (ndSR).
  A ring with a norm-down to a ring with 1 ≠ 0 has 1 ≠ 0 (nd_nontriv).
    ND, ndId, ndComp, map_id_ev, ndQuot, ndSR, nd_nontriv
  Lean 4 core plus lang/EvalSelf, lang/NormUnit, lang/SplitUnit; proofs by hand, no axioms.
-/
import lang.EvalSelf
import lang.NormUnit
import lang.SplitUnit

namespace NormDown

open DetChain
open LibPoly (ev)
open Found.Mot55 (RHom)
open Found.Mot57 (Ext)
open Found.Mot60 (ZTest PolT mk polRing ext_mk)
open PolQuotZ (QT qRing)
open AdjRootZ (iota)
open NormAbs (normA)
open SplitUnit (Unit)
open SplitRing (idH compH SR)
open LinFacM (qm)
open AdjRootZ (theta)

/-- a norm-down for φ : S → T. -/
structure ND {S T : Type} (KS : CRing S) (L : CRing T) (φ : RHom KS L) where
  nrm : T → S
  unit_of : ∀ x v, KS.mul (nrm x) v = KS.one → Unit L x
  of_unit : ∀ x, Unit L x → Unit KS (nrm x)
  poly : ∀ P : List T, Exists fun P' : List S => ∀ s, nrm (ev L P (φ.f s)) = ev KS P' s
  nrm_zero : nrm L.zero = KS.zero

/-- the identity. -/
def ndId {S : Type} (KS : CRing S) : ND KS KS (idH KS) where
  nrm x := x
  unit_of _ v hv := ⟨v, hv⟩
  of_unit _ hx := hx
  poly P := ⟨P, fun _ => rfl⟩
  nrm_zero := rfl

/-- **composition.** -/
def ndComp {S S1 T : Type} {KS : CRing S} {K1 : CRing S1} {L : CRing T} {φ0 : RHom KS K1} {φ1 : RHom K1 L}
    (N0 : ND KS K1 φ0) (N1 : ND K1 L φ1) : ND KS L (compH φ1 φ0) where
  nrm x := N0.nrm (N1.nrm x)
  unit_of x v hv := by
    cases N0.unit_of (N1.nrm x) v hv with
    | intro w hw => exact N1.unit_of x w hw
  of_unit x hx := N0.of_unit (N1.nrm x) (N1.of_unit x hx)
  poly P := by
    cases N1.poly P with
    | intro P1 h1 => cases N0.poly P1 with
      | intro P0 h0 => exact ⟨P0, fun s => by
          show N0.nrm (N1.nrm (ev L P (φ1.f (φ0.f s)))) = ev KS P0 s
          rw [h1, h0]⟩
  nrm_zero := by
    show N0.nrm (N1.nrm L.zero) = KS.zero
    rw [N1.nrm_zero, N0.nrm_zero]

theorem map_id_ev {A : Type} (KA : CRing A) (P : List A) (x : A) : ev KA (P.map (idH KA).f) x = ev KA P x :=
  RootScale.ev_ext KA x _ _ (SplitRing.map_id_ext KA P)

/-- **the Trager norm of a quotient by a monic G of degree ≥ 1.** -/
def ndQuot {S : Type} (K : CRing S) (Z : ZTest K) (h : List S) (m' : Nat) (hm : h.length = m' + 1) :
    ND K (qRing K Z h) (iota K Z h) where
  nrm x := normA (NormZero.quotCS K Z h) x
  unit_of x v hv := NormUnit.unit_of_norm (NormZero.quotCS K Z h) m' hm x v hv
  of_unit x hx := by
    cases hx with
    | intro u hu => exact ⟨_, NormUnit.norm_unit (NormZero.quotCS K Z h)
        (fun i j hj => NormZero.quotCS_pw K Z h i j hj) x u hu⟩
  poly P := ⟨(normA (PolCoord.polCS K Z h (QuotZT.qTestZ K Z h)) (mk (qRing K Z h) (QuotZT.qTestZ K Z h) P)).1,
    fun s => by
      have e := EvalSelf.norm_self K Z h (QuotZT.qTestZ K Z h) s (mk (qRing K Z h) (QuotZT.qTestZ K Z h) P)
      have e1 : (EvalSelf.evS K Z h (QuotZT.qTestZ K Z h) s).f (mk (qRing K Z h) (QuotZT.qTestZ K Z h) P)
          = ev (qRing K Z h) P ((iota K Z h).f s) :=
        (FactorRoot.EV_mk (qRing K Z h) (qRing K Z h) (idH (qRing K Z h)) (QuotZT.qTestZ K Z h)
          ((iota K Z h).f s) P).trans (map_id_ev _ P _)
      rw [e1] at e
      exact e.trans (map_id_ev K _ s)⟩
  nrm_zero := by
    show DetN.det K h.length (MulMat.colsF (NormAbs.Tcol (NormZero.quotCS K Z h) (qRing K Z h).zero) h.length) = K.zero
    rw [hm]
    exact DetN.det_zero_col K (m' + 1) []
      (MulMat.colsF (fun i => NormAbs.Tcol (NormZero.quotCS K Z h) (qRing K Z h).zero (i + 1)) m')
      (NormAbs.Tcol (NormZero.quotCS K Z h) (qRing K Z h).zero 0)
      (congrArg (· + 1) (MulMat.len_colsF m' _))
      (fun r _ => by
        show (NormZero.quotCS K Z h).coord 0 ((qRing K Z h).mul (qRing K Z h).zero (NormAbs.pwA (NormZero.quotCS K Z h) r))
          = K.zero
        rw [zero_mul' (qRing K Z h)]
        exact NormAbs.coord_zero (NormZero.quotCS K Z h) 0)

/-- **the universal splitting ring** (fuel n ≤ deg G) has a norm-down for its structure map. -/
def ndSR : ∀ (n : Nat) (S : Type) (KS : CRing S) (Z : ZTest KS) (h : List S), n ≤ h.length →
    ND KS (SR n S KS Z h).L (SR n S KS Z h).φ
  | 0, _, KS, _, _, _ => ndId KS
  | _ + 1, _, _, _, [], hn => absurd hn (Nat.not_succ_le_zero _)
  | n + 1, _, KS, Z, h0 :: hs, hn =>
    ndComp (ndQuot KS Z (h0 :: hs) hs.length rfl)
      (ndSR n (QT KS Z (h0 :: hs)) (qRing KS Z (h0 :: hs)) (QuotZT.qTestZ KS Z (h0 :: hs))
        (qm (qRing KS Z (h0 :: hs)) (theta KS Z (h0 :: hs)) (hs.map (iota KS Z (h0 :: hs)).f))
        (Nat.le_trans (Nat.le_of_succ_le_succ hn)
          (Nat.le_of_eq ((DetN.len_map' _ hs).symm.trans (LinFacM.len_qm _ _ _).symm))))

/-- **1 ≠ 0 goes up a norm-down.** -/
theorem nd_nontriv {S T : Type} (KS : CRing S) (L : CRing T) (φ : RHom KS L) (N : ND KS L φ)
    (h10 : KS.one = KS.zero → False) : L.one = L.zero → False := fun e => by
  cases N.of_unit L.zero ⟨L.zero, by rw [mul_zero L]; exact e.symm⟩ with
  | intro w hw =>
    rw [N.nrm_zero, zero_mul' KS] at hw
    exact h10 hw.symm

end NormDown

#print axioms NormDown.ndId
#print axioms NormDown.ndComp
#print axioms NormDown.map_id_ev
#print axioms NormDown.ndQuot
#print axioms NormDown.ndSR
#print axioms NormDown.nd_nontriv
