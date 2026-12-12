/-
  ym/TMCoverT8 — T45, G15: TMCoverT with the Cone(2⁻⁸) final check (TMCertT8). From TMCoverT: TMCover for padded start values: a contiguous list of accepted padded models
  covers its interval for every truncation Kk' within the tail bound ε (S·ε = p). Lean 4 core only, no axioms.
-/
import ym.TMCoverT
import ym.TMCertT8

namespace TMCoverT8

open YMChain SU2Char TMZ TMOpsZ TMChain TMCert TMCertT TMCertQ TMCertT8 TMCover TMCoverT MigdalCone LinkIntegral

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

def allCP8 (S D L Kk p : Nat) : List Model → Bool
  | [] => true
  | m :: ms => modelCP8 S D L Kk m.1 m.2.1 p m.2.2 && (Nat.ble 1 m.2.1 && allCP8 S D L Kk p ms)

theorem allCP8_app (S D L Kk p : Nat) : ∀ x y : List Model, allCP8 S D L Kk p (x ++ y) = (allCP8 S D L Kk p x && allCP8 S D L Kk p y)
  | [], _ => rfl
  | m :: x, y => by
    show (modelCP8 S D L Kk m.1 m.2.1 p m.2.2 && (Nat.ble 1 m.2.1 && allCP8 S D L Kk p (x ++ y))) = _
    rw [allCP8_app S D L Kk p x y]
    show _ = ((modelCP8 S D L Kk m.1 m.2.1 p m.2.2 && (Nat.ble 1 m.2.1 && allCP8 S D L Kk p x)) && allCP8 S D L Kk p y)
    rw [band_assoc, band_assoc]

theorem chainCQ_step (S D L : Nat) (Vs Vs' : List TM) (g : TM) (gs : List TM) (h : stepOK S D L Vs g Vs' = true)
    (h' : chainCQ 8 S D L Vs' gs = true) : chainCQ 8 S D L Vs (g :: gs) = true := by
  have ⟨c1, r1⟩ := band _ _ h
  have ⟨c2, r2⟩ := band _ _ r1
  have ⟨c3, r3⟩ := band _ _ r2
  have ⟨c4, c5⟩ := band _ _ r3
  have e : (mulMap S D g (WmT S D L Vs).2).2 = Vs' := of_decide_eq_true c5
  show ((WmT S D L Vs).1 && (headsC S D L Vs && (posT g && ((mulMap S D g (WmT S D L Vs).2).1
    && chainCQ 8 S D L (mulMap S D g (WmT S D L Vs).2).2 gs)))) = true
  rw [c1, c2, c3, c4, e, h']; rfl

theorem modelCP8_of (S D L Kk T0 H p : Nat) (V0 gs : List TM) (h : startOKP S D L Kk T0 H p V0 = true)
    (h' : chainCQ 8 S D L V0 gs = true) : modelCP8 S D L Kk T0 H p gs = true := by
  have ⟨c1, r1⟩ := band _ _ h
  have ⟨c2, c3⟩ := band _ _ r1
  have e : (startTP S D Kk (L + 1) (tT T0 H) p).2 = V0 := of_decide_eq_true c3
  show ((startTP S D Kk (L + 1) (tT T0 H) p).1 && (posT (padT (cST S D (tT T0 H) 0 (Kk + 1)).2 p)
    && chainCQ 8 S D L (startTP S D Kk (L + 1) (tT T0 H) p).2 gs)) = true
  rw [c1, c2, e, h']; rfl

theorem allCP8_one (S D L Kk p : Nat) (m : Model) (h : modelCP8 S D L Kk m.1 m.2.1 p m.2.2 = true)
    (hH : Nat.ble 1 m.2.1 = true) : allCP8 S D L Kk p [m] = true := by
  show (modelCP8 S D L Kk m.1 m.2.1 p m.2.2 && (Nat.ble 1 m.2.1 && true)) = true
  rw [h, hH]; rfl

variable (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)

include h1 h10 in
/-- **A contiguous list of accepted padded models covers its interval, for every truncation within the tail.** -/
theorem cover_listT8 (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h) (S D L Kk p : Nat) (hS : 1 ≤ S) (t ε : R)
    (hε : K.mul (cN K S) ε = cN K p) (Kk2 : Nat)
    (hlo : ∀ n, O.le (SU2CharExp.cS K O F t n (Kk + 1)) (SU2CharExp.cS K O F t n (Kk2 + 1)))
    (hup : ∀ n, O.le (SU2CharExp.cS K O F t n (Kk2 + 1)) (K.add (SU2CharExp.cS K O F t n (Kk + 1)) ε)) :
    ∀ (ms : List Model) (m : Model), allCP8 S D L Kk p (m :: ms) = true → contig (m :: ms) = true →
    O.le (cN K m.1) (K.add (K.mul (cN K S) t) (cN K m.2.1)) → O.le (K.mul (cN K S) t) (cN K (lastHi m ms)) →
    ∃ k, ∀ j, ConeBound.Bd K O (pwR K h 8) 0 (K.one :: mkIt K O F L (WilsonCone.wl K O F t Kk2 (L + 1)).tail (k + j)) := by
  intro ms
  induction ms with
  | nil =>
    intro m hc _ hlo' hhi
    have ⟨c1, r1⟩ := band _ _ hc
    have ⟨c2, _⟩ := band _ _ r1
    have hhi' : O.le (K.mul (cN K S) t) (K.add (cN K m.1) (cN K m.2.1)) := by rw [← cN_add]; exact hhi
    exact ⟨_, cert_modelT8 K O F h1 h10 h hh h0 S D L Kk m.1 m.2.1 hS (Nat.le_of_ble_eq_true c2) p m.2.2 c1 t ε hε Kk2
      hlo hup hlo' hhi'⟩
  | cons m' ms ih =>
    intro m hc hg hlo' hhi
    have ⟨c1, r1⟩ := band _ _ hc
    have ⟨c2, c3⟩ := band _ _ r1
    have ⟨g1, g2⟩ := band _ _ hg
    have eq : m.1 + m.2.1 + m'.2.1 = m'.1 := Nat.eq_of_beq_eq_true g1
    cases O.le_total (K.mul (cN K S) t) (K.add (cN K m.1) (cN K m.2.1)) with
    | inl hle => exact ⟨_, cert_modelT8 K O F h1 h10 h hh h0 S D L Kk m.1 m.2.1 hS (Nat.le_of_ble_eq_true c2) p m.2.2 c1 t ε
        hε Kk2 hlo hup hlo' hle⟩
    | inr hge =>
      apply ih m' c3 g2 _ hhi
      rw [← eq, cN_add, cN_add]
      have := O.add_le_add _ _ _ _ hge (O.le_refl (cN K m'.2.1))
      exact this

end TMCoverT8

#print axioms TMCoverT8.cover_listT8
#print axioms TMCoverT8.modelCP8_of
#print axioms TMCoverT8.chainCQ_step
