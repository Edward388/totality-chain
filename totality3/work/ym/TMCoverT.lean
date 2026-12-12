/-
  ym/TMCoverT — T45, G2c-2: TMCover for padded start values (TMCertT): a contiguous list of accepted padded models
  covers its interval for every truncation Kk' within the tail bound ε (S·ε = p). Lean 4 core only, no axioms.
-/
import ym.TMCover
import ym.TMCertT

namespace TMCoverT

open YMChain SU2Char TMZ TMOpsZ TMChain TMCert TMCertT TMCover MigdalCone LinkIntegral

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

def allCP (S D L Kk p : Nat) : List Model → Bool
  | [] => true
  | m :: ms => modelCP S D L Kk m.1 m.2.1 p m.2.2 && (Nat.ble 1 m.2.1 && allCP S D L Kk p ms)

theorem allCP_app (S D L Kk p : Nat) : ∀ x y : List Model, allCP S D L Kk p (x ++ y) = (allCP S D L Kk p x && allCP S D L Kk p y)
  | [], _ => rfl
  | m :: x, y => by
    show (modelCP S D L Kk m.1 m.2.1 p m.2.2 && (Nat.ble 1 m.2.1 && allCP S D L Kk p (x ++ y))) = _
    rw [allCP_app S D L Kk p x y]
    show _ = ((modelCP S D L Kk m.1 m.2.1 p m.2.2 && (Nat.ble 1 m.2.1 && allCP S D L Kk p x)) && allCP S D L Kk p y)
    rw [band_assoc, band_assoc]

def startOKP (S D L Kk T0 H p : Nat) (V0 : List TM) : Bool :=
  (startTP S D Kk (L + 1) (tT T0 H) p).1 && (posT (padT (cST S D (tT T0 H) 0 (Kk + 1)).2 p)
    && decide ((startTP S D Kk (L + 1) (tT T0 H) p).2 = V0))

theorem modelCP_of (S D L Kk T0 H p : Nat) (V0 gs : List TM) (h : startOKP S D L Kk T0 H p V0 = true)
    (h' : chainC S D L V0 gs = true) : modelCP S D L Kk T0 H p gs = true := by
  have ⟨c1, r1⟩ := band _ _ h
  have ⟨c2, c3⟩ := band _ _ r1
  have e : (startTP S D Kk (L + 1) (tT T0 H) p).2 = V0 := of_decide_eq_true c3
  show ((startTP S D Kk (L + 1) (tT T0 H) p).1 && (posT (padT (cST S D (tT T0 H) 0 (Kk + 1)).2 p)
    && chainC S D L (startTP S D Kk (L + 1) (tT T0 H) p).2 gs)) = true
  rw [c1, c2, e, h']; rfl

theorem allCP_one (S D L Kk p : Nat) (m : Model) (h : modelCP S D L Kk m.1 m.2.1 p m.2.2 = true)
    (hH : Nat.ble 1 m.2.1 = true) : allCP S D L Kk p [m] = true := by
  show (modelCP S D L Kk m.1 m.2.1 p m.2.2 && (Nat.ble 1 m.2.1 && true)) = true
  rw [h, hH]; rfl

variable (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)

include h1 h10 in
/-- **A contiguous list of accepted padded models covers its interval, for every truncation within the tail.** -/
theorem cover_listT (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h) (S D L Kk p : Nat) (hS : 1 ≤ S) (t ε : R)
    (hε : K.mul (cN K S) ε = cN K p) (Kk2 : Nat)
    (hlo : ∀ n, O.le (SU2CharExp.cS K O F t n (Kk + 1)) (SU2CharExp.cS K O F t n (Kk2 + 1)))
    (hup : ∀ n, O.le (SU2CharExp.cS K O F t n (Kk2 + 1)) (K.add (SU2CharExp.cS K O F t n (Kk + 1)) ε)) :
    ∀ (ms : List Model) (m : Model), allCP S D L Kk p (m :: ms) = true → contig (m :: ms) = true →
    O.le (cN K m.1) (K.add (K.mul (cN K S) t) (cN K m.2.1)) → O.le (K.mul (cN K S) t) (cN K (lastHi m ms)) →
    ∃ k, ∀ j, ConeBound.Bd K O (pwR K h 4) 0 (K.one :: mkIt K O F L (WilsonCone.wl K O F t Kk2 (L + 1)).tail (k + j)) := by
  intro ms
  induction ms with
  | nil =>
    intro m hc _ hlo' hhi
    have ⟨c1, r1⟩ := band _ _ hc
    have ⟨c2, _⟩ := band _ _ r1
    have hhi' : O.le (K.mul (cN K S) t) (K.add (cN K m.1) (cN K m.2.1)) := by rw [← cN_add]; exact hhi
    exact ⟨_, cert_modelT K O F h1 h10 h hh h0 S D L Kk m.1 m.2.1 hS (Nat.le_of_ble_eq_true c2) p m.2.2 c1 t ε hε Kk2
      hlo hup hlo' hhi'⟩
  | cons m' ms ih =>
    intro m hc hg hlo' hhi
    have ⟨c1, r1⟩ := band _ _ hc
    have ⟨c2, c3⟩ := band _ _ r1
    have ⟨g1, g2⟩ := band _ _ hg
    have eq : m.1 + m.2.1 + m'.2.1 = m'.1 := Nat.eq_of_beq_eq_true g1
    cases O.le_total (K.mul (cN K S) t) (K.add (cN K m.1) (cN K m.2.1)) with
    | inl hle => exact ⟨_, cert_modelT K O F h1 h10 h hh h0 S D L Kk m.1 m.2.1 hS (Nat.le_of_ble_eq_true c2) p m.2.2 c1 t ε
        hε Kk2 hlo hup hlo' hle⟩
    | inr hge =>
      apply ih m' c3 g2 _ hhi
      rw [← eq, cN_add, cN_add]
      have := O.add_le_add _ _ _ _ hge (O.le_refl (cN K m'.2.1))
      exact this

end TMCoverT

#print axioms TMCoverT.cover_listT
#print axioms TMCoverT.modelCP_of
