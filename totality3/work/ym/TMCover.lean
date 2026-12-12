/-
  ym/TMCover — T45, B1q middle range, Taylor-model route step 6: covering an interval of couplings by a list of models.

  A model is (T₀, H, gs): the certificate for S t ∈ [T₀ − H, T₀ + H]. allC checks every model (TMCert.modelC), contig checks
  that consecutive intervals touch (T₀ + H + H' = T₀'), and cover_list gives: for every t with
  T₀(first) ≤ S t + H(first) and S t ≤ T₀(last) + H(last), the Migdal flow from the Wilson weight at β = 2t enters
  Cone(1/16) after finitely many steps and stays there. allC_app lets the kernel check the list in independent pieces.
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.TMCert

namespace TMCover

open YMChain SU2Char TMZ TMOpsZ TMChain TMCert MigdalCone LinkIntegral

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

abbrev Model := Nat × Nat × List TM

def allC (S D L Kk : Nat) : List Model → Bool
  | [] => true
  | m :: ms => modelC S D L Kk m.1 m.2.1 m.2.2 && (Nat.ble 1 m.2.1 && allC S D L Kk ms)

theorem band_assoc (a b c : Bool) : ((a && b) && c) = (a && (b && c)) := by cases a <;> cases b <;> cases c <;> rfl

theorem allC_app (S D L Kk : Nat) : ∀ x y : List Model, allC S D L Kk (x ++ y) = (allC S D L Kk x && allC S D L Kk y)
  | [], _ => rfl
  | m :: x, y => by
    show (modelC S D L Kk m.1 m.2.1 m.2.2 && (Nat.ble 1 m.2.1 && allC S D L Kk (x ++ y))) = _
    rw [allC_app S D L Kk x y]
    show _ = ((modelC S D L Kk m.1 m.2.1 m.2.2 && (Nat.ble 1 m.2.1 && allC S D L Kk x)) && allC S D L Kk y)
    rw [band_assoc, band_assoc]

def contig : List Model → Bool
  | [] => true
  | [_] => true
  | a :: b :: ms => Nat.beq (a.1 + a.2.1 + b.2.1) b.1 && contig (b :: ms)

def lastHi : Model → List Model → Nat
  | m, [] => m.1 + m.2.1
  | _, m' :: ms => lastHi m' ms

/-! ### staged certificates: intermediate vectors as data, one kernel check per step -/

def stepOK (S D L : Nat) (Vs : List TM) (g : TM) (Vs' : List TM) : Bool :=
  (WmT S D L Vs).1 && (headsC S D L Vs && (posT g && ((mulMap S D g (WmT S D L Vs).2).1
    && decide ((mulMap S D g (WmT S D L Vs).2).2 = Vs'))))

theorem chainC_step (S D L : Nat) (Vs Vs' : List TM) (g : TM) (gs : List TM) (h : stepOK S D L Vs g Vs' = true)
    (h' : chainC S D L Vs' gs = true) : chainC S D L Vs (g :: gs) = true := by
  have ⟨c1, r1⟩ := band _ _ h
  have ⟨c2, r2⟩ := band _ _ r1
  have ⟨c3, r3⟩ := band _ _ r2
  have ⟨c4, c5⟩ := band _ _ r3
  have e : (mulMap S D g (WmT S D L Vs).2).2 = Vs' := of_decide_eq_true c5
  show ((WmT S D L Vs).1 && (headsC S D L Vs && (posT g && ((mulMap S D g (WmT S D L Vs).2).1
    && chainC S D L (mulMap S D g (WmT S D L Vs).2).2 gs)))) = true
  rw [c1, c2, c3, c4, e, h']; rfl

def startOK (S D L Kk T0 H : Nat) (V0 : List TM) : Bool :=
  (startT S D Kk (L + 1) (tT T0 H)).1 && (posT (cST S D (tT T0 H) 0 (Kk + 1)).2
    && decide ((startT S D Kk (L + 1) (tT T0 H)).2 = V0))

theorem modelC_of (S D L Kk T0 H : Nat) (V0 gs : List TM) (h : startOK S D L Kk T0 H V0 = true)
    (h' : chainC S D L V0 gs = true) : modelC S D L Kk T0 H gs = true := by
  have ⟨c1, r1⟩ := band _ _ h
  have ⟨c2, c3⟩ := band _ _ r1
  have e : (startT S D Kk (L + 1) (tT T0 H)).2 = V0 := of_decide_eq_true c3
  show ((startT S D Kk (L + 1) (tT T0 H)).1 && (posT (cST S D (tT T0 H) 0 (Kk + 1)).2
    && chainC S D L (startT S D Kk (L + 1) (tT T0 H)).2 gs)) = true
  rw [c1, c2, e, h']; rfl

theorem allC_one (S D L Kk : Nat) (m : Model) (h : modelC S D L Kk m.1 m.2.1 m.2.2 = true) (hH : Nat.ble 1 m.2.1 = true) :
    allC S D L Kk [m] = true := by
  show (modelC S D L Kk m.1 m.2.1 m.2.2 && (Nat.ble 1 m.2.1 && true)) = true
  rw [h, hH]; rfl

variable (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)

include h1 h10 in
/-- **A contiguous list of accepted models covers its whole interval.** -/
theorem cover_list (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h) (S D L Kk : Nat) (hS : 1 ≤ S) (t : R) :
    ∀ (ms : List Model) (m : Model), allC S D L Kk (m :: ms) = true → contig (m :: ms) = true →
    O.le (cN K m.1) (K.add (K.mul (cN K S) t) (cN K m.2.1)) → O.le (K.mul (cN K S) t) (cN K (lastHi m ms)) →
    ∃ k, ∀ j, ConeBound.Bd K O (pwR K h 4) 0 (K.one :: mkIt K O F L (WilsonCone.wl K O F t Kk (L + 1)).tail (k + j)) := by
  intro ms
  induction ms with
  | nil =>
    intro m hc _ hlo hhi
    have ⟨c1, r1⟩ := band _ _ hc
    have ⟨c2, _⟩ := band _ _ r1
    have hhi' : O.le (K.mul (cN K S) t) (K.add (cN K m.1) (cN K m.2.1)) := by rw [← cN_add]; exact hhi
    exact ⟨_, cert_model K O F h1 h10 h hh h0 S D L Kk m.1 m.2.1 hS (Nat.le_of_ble_eq_true c2) m.2.2 c1 t hlo hhi'⟩
  | cons m' ms ih =>
    intro m hc hg hlo hhi
    have ⟨c1, r1⟩ := band _ _ hc
    have ⟨c2, c3⟩ := band _ _ r1
    have ⟨g1, g2⟩ := band _ _ hg
    have eq : m.1 + m.2.1 + m'.2.1 = m'.1 := Nat.eq_of_beq_eq_true g1
    cases O.le_total (K.mul (cN K S) t) (K.add (cN K m.1) (cN K m.2.1)) with
    | inl hle => exact ⟨_, cert_model K O F h1 h10 h hh h0 S D L Kk m.1 m.2.1 hS (Nat.le_of_ble_eq_true c2) m.2.2 c1 t hlo hle⟩
    | inr hge =>
      apply ih m' c3 g2 _ hhi
      rw [← eq, cN_add, cN_add]
      have := O.add_le_add _ _ _ _ hge (O.le_refl (cN K m'.2.1))
      exact this

end TMCover

#print axioms TMCover.cover_list
#print axioms TMCover.chainC_step
#print axioms TMCover.modelC_of
