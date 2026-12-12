/-
  ym/TMCoverTB8 — T45, G6/G15: quantitative version of TMCoverT8.cover_listT8 (final cone Cone(2⁻⁸)): if every model of the list uses at most B − 1
  rescaling steps (lenOK), the flow is in Cone(1/16) after at most B Migdal steps. Lean 4 core only, no axioms.
-/
import ym.TMCoverT8
import ym.TMCoverTB

namespace TMCoverTB8

open YMChain SU2Char TMZ TMOpsZ TMChain TMCert TMCertT TMCertQ TMCertT8 TMCover TMCoverT TMCoverT8 TMCoverTB MigdalCone LinkIntegral

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)
variable (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)

include h1 h10 in
/-- **Quantitative cover:** if every model has at most B − 1 rescaling steps, the flow is in the cone after ≤ B steps. -/
theorem cover_listT8B (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h) (S D L Kk p B : Nat) (hS : 1 ≤ S) (t ε : R)
    (hε : K.mul (cN K S) ε = cN K p) (Kk2 : Nat)
    (hlo : ∀ n, O.le (SU2CharExp.cS K O F t n (Kk + 1)) (SU2CharExp.cS K O F t n (Kk2 + 1)))
    (hup : ∀ n, O.le (SU2CharExp.cS K O F t n (Kk2 + 1)) (K.add (SU2CharExp.cS K O F t n (Kk + 1)) ε)) :
    ∀ (ms : List Model) (m : Model), allCP8 S D L Kk p (m :: ms) = true → contig (m :: ms) = true →
    lenOK B (m :: ms) = true →
    O.le (cN K m.1) (K.add (K.mul (cN K S) t) (cN K m.2.1)) → O.le (K.mul (cN K S) t) (cN K (lastHi m ms)) →
    ∃ k, k ≤ B ∧ ∀ j, ConeBound.Bd K O (pwR K h 8) 0 (K.one :: mkIt K O F L (WilsonCone.wl K O F t Kk2 (L + 1)).tail (k + j)) := by
  intro ms
  induction ms with
  | nil =>
    intro m hc _ hl hlo' hhi
    have ⟨c1, r1⟩ := band _ _ hc
    have ⟨c2, _⟩ := band _ _ r1
    have hhi' : O.le (K.mul (cN K S) t) (K.add (cN K m.1) (cN K m.2.1)) := by rw [← cN_add]; exact hhi
    exact ⟨_, Nat.le_of_ble_eq_true (band _ _ hl).1, cert_modelT8 K O F h1 h10 h hh h0 S D L Kk m.1 m.2.1 hS
      (Nat.le_of_ble_eq_true c2) p m.2.2 c1 t ε hε Kk2 hlo hup hlo' hhi'⟩
  | cons m' ms ih =>
    intro m hc hg hl hlo' hhi
    have ⟨c1, r1⟩ := band _ _ hc
    have ⟨c2, c3⟩ := band _ _ r1
    have ⟨g1, g2⟩ := band _ _ hg
    have ⟨l1, l2⟩ := band _ _ hl
    have eq : m.1 + m.2.1 + m'.2.1 = m'.1 := Nat.eq_of_beq_eq_true g1
    cases O.le_total (K.mul (cN K S) t) (K.add (cN K m.1) (cN K m.2.1)) with
    | inl hle => exact ⟨_, Nat.le_of_ble_eq_true l1, cert_modelT8 K O F h1 h10 h hh h0 S D L Kk m.1 m.2.1 hS
        (Nat.le_of_ble_eq_true c2) p m.2.2 c1 t ε hε Kk2 hlo hup hlo' hle⟩
    | inr hge =>
      apply ih m' c3 g2 l2 _ hhi
      rw [← eq, cN_add, cN_add]
      have := O.add_le_add _ _ _ _ hge (O.le_refl (cN K m'.2.1))
      exact this


end TMCoverTB8

#print axioms TMCoverTB8.cover_listT8B
