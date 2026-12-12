/-
  ym/CertWilsonT8 — T45, G15: CertWilsonT.certified_intervalT with the Cone(2⁻⁸) final check (CertSoundQ, q = 8):
  the flow is in Cone(2⁻⁸) and stays there (MigdalCone.mk_forever). Lean 4 core only, no axioms.
-/
import ym.CertWilsonT
import ym.CertSoundQ

namespace CertWilsonT8

open YMChain LinkIntegral SU2Haar SU2Char SU2CharExp CertSound CertWilson CertWilsonT

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

/-- **Certified for every t in an interval and every truncation Kk' within the tail bound.** -/
theorem certified_intervalT8 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (h : R) (hh : K.add h h = K.one)
    (h0 : O.le K.zero h) (t t1 t2 ε : R) (ht10 : O.le K.zero t1) (h1t : O.le t1 t) (ht2 : O.le t t2)
    (a1 b1 a2 b2 Kk D Tn ML : Nat) (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hD : 1 ≤ D) (hTn : 1 ≤ Tn)
    (e1 : K.mul t1 (cN K b1) = cN K a1) (e2 : K.mul t2 (cN K b2) = cN K a2) (hε : K.mul ε (cN K Tn) = K.one)
    (la ua : List Nat) (ss : List StepT)
    (hQn : Nat.ble 1 (Wn a1 b1 0 (Kk + 1)) = true) (hS : checkStartIT a1 b1 a2 b2 Kk D Tn 1 la ua = true)
    (hC : CertSoundQ.checkChainTQ 8 D ML la ua ss = true) (Kk2 : Nat)
    (hlo : ∀ n, O.le (cS K O F t n (Kk + 1)) (cS K O F t n (Kk2 + 1)))
    (hup : ∀ n, O.le (cS K O F t n (Kk2 + 1)) (K.add (cS K O F t n (Kk + 1)) ε)) :
    ∀ j, ConeBound.Bd K O (pwR K h 8) 0
      (K.one :: MigdalCone.mkIt K O F ML (WilsonCone.wl K O F t Kk2 (la.length + 1)).tail (ss.length + j)) := by
  have sb := CertWilsonT.start_bracketIT K O F h1 h10 t t1 t2 ε ht10 h1t ht2 a1 b1 a2 b2 Kk D Tn (Kk2 + 1) hb1 hb2 hTn e1 e2
    (Nat.le_of_ble_eq_true hQn) hε hlo hup 1 la ua hS
  have hd : (WilsonCone.wl K O F t Kk2 (la.length + 1)).tail
      = MigdalCone.lmap (fun n => K.mul (cS K O F t n (Kk2 + 1)) (F.inv (cS K O F t 0 (Kk2 + 1)))) 1 la.length := rfl
  have cs := CertSoundQ.chain_soundTQ K O F 8 h1 h10 h hh h0 D ML hD ss _ la ua sb hC
  intro j
  rw [mkIt_add, hd]
  exact MigdalCone.mk_forever K O F h1 h10 h hh h0 _ cs ML j

end CertWilsonT8

#print axioms CertWilsonT8.certified_intervalT8
