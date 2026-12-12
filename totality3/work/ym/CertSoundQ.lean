/-
  ym/CertSoundQ — T45, G15: the interval-certificate chain with the stronger final cone check u_m 2^{4qm} ≤ (m+1)D,
  giving Cone(2^{-q}) (q = 4 is CertSound.checkCone). Lean 4 core only, no axioms.
-/
import ym.CertSound

namespace CertSoundQ

open YMChain LinkIntegral SU2Haar SU2Char CertSound

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- the cone check: u_m · 2^{16m} ≤ (m+1) · D -/
def checkConeQ (q D : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | m, u :: us => Nat.ble (u * 2 ^ (q * (4 * m))) ((m + 1) * D) && checkConeQ q D (m + 1) us

/-- **Upper brackets passing the cone check put the list in Cone(1/16).** -/
theorem cone_of_checkQ (q : Nat) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (h : R) (hh : K.add h h = K.one)
    (h0 : O.le K.zero h) (D : Nat) (hD : 1 ≤ D) :
    ∀ (m : Nat) (x : List R) (l u : List Nat), Brk K O (cN K D) x l u → checkConeQ q D m u = true →
      ConeBound.Bd K O (pwR K h q) m x
  | _, [], [], [], _, _ => trivial
  | m, y :: x, l :: ls, u :: us, hb, hc => by
    refine ⟨⟨hb.1.1, ?_⟩, cone_of_checkQ q h1 h10 h hh h0 D hD (m + 1) x ls us hb.2 (and_true_r hc)⟩
    have c := Nat.le_of_ble_eq_true (and_true_l hc)
    have Dp := SU2CharExp.pos_of_ge_one K O h1 h10 D hD
    have two_eq : cN K 2 = SU2Strong4D.two K := by
      show K.add K.one (K.add K.one K.zero) = K.add K.one K.one; rw [DetChain.add_zero']
    have g := SU2CharExp.cN_mono K O h1 _ _ c
    rw [SU2CharExp.cN_mul, SU2CharExp.cN_mul, cN_pow, two_eq] at g
    -- y D 2^{16m} ≤ u 2^{16m} ≤ (m+1) D
    have pw0 : O.le K.zero (pwR K (SU2Strong4D.two K) (q * (4 * m))) :=
      AreaLower.pw_nn K O _ (by have := O.add_le_add _ _ _ _ h1 h1; rw [K.zero_add] at this; exact this) h1 _
    have a1 := O.mul_le_mul_right _ _ _ hb.1.2.2 pw0
    have a2 := O.le_trans _ _ _ a1 g
    have e : K.mul (K.mul y (cN K D)) (pwR K (SU2Strong4D.two K) (q * (4 * m)))
        = K.mul (K.mul y (pwR K (SU2Strong4D.two K) (q * (4 * m)))) (cN K D) := by lib_ring
    rw [e] at a2
    have a3 := O.pos_cancel _ _ _ Dp.1 Dp.2 a2
    -- multiply by h^{16m}: y ≤ (m+1) h^{16m}
    have hp := AreaLower.pw_nn K O h h0 h1 (q * (4 * m))
    have a4 := O.mul_le_mul_right _ _ _ a3 hp
    have th : K.mul (SU2Strong4D.two K) h = K.one := by
      show K.mul (K.add K.one K.one) h = K.one; rw [DetChain.right_distrib, K.one_mul, hh]
    have e2 : K.mul (K.mul y (pwR K (SU2Strong4D.two K) (q * (4 * m)))) (pwR K h (q * (4 * m))) = y := by
      rw [K.mul_assoc, ← GKS2.pwR_mul, th, SU2Strong4D.pw_one, K.mul_comm, K.one_mul]
    rw [e2] at a4
    rw [Migdal.pw_pw]
    exact a4
  | _, [], [], _ :: _, h, _ => h.elim
  | _, [], _ :: _, _, h, _ => h.elim
  | _, _ :: _, [], _, h, _ => h.elim
  | _, _ :: _, _ :: _, [], h, _ => h.elim

variable (F : OField.OF K O)

def checkChainTQ (q D L : Nat) : List Nat → List Nat → List StepT → Bool
  | _, ua, [] => checkConeQ q D 1 ua
  | la, ua, s :: ss => checkStepT D L la ua s && checkChainTQ q D L s.lo s.uo ss

theorem chain_soundTQ (q : Nat) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (h : R) (hh : K.add h h = K.one)
    (h0 : O.le K.zero h) (D L : Nat) (hD : 1 ≤ D) :
    ∀ (ss : List StepT) (a : List R) (la ua : List Nat), Brk K O (cN K D) a la ua →
      checkChainTQ q D L la ua ss = true → ConeBound.Bd K O (pwR K h q) 0 (K.one :: MigdalCone.mkIt K O F L a ss.length)
  | [], a, la, ua, hb, hc => by
    refine ⟨⟨h1, ?_⟩, cone_of_checkQ K O q h1 h10 h hh h0 D hD 1 a la ua hb hc⟩
    show O.le K.one (K.mul (cN K 1) K.one)
    rw [SU2CharExp.cN_one, K.one_mul]; exact O.le_refl _
  | s :: ss, a, la, ua, hb, hc => by
    obtain ⟨t, et, bt⟩ := step_bracketT K O F h1 h10 D L hD a la ua hb s (and_true_l hc)
    have ih := chain_soundTQ q h1 h10 h hh h0 D L hD ss t s.lo s.uo bt (and_true_r hc)
    show ConeBound.Bd K O (pwR K h q) 0 (K.one :: MigdalCone.mkIt K O F L a (ss.length + 1))
    rw [mkIt_shift, et]
    exact ih

end CertSoundQ

#print axioms CertSoundQ.cone_of_checkQ
#print axioms CertSoundQ.chain_soundTQ
