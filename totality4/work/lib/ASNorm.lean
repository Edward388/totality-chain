/-
  lib/ASNorm.lean — T46 shared library (G1597b): norm and the domain property of the Artin–Schreier ring
  E = R[x]/(x^p − x − c) (setting of LibASFixed; R without zero divisors).

    frob_iterA     A^(Q^j) = A(t + jT)
    frob_periodA   A^(Q^p) = A
    nm_fixedA      Nm(A) = A^(1 + Q + … + Q^(p−1)) is Frobenius-fixed;  nm_scalarA: Nm(A) is a constant
    nm_zeroA       Nm(A) = 0 ⇒ A = 0
    as_nozd        NoZD E
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ASFixed
import lib.KumNorm

namespace LibASNorm
open DetChain LibRing LibNewton LibCvAlg LibTPoly LibKumRing LibKumFrob LibMonicQuot LibASRing LibQMono LibASFrob
  LibPoly LibASFixed LibKumNorm

variable {R : Type} (K : CRing R) (p1 : Nat) (hp : LibZp.Prime1 p1) (hc : castN K (p1 + 1) = K.zero)
  (c : R) (hN : 1 ≤ p1) (e : Nat) (hF : ∀ a : R, pw K a ((p1 + 1) ^ e) = a)

include hp hc hF in
theorem frob_iterA : ∀ (j : Nat) (A : TP R p1),
    pw (asR K p1 c hN) A (((p1 + 1) ^ e) ^ j) = ev (asR K p1 c hN) (cl K p1 A) (xj K p1 c hN e j)
  | 0, A => by
    rw [xj_zero]
    show (asR K p1 c hN).mul (asR K p1 c hN).one A = _
    rw [(asR K p1 c hN).one_mul]; exact (decompQ K p1 (asg K c) (asg_supp K p1 c hN) hN A).symm
  | j + 1, A => by
    rw [show ((p1 + 1) ^ e) ^ (j + 1) = ((p1 + 1) ^ e) ^ j * (p1 + 1) ^ e from rfl, LibEuler.pw_mul_r, frob_iterA j A,
      ← sig_x K p1 hp hc c hN e hF j]
    exact ev_frob K p1 hp hc c hN e hF (coeff K p1 A) (xj K p1 c hN e j) 0 (p1 + 1)

theorem xj_p (hc : castN K (p1 + 1) = K.zero) : xj K p1 c hN e (p1 + 1) = tt K p1 := by
  show (asR K p1 c hN).add (tt K p1) (mono K p1 0 (K.mul (castN K (p1 + 1)) (trc K p1 c e))) = tt K p1
  rw [hc]; exact xj_zero K p1 c hN e

include hp hc hF in
theorem frob_periodA (A : TP R p1) : pw (asR K p1 c hN) A (((p1 + 1) ^ e) ^ (p1 + 1)) = A := by
  rw [frob_iterA K p1 hp hc c hN e hF (p1 + 1) A, xj_p K p1 c hN e hc]
  exact decompQ K p1 (asg K c) (asg_supp K p1 c hN) hN A

/-- the norm A^(1 + Q + … + Q^(p−1)) -/
def NmA (A : TP R p1) : TP R p1 := pw (asR K p1 c hN) A (gs ((p1 + 1) ^ e) (p1 + 1))

include hp hc hF in
theorem nm_fixedA (A : TP R p1) : pw (asR K p1 c hN) (NmA K p1 c hN e A) ((p1 + 1) ^ e) = NmA K p1 c hN e A := by
  unfold NmA
  rw [← LibEuler.pw_mul_r, T_eq, LibEuler.pw_add_r, frob_periodA K p1 hp hc c hN e hF]
  show _ = pw (asR K p1 c hN) A (1 + (p1 + 1) ^ e * gs ((p1 + 1) ^ e) p1)
  rw [LibEuler.pw_add_r]
  show _ = (asR K p1 c hN).mul ((asR K p1 c hN).mul (asR K p1 c hN).one A) _
  rw [(asR K p1 c hN).one_mul, (asR K p1 c hN).mul_comm]

variable (hU : ∀ k, 1 ≤ k → k ≤ p1 → ∃ w, K.mul (K.mul (castN K k) (trc K p1 c e)) w = K.one)

include hp hc hF hU in
theorem nm_scalarA (A : TP R p1) : NmA K p1 c hN e A = mono K p1 0 (coeff K p1 (NmA K p1 c hN e A) 0) :=
  fixed_scalar K p1 hp hc c hN e hF hU _ (nm_fixedA K p1 hp hc c hN e hF A)

include hp hc hF in
theorem nm_zeroA (q2 : Nat) (hq2 : (p1 + 1) ^ e = q2 + 2) (A : TP R p1) (h : NmA K p1 c hN e A = (asR K p1 c hN).zero) :
    A = (asR K p1 c hN).zero := by
  have e1 := frob_periodA K p1 hp hc c hN e hF A
  have hs := ss_rel q2 (p1 + 1)
  rw [← hq2] at hs
  rw [← hs, LibEuler.pw_add_r] at e1
  unfold NmA at h
  rw [h] at e1
  rw [← e1]
  generalize pw (asR K p1 c hN) A (ss q2 (p1 + 1) + 1) = z
  lib_ring

theorem nm_zero_elA : NmA K p1 c hN e (asR K p1 c hN).zero = (asR K p1 c hN).zero := by
  unfold NmA
  rw [show gs ((p1 + 1) ^ e) (p1 + 1) = (p1 + 1) ^ e * gs ((p1 + 1) ^ e) p1 + 1 from Nat.add_comm _ _]
  show (asR K p1 c hN).mul (pw (asR K p1 c hN) (asR K p1 c hN).zero ((p1 + 1) ^ e * gs ((p1 + 1) ^ e) p1)) (asR K p1 c hN).zero = (asR K p1 c hN).zero
  generalize pw (asR K p1 c hN) (asR K p1 c hN).zero ((p1 + 1) ^ e * gs ((p1 + 1) ^ e) p1) = z
  lib_ring

include hp hc hF hU in
/-- **The Artin–Schreier ring has no zero divisors** (R a domain, k·T units). -/
theorem as_nozd (hK : NoZD K) (q2 : Nat) (hq2 : (p1 + 1) ^ e = q2 + 2) : NoZD (asR K p1 c hN) := fun x y hxy => by
  have hn : NmA K p1 c hN e ((asR K p1 c hN).mul x y) = (asR K p1 c hN).mul (NmA K p1 c hN e x) (NmA K p1 c hN e y) :=
    LibEuler.mul_pw_r _ x y _
  rw [hxy, nm_zero_elA, nm_scalarA K p1 hp hc c hN e hF hU x, nm_scalarA K p1 hp hc c hN e hF hU y,
    mono0_mulA] at hn
  have h0 := congrArg (fun z => coeff K p1 z 0) hn
  have hz : coeff K p1 (asR K p1 c hN).zero 0 = K.zero := coeff_build K p1 (fun _ => K.zero) 0 (Nat.zero_le p1)
  rw [hz, coeff_mono K _ (Nat.zero_le p1)] at h0
  cases hK _ _ h0.symm with
  | inl h =>
    refine Or.inl (nm_zeroA K p1 hp hc c hN e hF q2 hq2 x ?_)
    rw [nm_scalarA K p1 hp hc c hN e hF hU x, h]; exact mono0_zeroQ K p1 (asg K c) (asg_supp K p1 c hN)
  | inr h =>
    refine Or.inr (nm_zeroA K p1 hp hc c hN e hF q2 hq2 y ?_)
    rw [nm_scalarA K p1 hp hc c hN e hF hU y, h]; exact mono0_zeroQ K p1 (asg K c) (asg_supp K p1 c hN)

end LibASNorm

#print axioms LibASNorm.frob_iterA
#print axioms LibASNorm.frob_periodA
#print axioms LibASNorm.nm_fixedA
#print axioms LibASNorm.nm_scalarA
#print axioms LibASNorm.nm_zeroA
#print axioms LibASNorm.as_nozd

#print axioms LibASNorm.xj_p
#print axioms LibASNorm.nm_zero_elA
