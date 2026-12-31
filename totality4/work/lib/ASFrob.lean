/-
  lib/ASFrob.lean — T46 shared library (G1595): Frobenius on the Artin–Schreier ring E = R[x]/(x^p − x − c)
  over a ring R of characteristic p (p = p1 + 1 prime, N = p1).

    trc c e        c + c^p + … + c^(p^(e−1))   (trc 0 = 0, trc (e+1) = c + (trc e)^p)
    t_Qe           t^(p^e) = t + trc c e
    ev_frob        a^Q = a on R ⇒ (Σ a_k t^k)^Q = Σ a_k (t^Q)^k   (Q = p^e)
    as_frob        A^Q = ev (coefficients of A) (t + trc c e)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ASRing
import lib.QMono

namespace LibASFrob
open DetChain LibRing LibNewton LibCvAlg LibTPoly LibKumRing LibKumFrob LibMonicQuot LibASRing LibQMono

variable {R : Type} (K : CRing R) (p1 : Nat) (hp : LibZp.Prime1 p1) (hc : castN K (p1 + 1) = K.zero)
  (c : R) (hN : 1 ≤ p1)

/-- c + c^p + … + c^(p^(e−1)) -/
def trc (c : R) : Nat → R
  | 0 => K.zero
  | e + 1 => K.add c (pw K (trc c e) (p1 + 1))

theorem mono0_zeroQ (N : Nat) (g : Nat → R) (hg : Supp K g (N + 1)) : mono K N 0 K.zero = (qR K N g hg).zero :=
  build_ext N _ _ (fun k _ => by
    cases k with
    | zero => rfl
    | succ k => rfl)

include hp hc in
/-- **t^(p^e) = t + trc c e.** -/
theorem t_Qe : ∀ e, pw (asR K p1 c hN) (tt K p1) ((p1 + 1) ^ e) = (asR K p1 c hN).add (tt K p1) (mono K p1 0 (trc K p1 c e))
  | 0 => by
    show (asR K p1 c hN).mul (asR K p1 c hN).one (tt K p1) = (asR K p1 c hN).add (tt K p1) (mono K p1 0 K.zero)
    rw [mono0_zeroQ K p1 (asg K c) (asg_supp K p1 c hN)]
    show (qR K p1 (asg K c) (asg_supp K p1 c hN)).mul (qR K p1 (asg K c) (asg_supp K p1 c hN)).one (tt K p1)
      = (qR K p1 (asg K c) (asg_supp K p1 c hN)).add (tt K p1) (qR K p1 (asg K c) (asg_supp K p1 c hN)).zero
    lib_ring
  | e + 1 => by
    rw [show (p1 + 1) ^ (e + 1) = (p1 + 1) ^ e * (p1 + 1) from rfl, LibEuler.pw_mul_r, t_Qe e]
    have fa := frob_charQ K p1 (asg K c) (asg_supp K p1 c hN) p1 hp hc 1 (tt K p1) (mono K p1 0 (trc K p1 c e))
    rw [show (p1 + 1) ^ 1 = p1 + 1 by lib_nat] at fa
    show pw (qR K p1 (asg K c) (asg_supp K p1 c hN)) ((qR K p1 (asg K c) (asg_supp K p1 c hN)).add (tt K p1) (mono K p1 0 (trc K p1 c e))) (p1 + 1)
      = (qR K p1 (asg K c) (asg_supp K p1 c hN)).add (tt K p1) (mono K p1 0 (K.add c (pw K (trc K p1 c e) (p1 + 1))))
    rw [fa, emb_pwQ]
    have tr := t_rA K p1 c hN
    show (qR K p1 (asg K c) (asg_supp K p1 c hN)).add (pw (asR K p1 c hN) (tt K p1) (p1 + 1)) _ = _
    rw [tr, ← mono0_add K p1 (asg K c) (asg_supp K p1 c hN)]
    show (qR K p1 (asg K c) (asg_supp K p1 c hN)).add ((qR K p1 (asg K c) (asg_supp K p1 c hN)).add (tt K p1) (mono K p1 0 c)) _ = _
    generalize mono K p1 0 c = u; generalize mono K p1 0 (pw K (trc K p1 c e) (p1 + 1)) = v; generalize tt K p1 = w
    lib_ring

include hp hc in
/-- **Frobenius commutes with Horner evaluation** (constants fixed). -/
theorem ev_frob (e : Nat) (hF : ∀ a : R, pw K a ((p1 + 1) ^ e) = a) (f : Nat → R) (x : TP R p1) :
    ∀ i n, pw (qR K p1 (asg K c) (asg_supp K p1 c hN)) (LibPoly.ev (qR K p1 (asg K c) (asg_supp K p1 c hN)) (clL K p1 f i n) x) ((p1 + 1) ^ e)
      = LibPoly.ev (qR K p1 (asg K c) (asg_supp K p1 c hN)) (clL K p1 f i n) (pw (qR K p1 (asg K c) (asg_supp K p1 c hN)) x ((p1 + 1) ^ e))
  | _, 0 => by
    show pw (qR K p1 (asg K c) (asg_supp K p1 c hN)) (qR K p1 (asg K c) (asg_supp K p1 c hN)).zero ((p1 + 1) ^ e) = (qR K p1 (asg K c) (asg_supp K p1 c hN)).zero
    rw [← mono0_zeroQ K p1 (asg K c) (asg_supp K p1 c hN)]
    show pw (qR K p1 (asg K c) (asg_supp K p1 c hN)) (mono K p1 0 K.zero) ((p1 + 1) ^ e) = mono K p1 0 K.zero
    rw [emb_pwQ, hF]
  | i, n + 1 => by
    show pw (qR K p1 (asg K c) (asg_supp K p1 c hN)) ((qR K p1 (asg K c) (asg_supp K p1 c hN)).add (mono K p1 0 (f i)) ((qR K p1 (asg K c) (asg_supp K p1 c hN)).mul x (LibPoly.ev (qR K p1 (asg K c) (asg_supp K p1 c hN)) (clL K p1 f (i + 1) n) x))) ((p1 + 1) ^ e)
      = (qR K p1 (asg K c) (asg_supp K p1 c hN)).add (mono K p1 0 (f i)) ((qR K p1 (asg K c) (asg_supp K p1 c hN)).mul (pw (qR K p1 (asg K c) (asg_supp K p1 c hN)) x ((p1 + 1) ^ e)) (LibPoly.ev (qR K p1 (asg K c) (asg_supp K p1 c hN)) (clL K p1 f (i + 1) n) (pw (qR K p1 (asg K c) (asg_supp K p1 c hN)) x ((p1 + 1) ^ e))))
    rw [frob_charQ K p1 (asg K c) (asg_supp K p1 c hN) p1 hp hc e, LibEuler.mul_pw_r, ev_frob e hF f x (i + 1) n]
    show (qR K p1 (asg K c) (asg_supp K p1 c hN)).add (pw (qR K p1 (asg K c) (asg_supp K p1 c hN)) (mono K p1 0 (f i)) ((p1 + 1) ^ e)) _ = _
    rw [emb_pwQ, hF]

include hp hc in
/-- **Frobenius of the Artin–Schreier ring.** A^Q = Σ a_k (t + trc c e)^k. -/
theorem as_frob (e : Nat) (hF : ∀ a : R, pw K a ((p1 + 1) ^ e) = a) (A : TP R p1) :
    pw (asR K p1 c hN) A ((p1 + 1) ^ e)
      = LibPoly.ev (asR K p1 c hN) (clL K p1 (coeff K p1 A) 0 (p1 + 1)) ((asR K p1 c hN).add (tt K p1) (mono K p1 0 (trc K p1 c e))) := by
  have d := decompQ K p1 (asg K c) (asg_supp K p1 c hN) hN A
  conv => lhs; rw [← d]
  exact (ev_frob K p1 hp hc c hN e hF _ (tt K p1) 0 (p1 + 1)).trans
    (congrArg (LibPoly.ev (asR K p1 c hN) (clL K p1 (coeff K p1 A) 0 (p1 + 1))) (t_Qe K p1 hp hc c hN e))

end LibASFrob

#print axioms LibASFrob.t_Qe
#print axioms LibASFrob.ev_frob
#print axioms LibASFrob.as_frob

#print axioms LibASFrob.mono0_zeroQ
