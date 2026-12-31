/-
  lib/JacobiEpsFin.lean — T46 shared library (G1085): the ε-coefficient of the finite triple product at z = −1 (Jacobi's identity, finite form).

  Any commutative ring, q ∈ R, N = M + 1, a_i = q^{tri i}[N;i]_q (−q)ⁱ, b_j = q^{tri j}[N;j]_q (−1)ʲ:
    jtp_eps    Σ_{i≤N} Σ_{j≤N} (i − j)·a_i b_j = (q;q)_N (q;q)_M
  Proof: evaluate the two Rothe products Π_{i<N}(1 + qⁱ·qz), Π_{i<N}(1 + qⁱw) at the dual numbers z = −(1+ε), w = −(1−ε) (DualNum);
  the factor 1 + w = ε kills all but the ε-part, and z^i w^j = (−1)^{i+j}(1 + (i − j)ε). No derivatives.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.DualNum
import lib.QVander

namespace LibJacobiEpsFin
open DetChain LibRing LibSum LibSemi LibTPoly LibTPChar LibQPoch LibCvAlg LibJTPFinite LibQBinom LibQVander LibDualNum

variable {R : Type} (K : CRing R)

theorem fac (c a b : R) :
    (tpR K 1).add (tpR K 1).one ((tpR K 1).mul (iota K 1 c) (dn K a b)) = dn K (K.add K.one (K.mul c a)) (K.mul c b) := by
  rw [dn_iota, dn_one, dn_add]
  rw [show K.add K.zero (K.mul c b) = K.mul c b by lib_ring]

def fz (q : R) (i : Nat) : R := K.add K.one (K.mul (pw K q i) (K.mul q (K.neg K.one)))

theorem prod_side_factor (q b : R) (i : Nat) :
    (tpR K 1).add (tpR K 1).one ((tpR K 1).mul (pw (tpR K 1) (iota K 1 q) i) ((tpR K 1).mul (iota K 1 q) (dn K (K.neg K.one) b)))
      = dn K (fz K q i) (K.mul (pw K q i) (K.mul q b)) := by
  rw [← iota_pw K 1 q i, dn_iota, fac]
  rfl

theorem fz_qp (q : R) : ∀ n, prodF K (fz K q) n = qp K q n := by
  intro n
  unfold qp
  exact prodF_ext K _ _ (fun i => by
    show K.add K.one (K.mul (pw K q i) (K.mul q (K.neg K.one))) = K.add K.one (K.neg (K.mul (pw K q i) q))
    lib_ring) n

def zD : TP R 1 := dn K (K.neg K.one) (K.mul (K.neg K.one) K.one)
def wD : TP R 1 := dn K (K.neg K.one) (K.mul (K.neg K.one) (K.neg K.one))

theorem P_dn (q b : R) (n : Nat) :
    P (tpR K 1) (iota K 1 q) n ((tpR K 1).mul (iota K 1 q) (dn K (K.neg K.one) b))
      = dn K (prodF K (fz K q) n) (dsnd K (fz K q) (fun i => K.mul (pw K q i) (K.mul q b)) n) := by
  rw [P_eq_prodF (tpR K 1) (iota K 1 q) n, prodF_ext (tpR K 1) _ (fun i => dn K (fz K q i) (K.mul (pw K q i) (K.mul q b)))
    (fun i => prod_side_factor K q b i) n, dn_prodF]

/-- product side: the factor 1 + w = ε. -/
theorem prod_side (q : R) (M : Nat) :
    (tpR K 1).mul (P (tpR K 1) (iota K 1 q) (M + 1) ((tpR K 1).mul (iota K 1 q) (zD K))) (P (tpR K 1) (iota K 1 q) (M + 1) (wD K))
      = dn K K.zero (K.mul (qp K q (M + 1)) (qp K q M)) := by
  have hw : P (tpR K 1) (iota K 1 q) (M + 1) (wD K)
      = (tpR K 1).mul ((tpR K 1).add (tpR K 1).one (wD K)) (P (tpR K 1) (iota K 1 q) M ((tpR K 1).mul (iota K 1 q) (wD K))) := rfl
  have h1w : (tpR K 1).add (tpR K 1).one (wD K) = eps K := by
    unfold wD
    rw [dn_one, dn_add, eps_eq,
      show K.add K.one (K.neg K.one) = K.zero by lib_ring, show K.add K.zero (K.mul (K.neg K.one) (K.neg K.one)) = K.one by lib_ring]
  rw [hw, h1w]
  unfold zD wD
  rw [P_dn, P_dn]
  rw [show ∀ A B C : TP R 1, (tpR K 1).mul A ((tpR K 1).mul B C) = (tpR K 1).mul B ((tpR K 1).mul A C) from fun A B C => by lib_ring,
    dn_mul, eps_dn, fz_qp, fz_qp]

def Aq (q : R) (N i : Nat) : R := K.mul (pw K q (tri i)) (gb K q N i)

def sndT (q : R) (N i j : Nat) : R :=
  K.add (K.mul (K.mul (Aq K q N i) (pw K (K.mul q (K.neg K.one)) i))
          (K.mul (Aq K q N j) (K.mul (castN K j) (K.mul (pw K (K.neg K.one) j) (K.neg K.one)))))
        (K.mul (K.mul (Aq K q N i) (K.mul (castN K i) (K.mul (pw K (K.mul q (K.neg K.one)) i) K.one)))
          (K.mul (Aq K q N j) (pw K (K.neg K.one) j)))

def fstT (q : R) (N i j : Nat) : R :=
  K.mul (K.mul (Aq K q N i) (pw K (K.mul q (K.neg K.one)) i)) (K.mul (Aq K q N j) (pw K (K.neg K.one) j))

theorem coef_iota (q : R) (N i : Nat) :
    (tpR K 1).mul (pw (tpR K 1) (iota K 1 q) (tri i)) (gb (tpR K 1) (iota K 1 q) N i) = iota K 1 (Aq K q N i) := by
  unfold Aq
  rw [iota_gb K 1 q N i, ← iota_pw K 1 q (tri i), ← iota_mul]

theorem term_dn (q : R) (N i j : Nat) :
    (tpR K 1).mul
      ((tpR K 1).mul ((tpR K 1).mul (pw (tpR K 1) (iota K 1 q) (tri i)) (gb (tpR K 1) (iota K 1 q) N i))
        (pw (tpR K 1) ((tpR K 1).mul (iota K 1 q) (zD K)) i))
      ((tpR K 1).mul ((tpR K 1).mul (pw (tpR K 1) (iota K 1 q) (tri j)) (gb (tpR K 1) (iota K 1 q) N j))
        (pw (tpR K 1) (wD K) j))
      = dn K (fstT K q N i j) (sndT K q N i j) := by
  rw [coef_iota, coef_iota]
  unfold zD wD
  rw [dn_iota, show K.mul q (K.mul (K.neg K.one) K.one) = K.mul (K.mul q (K.neg K.one)) K.one by lib_ring,
    dn_pw_gen, dn_pw_gen, dn_iota, dn_iota, dn_mul]
  rfl

/-- sum side. -/
theorem sum_side (q : R) (N : Nat) :
    (tpR K 1).mul (P (tpR K 1) (iota K 1 q) N ((tpR K 1).mul (iota K 1 q) (zD K))) (P (tpR K 1) (iota K 1 q) N (wD K))
      = dn K (sum (toSemi K) (fun i => sum (toSemi K) (fun j => fstT K q N i j) (rng (N + 1))) (rng (N + 1)))
          (sum (toSemi K) (fun i => sum (toSemi K) (fun j => sndT K q N i j) (rng (N + 1))) (rng (N + 1))) := by
  rw [rothe (tpR K 1) (iota K 1 q) N, rothe (tpR K 1) (iota K 1 q) N]
  refine Eq.trans (sum_mul_sum (toSemi (tpR K 1)) _ _ _ _) ?_
  refine Eq.trans (sum_ext (toSemi (tpR K 1)) _ _ (fun i => sum_ext (toSemi (tpR K 1)) _ _ (fun j => term_dn K q N i j) _) _) ?_
  refine Eq.trans (sum_ext (toSemi (tpR K 1)) _ _ (fun i => dn_sum K (fun j => fstT K q N i j) (fun j => sndT K q N i j) _) _) ?_
  exact dn_sum K _ _ _

/-- **Finite Jacobi identity (ε-form).** -/
theorem jtp_eps_raw (q : R) (M : Nat) :
    sum (toSemi K) (fun i => sum (toSemi K) (fun j => sndT K q (M + 1) i j) (rng (M + 1 + 1))) (rng (M + 1 + 1))
      = K.mul (qp K q (M + 1)) (qp K q M) :=
  (dn_inj K _ _ _ _ ((sum_side K q (M + 1)).symm.trans (prod_side K q M))).2

/-- **Finite Jacobi identity**: Σ_{i,j≤N} (i − j)·a_i b_j = (q;q)_N (q;q)_{N−1},
    a_i = q^{tri i}[N;i](−q)ⁱ, b_j = q^{tri j}[N;j](−1)ʲ, N = M + 1. -/
theorem jtp_eps (q : R) (M : Nat) :
    sum (toSemi K) (fun i => sum (toSemi K) (fun j =>
      K.mul (K.add (castN K i) (K.neg (castN K j)))
        (K.mul (K.mul (Aq K q (M + 1) i) (pw K (K.mul q (K.neg K.one)) i)) (K.mul (Aq K q (M + 1) j) (pw K (K.neg K.one) j))))
        (rng (M + 1 + 1))) (rng (M + 1 + 1))
      = K.mul (qp K q (M + 1)) (qp K q M) := by
  refine Eq.trans ?_ (jtp_eps_raw K q M)
  exact sum_ext (toSemi K) _ _ (fun i => sum_ext (toSemi K) _ _ (fun j => by unfold sndT; lib_ring) _) _

end LibJacobiEpsFin

#print axioms LibJacobiEpsFin.prod_side
#print axioms LibJacobiEpsFin.sum_side
#print axioms LibJacobiEpsFin.jtp_eps_raw
#print axioms LibJacobiEpsFin.jtp_eps

#print axioms LibJacobiEpsFin.fac
#print axioms LibJacobiEpsFin.prod_side_factor
#print axioms LibJacobiEpsFin.fz_qp
#print axioms LibJacobiEpsFin.P_dn
#print axioms LibJacobiEpsFin.coef_iota
#print axioms LibJacobiEpsFin.term_dn
