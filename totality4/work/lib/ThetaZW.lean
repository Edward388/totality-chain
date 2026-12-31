/-
  lib/ThetaZW.lean — T46 shared library (G1087a): Jacobi triple product at z and w = z⁻¹ (any zw = 1), finite and truncated.

    prod_zw     any ring, zw = 1: Π_{n<N}(1 + q^{2n+1}z)(1 + q^{2n+1}w) = Σ_{k≤N} zᵏ corr_{N,k} + Σ_{k≤N} w^{k+1} corr_{N,k+1}
    theta_zw    in R[q]/(q^{2r₀+2}), N = K₀ + r₀, (K₀+1)² > 2r₀+1, z w = 1 (z, w any elements, e.g. z = −c·X^b with c a unit constant):
                (q²;q²)_{2N}·Π_{n<N}(1 + q^{2n+1}z)(1 + q^{2n+1}w) = Σ_{k≤K₀} zᵏ q^{k²} + Σ_{k<K₀} w^{k+1} q^{(k+1)²}
  Generalizes JTPTheta.prod_c / JTPThetaTP.theta_c (z = w = c, c² = 1); the first triple product of the quintuple product (G1087).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.JTPThetaTP

namespace LibThetaZW
open DetChain LibRing LibSum LibSemi LibQBinom LibJTPFinite LibTPoly LibTPChar LibMacMahon LibQPoch LibTPTrunc LibJTPTrunc LibJTPSum LibDiagSum LibJTPTheta LibJTPThetaTP

section Any
variable {S : Type} (T : CRing S)

theorem term_zw (q z w : S) (hzw : T.mul z w = T.one) (N b k : Nat) :
    T.mul (T.mul (T.mul (pw T q ((b + k) * (b + k))) (gb T (T.mul q q) N (b + k))) (pw T z (b + k)))
      (T.mul (T.mul (pw T q (b * b)) (gb T (T.mul q q) N b)) (pw T w b))
    = T.mul (pw T z k) (T.mul (pw T q ((b + k) * (b + k) + b * b)) (T.mul (gb T (T.mul q q) N (b + k)) (gb T (T.mul q q) N b))) := by
  have hcc : T.mul (pw T z b) (pw T w b) = T.one := by rw [← pw_mul', hzw, pw_one']
  rw [pw_add' T z b k, pw_add' T q ((b + k) * (b + k)) (b * b)]
  generalize pw T q ((b + k) * (b + k)) = A
  generalize pw T q (b * b) = B
  generalize gb T (T.mul q q) N (b + k) = g1
  generalize gb T (T.mul q q) N b = g2
  generalize pw T z k = ck
  have e : T.mul (T.mul (T.mul A g1) (T.mul (pw T z b) ck)) (T.mul (T.mul B g2) (pw T w b))
      = T.mul (T.mul (pw T z b) (pw T w b)) (T.mul ck (T.mul (T.mul A B) (T.mul g1 g2))) := by lib_ring
  rw [e, hcc]; lib_ring

/-- **z, w specialization (zw = 1).** -/
theorem prod_zw (q z w : S) (hzw : T.mul z w = T.one) (N : Nat) :
    prodF T (fun n => T.mul (T.add T.one (T.mul (pw T q (n + n + 1)) z)) (T.add T.one (T.mul (pw T q (n + n + 1)) w))) N
      = T.add (sum (toSemi T) (fun k => T.mul (pw T z k) (corr T q N k)) (rng (N + 1)))
          (sum (toSemi T) (fun k => T.mul (pw T w (k + 1)) (corr T q N (k + 1))) (rng (N + 1))) := by
  rw [jtp_two]
  let F : Nat → Nat → S := fun a b => T.mul (T.mul (T.mul (pw T q (a * a)) (gb T (T.mul q q) N a)) (pw T z a))
    (T.mul (T.mul (pw T q (b * b)) (gb T (T.mul q q) N b)) (pw T w b))
  have hA : ∀ a b, N + 1 ≤ a → F a b = T.zero := by
    intro a b h
    show T.mul (T.mul (T.mul _ (gb T (T.mul q q) N a)) _) _ = _
    rw [gb_above T _ N a h]; lib_ring
  have hB : ∀ a b, N + 1 ≤ b → F a b = T.zero := by
    intro a b h
    show T.mul _ (T.mul (T.mul _ (gb T (T.mul q q) N b)) _) = _
    rw [gb_above T _ N b h]; lib_ring
  have hd := diag_split T F (N + 1) hA hB
  refine hd.trans ?_
  have h1 : sum (toSemi T) (fun k => sum (toSemi T) (fun b => F (b + k) b) (rng (N + 1))) (rng (N + 1))
      = sum (toSemi T) (fun k => T.mul (pw T z k) (corr T q N k)) (rng (N + 1)) := by
    refine sum_ext (toSemi T) _ _ (fun k => ?_) _
    unfold corr
    refine Eq.trans ?_ (mul_sum (toSemi T) _ _ _).symm
    exact sum_ext (toSemi T) _ _ (fun b => term_zw T q z w hzw N b k) _
  have h2 : sum (toSemi T) (fun k => sum (toSemi T) (fun a => F a (a + k + 1)) (rng (N + 1))) (rng (N + 1))
      = sum (toSemi T) (fun k => T.mul (pw T w (k + 1)) (corr T q N (k + 1))) (rng (N + 1)) := by
    refine sum_ext (toSemi T) _ _ (fun k => ?_) _
    unfold corr
    refine Eq.trans ?_ (mul_sum (toSemi T) _ _ _).symm
    refine sum_ext (toSemi T) _ _ (fun a => ?_) _
    exact (T.mul_comm _ _).trans (term_zw T q w z ((T.mul_comm w z).trans hzw) N a (k + 1))
  rw [h1, h2]

end Any

section Trunc
variable {R : Type} (K : CRing R) (r0 : Nat)

/-- **Jacobi triple product at z, w = z⁻¹ (truncated version).** -/
theorem theta_zw (K0 : Nat) (hK : r0 + r0 + 1 < (K0 + 1) * (K0 + 1)) (z w : TP R (r0 + r0 + 1))
    (hzw : (tpR K (r0 + r0 + 1)).mul z w = (tpR K (r0 + r0 + 1)).one) :
    (tpR K (r0 + r0 + 1)).mul (qp (tpR K (r0 + r0 + 1)) ((tpR K (r0 + r0 + 1)).mul (X K (r0 + r0 + 1)) (X K (r0 + r0 + 1))) ((K0 + r0) + (K0 + r0)))
      (prodF (tpR K (r0 + r0 + 1)) (fun n => (tpR K (r0 + r0 + 1)).mul
        ((tpR K (r0 + r0 + 1)).add (tpR K (r0 + r0 + 1)).one ((tpR K (r0 + r0 + 1)).mul (pw (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (n + n + 1)) z))
        ((tpR K (r0 + r0 + 1)).add (tpR K (r0 + r0 + 1)).one ((tpR K (r0 + r0 + 1)).mul (pw (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (n + n + 1)) w))) (K0 + r0))
    = (tpR K (r0 + r0 + 1)).add
        (sum (toSemi (tpR K (r0 + r0 + 1))) (fun k => (tpR K (r0 + r0 + 1)).mul (pw (tpR K (r0 + r0 + 1)) z k) (pw (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (k * k))) (rng (K0 + 1)))
        (sum (toSemi (tpR K (r0 + r0 + 1))) (fun k => (tpR K (r0 + r0 + 1)).mul (pw (tpR K (r0 + r0 + 1)) w (k + 1)) (pw (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) ((k + 1) * (k + 1)))) (rng K0)) := by
  rw [prod_zw (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) z w hzw (K0 + r0)]
  have hz : ∀ j, corr (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (K0 + r0) (K0 + 1 + j) = (tpR K (r0 + r0 + 1)).zero :=
    fun j => corr_high K r0 _ _ (Nat.lt_of_lt_of_le hK (sq_mono K0 j))
  -- first sum: k < K₀+1 and the rest (0)
  have e1 : sum (toSemi (tpR K (r0 + r0 + 1))) (fun k => (tpR K (r0 + r0 + 1)).mul (pw (tpR K (r0 + r0 + 1)) z k) (corr (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (K0 + r0) k)) (rng (K0 + r0 + 1))
      = sum (toSemi (tpR K (r0 + r0 + 1))) (fun k => (tpR K (r0 + r0 + 1)).mul (pw (tpR K (r0 + r0 + 1)) z k) (corr (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (K0 + r0) k)) (rng (K0 + 1)) := by
    rw [show K0 + r0 + 1 = (K0 + 1) + r0 by lib_nat, sum_rng_add]
    rw [sum_ext (toSemi (tpR K (r0 + r0 + 1)))
      (fun j => (tpR K (r0 + r0 + 1)).mul (pw (tpR K (r0 + r0 + 1)) z (K0 + 1 + j)) (corr (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (K0 + r0) (K0 + 1 + j)))
      (fun _ => (tpR K (r0 + r0 + 1)).zero) (fun j => by rw [hz]; lib_ring)]
    exact (congrArg ((toSemi (tpR K (r0 + r0 + 1))).add _) (sum_zero (toSemi (tpR K (r0 + r0 + 1))) _)).trans (((tpR K (r0 + r0 + 1)).add_comm _ _).trans ((tpR K (r0 + r0 + 1)).zero_add _))
  -- second sum: k < K₀ and the rest (0)
  have e2 : sum (toSemi (tpR K (r0 + r0 + 1))) (fun k => (tpR K (r0 + r0 + 1)).mul (pw (tpR K (r0 + r0 + 1)) w (k + 1)) (corr (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (K0 + r0) (k + 1))) (rng (K0 + r0 + 1))
      = sum (toSemi (tpR K (r0 + r0 + 1))) (fun k => (tpR K (r0 + r0 + 1)).mul (pw (tpR K (r0 + r0 + 1)) w (k + 1)) (corr (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (K0 + r0) (k + 1))) (rng K0) := by
    rw [show K0 + r0 + 1 = K0 + (r0 + 1) by lib_nat, sum_rng_add]
    rw [sum_ext (toSemi (tpR K (r0 + r0 + 1)))
      (fun j => (tpR K (r0 + r0 + 1)).mul (pw (tpR K (r0 + r0 + 1)) w (K0 + j + 1)) (corr (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (K0 + r0) (K0 + j + 1)))
      (fun _ => (tpR K (r0 + r0 + 1)).zero) (fun j => by
      rw [show K0 + j + 1 = K0 + 1 + j by lib_nat, hz]; lib_ring)]
    exact (congrArg ((toSemi (tpR K (r0 + r0 + 1))).add _) (sum_zero (toSemi (tpR K (r0 + r0 + 1))) _)).trans (((tpR K (r0 + r0 + 1)).add_comm _ _).trans ((tpR K (r0 + r0 + 1)).zero_add _))
  rw [e1, e2, (tpR K (r0 + r0 + 1)).distrib]
  refine congrArg (fun z => (tpR K (r0 + r0 + 1)).add z _) (jtp_weighted K K0 r0 (fun k => pw (tpR K (r0 + r0 + 1)) z k)).symm |>.trans ?_
  refine congrArg ((tpR K (r0 + r0 + 1)).add _) ?_
  refine Eq.trans (mul_sum (toSemi (tpR K (r0 + r0 + 1))) _ _ _) ?_
  refine sum_ext_mem (toSemi (tpR K (r0 + r0 + 1))) _ _ _ (fun k hk => ?_)
  have h := jtp_fixed K K0 r0 (k + 1) (LibBinom.mem_rng hk)
  rw [← h]
  show (tpR K (r0 + r0 + 1)).mul _ ((tpR K (r0 + r0 + 1)).mul _ _) = _
  generalize qp _ _ _ = P
  generalize corr _ _ _ _ = Q
  lib_ring

end Trunc

end LibThetaZW

#print axioms LibThetaZW.prod_zw
#print axioms LibThetaZW.theta_zw

#print axioms LibThetaZW.term_zw
