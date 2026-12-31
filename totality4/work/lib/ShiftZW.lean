/-
  lib/ShiftZW.lean — T46 shared library (G1087b): the shifted (base q) Jacobi triple product at z and w = z⁻¹.

    prod_shift   any ring, zw = 1: Π_{i<N}(1 + q^{i+1}z)·Π_{i<N}(1 + qⁱw) = Σ_{k≤N} zᵏ corrS_{N,k} + Σ_{k≤N} w^{k+1} corrM_{N,k+1}
    shift_zw     in R[X]/(X^{r+1}), N = 2r + 2, zw = 1:
                 (X;X)_{2N}·Π_{i<N}(1 + X^{i+1}z)(1 + Xⁱw) = Σ_{k≤N} zᵏ X^{k(k+1)/2} + Σ_{k≤N} w^{k+1} X^{k(k+1)/2}
  i.e. Π_{n≥1}(1 − qⁿ)(1 + zqⁿ)(1 + z⁻¹qⁿ⁻¹) = Σ_{k∈ℤ} zᵏ q^{k(k+1)/2}, truncated, at any unit z. The second triple product of the
  quintuple product (G1087). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.JacobiCube

namespace LibShiftZW
open DetChain LibRing LibSum LibSemi LibQBinom LibJTPFinite LibTPoly LibTPChar LibQPoch LibMacMahon LibShiftTrunc LibJTPSum
  LibJacobiDiag LibJacobiCube LibDiagSum

section Any
variable {S : Type} (T : CRing S)

def GS (q z w : S) (N i j : Nat) : S :=
  T.mul (T.mul (T.mul (pw T q (tri i)) (gb T q N i)) (pw T (T.mul q z) i)) (T.mul (T.mul (pw T q (tri j)) (gb T q N j)) (pw T w j))

theorem zw_pow (z w : S) (h : T.mul z w = T.one) (b : Nat) : T.mul (pw T z b) (pw T w b) = T.one := by
  rw [← pw_mul', h, pw_one']

theorem termS (q z w : S) (h : T.mul z w = T.one) (N b k : Nat) :
    GS T q z w N (b + k) b = T.mul (pw T z k) (T.mul (pw T q (tri (b + k) + (b + k) + tri b)) (T.mul (gb T q N (b + k)) (gb T q N b))) := by
  unfold GS
  have hz := zw_pow T z w h b
  rw [pw_mul', LibLucasDbl.pw_add' T z b k, LibLucasDbl.pw_add' T q (tri (b + k) + (b + k)), LibLucasDbl.pw_add' T q (tri (b + k))]
  generalize pw T q (tri (b + k)) = A at *
  generalize pw T q (b + k) = B at *
  generalize pw T q (tri b) = C at *
  generalize gb T q N (b + k) = g1 at *
  generalize gb T q N b = g2 at *
  generalize pw T z k = zk at *
  have e : T.mul (T.mul (T.mul A g1) (T.mul B (T.mul (pw T z b) zk))) (T.mul (T.mul C g2) (pw T w b))
      = T.mul (T.mul (pw T z b) (pw T w b)) (T.mul zk (T.mul (T.mul (T.mul A B) C) (T.mul g1 g2))) := by lib_ring
  rw [e, hz]; lib_ring

theorem termSM (q z w : S) (h : T.mul z w = T.one) (N a k : Nat) :
    GS T q z w N a (a + k + 1) = T.mul (pw T w (k + 1)) (T.mul (pw T q (tri (a + (k + 1)) + tri a + a)) (T.mul (gb T q N (a + (k + 1))) (gb T q N a))) := by
  unfold GS
  rw [show a + k + 1 = a + (k + 1) from rfl]
  have hz := zw_pow T z w h a
  rw [pw_mul', LibLucasDbl.pw_add' T w a (k + 1), LibLucasDbl.pw_add' T q (tri (a + (k + 1)) + tri a), LibLucasDbl.pw_add' T q (tri (a + (k + 1)))]
  generalize pw T q (tri (a + (k + 1))) = A at *
  generalize pw T q a = B at *
  generalize pw T q (tri a) = C at *
  generalize gb T q N (a + (k + 1)) = g1 at *
  generalize gb T q N a = g2 at *
  generalize pw T w (k + 1) = wk at *
  have e : T.mul (T.mul (T.mul C g2) (T.mul B (pw T z a))) (T.mul (T.mul A g1) (T.mul (pw T w a) wk))
      = T.mul (T.mul (pw T z a) (pw T w a)) (T.mul wk (T.mul (T.mul (T.mul A C) B) (T.mul g1 g2))) := by lib_ring
  rw [e, hz]; lib_ring

/-- **Finite shifted triple product at z, w = z⁻¹.** -/
theorem prod_shift (q z w : S) (h : T.mul z w = T.one) (N : Nat) :
    T.mul (P T q N (T.mul q z)) (P T q N w)
      = T.add (sum (toSemi T) (fun k => T.mul (pw T z k) (corrS T q N k)) (rng (N + 1)))
          (sum (toSemi T) (fun k => T.mul (pw T w (k + 1)) (corrM T q N (k + 1))) (rng (N + 1))) := by
  rw [rothe T q N, rothe T q N]
  refine Eq.trans (sum_mul_sum (toSemi T) _ _ _ _) ?_
  have hd := diag_split T (fun i j => GS T q z w N i j) (N + 1)
    (fun a b ha => by unfold GS; rw [gb_above T _ N a ha]; lib_ring)
    (fun a b hb => by unfold GS; rw [gb_above T _ N b hb]; lib_ring)
  refine hd.trans ?_
  have h1 : sum (toSemi T) (fun k => sum (toSemi T) (fun b => GS T q z w N (b + k) b) (rng (N + 1))) (rng (N + 1))
      = sum (toSemi T) (fun k => T.mul (pw T z k) (corrS T q N k)) (rng (N + 1)) :=
    sum_ext (toSemi T) _ _ (fun k => (sum_ext (toSemi T) _ _ (fun b => termS T q z w h N b k) _).trans (mul_sum (toSemi T) _ _ _).symm) _
  have h2 : sum (toSemi T) (fun k => sum (toSemi T) (fun a => GS T q z w N a (a + k + 1)) (rng (N + 1))) (rng (N + 1))
      = sum (toSemi T) (fun k => T.mul (pw T w (k + 1)) (corrM T q N (k + 1))) (rng (N + 1)) :=
    sum_ext (toSemi T) _ _ (fun k => (sum_ext (toSemi T) _ _ (fun a => termSM T q z w h N a k) _).trans (mul_sum (toSemi T) _ _ _).symm) _
  rw [h1, h2]

end Any

section Trunc
variable {R : Type} (K : CRing R) (r : Nat)

/-- **Shifted triple product at z, w = z⁻¹, truncated.** -/
theorem shift_zw (z w : TP R r) (h : (tpR K r).mul z w = (tpR K r).one) :
    (tpR K r).mul (qp (tpR K r) (X K r) ((r + r + 2) + (r + r + 2)))
      ((tpR K r).mul (P (tpR K r) (X K r) (r + r + 2) ((tpR K r).mul (X K r) z)) (P (tpR K r) (X K r) (r + r + 2) w))
    = (tpR K r).add
        (sum (toSemi (tpR K r)) (fun k => (tpR K r).mul (pw (tpR K r) z k) (pw (tpR K r) (X K r) (tri (k + 1)))) (rng (r + r + 2 + 1)))
        (sum (toSemi (tpR K r)) (fun k => (tpR K r).mul (pw (tpR K r) w (k + 1)) (pw (tpR K r) (X K r) (tri (k + 1)))) (rng (r + r + 2 + 1))) := by
  let T := tpR K r
  let N := r + r + 2
  rw [prod_shift T (X K r) z w h N]
  rw [show ∀ a b c : TP R r, T.mul a (T.add b c) = T.add (T.mul a b) (T.mul a c) from fun a b c => by lib_ring]
  have m1 : T.mul (qp T (X K r) (N + N)) (sum (toSemi T) (fun k => T.mul (pw T z k) (corrS T (X K r) N k)) (rng (N + 1)))
      = sum (toSemi T) (fun k => T.mul (pw T z k) (pw T (X K r) (tri (k + 1)))) (rng (N + 1)) :=
    (mul_sum (toSemi T) _ _ _).trans (sum_ext_mem (toSemi T) _ _ _ (fun k hk => by
      show T.mul (qp T (X K r) (N + N)) (T.mul _ (corrS T (X K r) N k)) = _
      rw [show ∀ a b c : TP R r, T.mul a (T.mul b c) = T.mul b (T.mul a c) from fun a b c => by lib_ring,
        cubeP K r k (Nat.le_of_lt_succ (LibBinom.mem_rng hk))]))
  have m2 : T.mul (qp T (X K r) (N + N)) (sum (toSemi T) (fun k => T.mul (pw T w (k + 1)) (corrM T (X K r) N (k + 1))) (rng (N + 1)))
      = sum (toSemi T) (fun k => T.mul (pw T w (k + 1)) (pw T (X K r) (tri (k + 1)))) (rng (N + 1)) :=
    (mul_sum (toSemi T) _ _ _).trans (sum_ext_mem (toSemi T) _ _ _ (fun k hk => by
      show T.mul (qp T (X K r) (N + N)) (T.mul _ (corrM T (X K r) N (k + 1))) = _
      rw [show ∀ a b c : TP R r, T.mul a (T.mul b c) = T.mul b (T.mul a c) from fun a b c => by lib_ring,
        cubeM' K r k (Nat.le_of_lt_succ (LibBinom.mem_rng hk))]))
  rw [m1, m2]

end Trunc

end LibShiftZW

#print axioms LibShiftZW.prod_shift
#print axioms LibShiftZW.shift_zw

#print axioms LibShiftZW.zw_pow
#print axioms LibShiftZW.termS
#print axioms LibShiftZW.termSM
