/-
  lib/JacobiCube.lean — T46 shared library (G1086b): Jacobi's identity (q;q)³ = Σ_{k≥0} (−1)ᵏ(2k+1) q^{k(k+1)/2}, truncated.

  In R[X]/(X^{r+1}):
    jacobi_cube   (X;X)_r³ = Σ_{k ≤ 2r+2} (−1)ᵏ (k + (k+1)) X^{tri(k+1)}       (tri(k+1) = k(k+1)/2)
  Chain: JacobiTPEps (finite ε-identity at N = 2r + 2), DiagSum.diag_split (diagonals i − j = k ≥ 0 and j − i = k + 1),
  JacobiDiag (each diagonal collapses against (X;X)_{2N}), JTPSum.qp_tail. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.JacobiTPEps
import lib.JacobiDiag
import lib.DiagSum

namespace LibJacobiCube
open DetChain LibRing LibSum LibSemi LibQBinom LibJTPFinite LibTPoly LibTPChar LibQPoch LibMacMahon LibShiftTrunc LibJTPSum
  LibJacobiTPEps LibJacobiDiag LibDiagSum

variable {R : Type} (K : CRing R)

/-- the summand of JacobiTPEps.jtp_eps -/
def FJ {S : Type} (T : CRing S) (q : S) (N i j : Nat) : S :=
  T.mul (T.add (castN T i) (T.neg (castN T j)))
    (T.mul (T.mul (Aq T q N i) (pw T (T.mul q (T.neg T.one)) i)) (T.mul (Aq T q N j) (pw T (T.neg T.one) j)))

theorem sgn_sq {S : Type} (T : CRing S) : ∀ b, T.mul (pw T (T.neg T.one) b) (pw T (T.neg T.one) b) = T.one
  | 0 => by show T.mul T.one T.one = T.one; lib_ring
  | b + 1 => by
    show T.mul (T.mul (pw T (T.neg T.one) b) (T.neg T.one)) (T.mul (pw T (T.neg T.one) b) (T.neg T.one)) = T.one
    have h := sgn_sq T b
    rw [show T.mul (T.mul (pw T (T.neg T.one) b) (T.neg T.one)) (T.mul (pw T (T.neg T.one) b) (T.neg T.one))
        = T.mul (pw T (T.neg T.one) b) (pw T (T.neg T.one) b) by lib_ring, h]

theorem termP {S : Type} (T : CRing S) (q : S) (N b k : Nat) :
    FJ T q N (b + k) b = T.mul (T.mul (castN T k) (pw T (T.neg T.one) k))
      (T.mul (pw T q (tri (b + k) + (b + k) + tri b)) (T.mul (gb T q N (b + k)) (gb T q N b))) := by
  unfold FJ Aq
  have e1 : castN T (b + k) = T.add (castN T b) (castN T k) := LibRingZ.castN_add' T b k
  have e2 : pw T (T.mul q (T.neg T.one)) (b + k) = T.mul (pw T q (b + k)) (pw T (T.neg T.one) (b + k)) := pw_mul' T q _ (b + k)
  have e3 : pw T q (tri (b + k) + (b + k) + tri b) = T.mul (T.mul (pw T q (tri (b + k))) (pw T q (b + k))) (pw T q (tri b)) := by
    rw [LibLucasDbl.pw_add' T q (tri (b + k) + (b + k)), LibLucasDbl.pw_add' T q (tri (b + k))]
  have e4 : pw T (T.neg T.one) (b + k) = T.mul (pw T (T.neg T.one) b) (pw T (T.neg T.one) k) := LibLucasDbl.pw_add' T _ b k
  rw [e1, e2, e3, e4]
  have hs := sgn_sq T b
  lib_lcz T [hs] [T.mul (T.mul (castN T k) (pw T (T.neg T.one) k))
    (T.mul (T.mul (T.mul (pw T q (tri (b + k))) (pw T q (b + k))) (pw T q (tri b))) (T.mul (gb T q N (b + k)) (gb T q N b)))]

theorem termM {S : Type} (T : CRing S) (q : S) (N a k : Nat) :
    FJ T q N a (a + k + 1) = T.mul (T.mul (T.neg (castN T (k + 1))) (pw T (T.neg T.one) (k + 1)))
      (T.mul (pw T q (tri (a + (k + 1)) + tri a + a)) (T.mul (gb T q N (a + (k + 1))) (gb T q N a))) := by
  unfold FJ Aq
  rw [show a + k + 1 = a + (k + 1) from rfl]
  have e1 : castN T (a + (k + 1)) = T.add (castN T a) (castN T (k + 1)) := LibRingZ.castN_add' T a (k + 1)
  have e2 : pw T (T.mul q (T.neg T.one)) a = T.mul (pw T q a) (pw T (T.neg T.one) a) := pw_mul' T q _ a
  have e3 : pw T q (tri (a + (k + 1)) + tri a + a) = T.mul (T.mul (pw T q (tri (a + (k + 1)))) (pw T q (tri a))) (pw T q a) := by
    rw [LibLucasDbl.pw_add' T q (tri (a + (k + 1)) + tri a), LibLucasDbl.pw_add' T q (tri (a + (k + 1)))]
  have e4 : pw T (T.neg T.one) (a + (k + 1)) = T.mul (pw T (T.neg T.one) a) (pw T (T.neg T.one) (k + 1)) := LibLucasDbl.pw_add' T _ a (k + 1)
  rw [e1, e2, e3, e4]
  have hs := sgn_sq T a
  lib_lcz T [hs] [T.mul (T.mul (T.neg (castN T (k + 1))) (pw T (T.neg T.one) (k + 1)))
    (T.mul (T.mul (T.mul (pw T q (tri (a + (k + 1)))) (pw T q (tri a))) (pw T q a)) (T.mul (gb T q N (a + (k + 1))) (gb T q N a)))]

section Trunc
variable (r : Nat)

theorem cubeM' (k : Nat) (hk : k ≤ r + r + 2) :
    (tpR K r).mul (qp (tpR K r) (X K r) ((r + r + 2) + (r + r + 2))) (corrM (tpR K r) (X K r) (r + r + 2) (k + 1))
      = pw (tpR K r) (X K r) (tri (k + 1)) := by
  cases Nat.lt_or_ge k (r + r + 2) with
  | inl hlt => exact cubeM K r (k + 1) (Nat.succ_le_of_lt hlt)
  | inr hge =>
    have hkN : k = r + r + 2 := Nat.le_antisymm hk hge
    have hz : corrM (tpR K r) (X K r) (r + r + 2) (k + 1) = (tpR K r).zero := by
      unfold corrM
      rw [sum_ext (toSemi (tpR K r)) _ (fun _ => (tpR K r).zero) (fun b => by
        rw [gb_above (tpR K r) _ (r + r + 2) (b + (k + 1)) (by rw [hkN]; exact Nat.lt_succ_of_le (Nat.le_add_left _ _))]
        lib_ring)]
      exact sum_zero (toSemi (tpR K r)) _
    have hr : r < tri (k + 1) := by
      show r < tri k + k
      rw [hkN]
      exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self r) (Nat.le_trans (Nat.le_add_left (r + 1) r) (Nat.le_succ _)))
        (Nat.le_add_left _ _)
    rw [hz, X_pow_high K r _ hr]
    lib_ring

theorem qpr (m : Nat) (h : r ≤ m) : qp (tpR K r) (X K r) m = qp (tpR K r) (X K r) r := by
  obtain ⟨t, ht⟩ := exists_add h
  rw [ht]
  exact qp_tail (tpR K r) (X K r) r (fun n hn => X_pow_high K r n hn) t

theorem cube_main :
    (tpR K r).mul (qp (tpR K r) (X K r) ((r + r + 2) + (r + r + 2)))
      ((tpR K r).mul (qp (tpR K r) (X K r) (r + r + 2)) (qp (tpR K r) (X K r) (r + r + 1)))
    = (tpR K r).add
        (sum (toSemi (tpR K r)) (fun k => (tpR K r).mul ((tpR K r).mul (castN (tpR K r) k) (pw (tpR K r) ((tpR K r).neg (tpR K r).one) k))
          (pw (tpR K r) (X K r) (tri (k + 1)))) (rng (r + r + 2 + 1)))
        (sum (toSemi (tpR K r)) (fun k => (tpR K r).mul ((tpR K r).mul ((tpR K r).neg (castN (tpR K r) (k + 1))) (pw (tpR K r) ((tpR K r).neg (tpR K r).one) (k + 1)))
          (pw (tpR K r) (X K r) (tri (k + 1)))) (rng (r + r + 2 + 1))) := by
  let T := tpR K r
  let N := r + r + 2
  have hE : D T (fun i j => FJ T (X K r) N i j) (N + 1) = T.mul (qp T (X K r) N) (qp T (X K r) (r + r + 1)) := jtp_eps T (X K r) (r + r + 1)
  have hD := diag_split T (fun i j => FJ T (X K r) N i j) (N + 1)
    (fun a b ha => by unfold FJ Aq; rw [gb_above T _ N a ha]; lib_ring)
    (fun a b hb => by unfold FJ Aq; rw [gb_above T _ N b hb]; lib_ring)
  rw [hE] at hD
  rw [hD]
  have hP : sum (toSemi T) (fun k => sum (toSemi T) (fun b => FJ T (X K r) N (b + k) b) (rng (N + 1))) (rng (N + 1))
      = sum (toSemi T) (fun k => T.mul (T.mul (castN T k) (pw T (T.neg T.one) k)) (corrS T (X K r) N k)) (rng (N + 1)) :=
    sum_ext (toSemi T) _ _ (fun k => (sum_ext (toSemi T) _ _ (fun b => termP T (X K r) N b k) _).trans (mul_sum (toSemi T) _ _ _).symm) _
  have hM : sum (toSemi T) (fun k => sum (toSemi T) (fun a => FJ T (X K r) N a (a + k + 1)) (rng (N + 1))) (rng (N + 1))
      = sum (toSemi T) (fun k => T.mul (T.mul (T.neg (castN T (k + 1))) (pw T (T.neg T.one) (k + 1))) (corrM T (X K r) N (k + 1))) (rng (N + 1)) :=
    sum_ext (toSemi T) _ _ (fun k => (sum_ext (toSemi T) _ _ (fun a => termM T (X K r) N a k) _).trans (mul_sum (toSemi T) _ _ _).symm) _
  rw [hP, hM]
  rw [show ∀ a b c : TP R r, T.mul a (T.add b c) = T.add (T.mul a b) (T.mul a c) from fun a b c => by lib_ring]
  have m1 : T.mul (qp T (X K r) (N + N)) (sum (toSemi T) (fun k => T.mul (T.mul (castN T k) (pw T (T.neg T.one) k)) (corrS T (X K r) N k)) (rng (N + 1)))
      = sum (toSemi T) (fun k => T.mul (T.mul (castN T k) (pw T (T.neg T.one) k)) (pw T (X K r) (tri (k + 1)))) (rng (N + 1)) :=
    (mul_sum (toSemi T) _ _ _).trans (sum_ext_mem (toSemi T) _ _ _ (fun k hk => by
      show T.mul (qp T (X K r) (N + N)) (T.mul _ (corrS T (X K r) N k)) = _
      rw [show ∀ a b c : TP R r, T.mul a (T.mul b c) = T.mul b (T.mul a c) from fun a b c => by lib_ring,
        cubeP K r k (Nat.le_of_lt_succ (LibBinom.mem_rng hk))]))
  have m2 : T.mul (qp T (X K r) (N + N)) (sum (toSemi T) (fun k => T.mul (T.mul (T.neg (castN T (k + 1))) (pw T (T.neg T.one) (k + 1))) (corrM T (X K r) N (k + 1))) (rng (N + 1)))
      = sum (toSemi T) (fun k => T.mul (T.mul (T.neg (castN T (k + 1))) (pw T (T.neg T.one) (k + 1))) (pw T (X K r) (tri (k + 1)))) (rng (N + 1)) :=
    (mul_sum (toSemi T) _ _ _).trans (sum_ext_mem (toSemi T) _ _ _ (fun k hk => by
      show T.mul (qp T (X K r) (N + N)) (T.mul _ (corrM T (X K r) N (k + 1))) = _
      rw [show ∀ a b c : TP R r, T.mul a (T.mul b c) = T.mul b (T.mul a c) from fun a b c => by lib_ring,
        cubeM' K r k (Nat.le_of_lt_succ (LibBinom.mem_rng hk))]))
  rw [m1, m2]

/-- **Jacobi's identity, truncated**: (X;X)_r³ = Σ_{k ≤ 2r+2} (−1)ᵏ(k + (k+1)) X^{k(k+1)/2} in R[X]/(X^{r+1}). -/
theorem jacobi_cube :
    (tpR K r).mul (qp (tpR K r) (X K r) r) ((tpR K r).mul (qp (tpR K r) (X K r) r) (qp (tpR K r) (X K r) r))
      = sum (toSemi (tpR K r)) (fun k => (tpR K r).mul (pw (tpR K r) ((tpR K r).neg (tpR K r).one) k)
          ((tpR K r).mul ((tpR K r).add (castN (tpR K r) k) (castN (tpR K r) (k + 1))) (pw (tpR K r) (X K r) (tri (k + 1)))))
          (rng (r + r + 2 + 1)) := by
  have h := cube_main K r
  rw [qpr K r ((r + r + 2) + (r + r + 2)) (Nat.le_trans (Nat.le_add_right r r) (Nat.le_trans (Nat.le_add_right _ 2) (Nat.le_add_right _ _))),
    qpr K r (r + r + 2) (Nat.le_trans (Nat.le_add_right r r) (Nat.le_add_right _ 2)),
    qpr K r (r + r + 1) (Nat.le_trans (Nat.le_add_right r r) (Nat.le_add_right _ 1))] at h
  rw [h]
  refine Eq.trans (sum_add (toSemi (tpR K r)) _ _ _).symm ?_
  exact sum_ext (toSemi (tpR K r)) _ _ (fun k => by
    show (tpR K r).add _ ((tpR K r).mul ((tpR K r).mul _ ((tpR K r).mul (pw (tpR K r) ((tpR K r).neg (tpR K r).one) k) ((tpR K r).neg (tpR K r).one))) _) = _
    lib_ring) _

end Trunc

end LibJacobiCube

#print axioms LibJacobiCube.termP
#print axioms LibJacobiCube.termM
#print axioms LibJacobiCube.cube_main
#print axioms LibJacobiCube.jacobi_cube

#print axioms LibJacobiCube.sgn_sq
#print axioms LibJacobiCube.cubeM'
#print axioms LibJacobiCube.qpr
