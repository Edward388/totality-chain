/-
  ns/Basel.lean — T37 cycle 71: Σ_{n≤N} 1/n² ≤ 2 in every ordered field, and the lattice weight bound.

  Lean 4 core plus ns/LatticeSum (tele_le), NSChain (Cone, Le, sumN) and lib/RingTac. Let u_n = 1/(n+1),
  given by (n+1)·u_n = 1 (no field structure needed: only these elements).
    u_nn        u_n ≥ 0                      (u_n = (n+1)u_n², and n+1 is a sum of ones)
    u_step      u_n − u_{n+1} = u_n u_{n+1}
    sq_le_diff  u_{n+1}² ≤ u_n − u_{n+1}
    basel       Σ_{n<N} u_n² ≤ 2             (Σ_{k=1}^N 1/k² ≤ 2)
    lattice     Σ_{n<N} 26(n+1)²·u_n⁴ ≤ 52   (shell n+1 has ≤ 26(n+1)² points, |k|^{-4} ≤ u_n⁴ there)
-/
import ns.LatticeTele

namespace Basel
open DetChain NSChain LibRing

variable {R : Type} (K : CRing R)

def cN : Nat → R
  | 0 => K.zero
  | n + 1 => K.add (cN n) K.one

theorem cN_nn (P : Cone K) (one_nn : P.nn K.one) : ∀ n, P.nn (cN K n)
  | 0 => P.nn_zero
  | n + 1 => P.nn_add _ _ (cN_nn P one_nn n) one_nn

theorem one_nn (P : Cone K) : P.nn K.one := by
  have e := P.nn_sq K.one; rw [K.one_mul] at e; exact e

theorem u_nn (P : Cone K) (u : Nat → R) (hu : ∀ n, K.mul (cN K (n + 1)) (u n) = K.one) (n : Nat) :
    P.nn (u n) := by
  have e : u n = K.mul (cN K (n + 1)) (K.mul (u n) (u n)) := by
    rw [← K.mul_assoc, hu n, K.one_mul]
  rw [e]; exact P.nn_mul _ _ (cN_nn K P (one_nn K P) _) (P.nn_sq _)

theorem u_step (u : Nat → R) (hu : ∀ n, K.mul (cN K (n + 1)) (u n) = K.one) (n : Nat) :
    sub K (u n) (u (n + 1)) = K.mul (u n) (u (n + 1)) := by
  have h1 := hu n
  have h2 := hu (n + 1)
  have c2 : cN K (n + 2) = K.add (cN K (n + 1)) K.one := rfl
  rw [c2] at h2
  revert h1 h2
  generalize cN K (n + 1) = c
  generalize u n = a
  generalize u (n + 1) = b
  intro h1 h2
  have ea : a = K.mul a (K.mul (K.add c K.one) b) := by rw [h2]; lib_ring
  have eb : b = K.mul b (K.mul c a) := by rw [h1]; lib_ring
  calc sub K a b = sub K (K.mul a (K.mul (K.add c K.one) b)) (K.mul b (K.mul c a)) := by
        rw [← ea, ← eb]
    _ = K.mul a b := by lib_ring

theorem sq_le_diff (P : Cone K) (u : Nat → R) (hu : ∀ n, K.mul (cN K (n + 1)) (u n) = K.one) (n : Nat) :
    Le K P (K.mul (u (n + 1)) (u (n + 1))) (sub K (u n) (u (n + 1))) := by
  rw [u_step K u hu n]
  -- u_n u_{n+1} − u_{n+1}² = u_{n+1}(u_n − u_{n+1}) = u_n u_{n+1}²
  refine ⟨K.mul (u n) (K.mul (u (n + 1)) (u (n + 1))), P.nn_mul _ _ (u_nn K P u hu n) (P.nn_sq _), ?_⟩
  have s := u_step K u hu n
  have e : K.mul (u n) (u (n + 1)) = K.add (K.mul (u (n + 1)) (u (n + 1)))
      (K.mul (u (n + 1)) (sub K (u n) (u (n + 1)))) := by lib_ring
  rw [s] at e
  rw [e]; lib_ring

/-- **Σ_{k=1}^N 1/k² ≤ 2.** -/
theorem basel (P : Cone K) (u : Nat → R) (hu : ∀ n, K.mul (cN K (n + 1)) (u n) = K.one) (N : Nat) :
    Le K P (sumN K (fun n => K.mul (u n) (u n)) (N + 1)) (K.add K.one K.one) := by
  have u0 : u 0 = K.one := by
    have h := hu 0
    have c1 : cN K 1 = K.one := by show K.add K.zero K.one = K.one; rw [K.zero_add]
    rw [c1, K.one_mul] at h; exact h
  -- Σ_{n<N+1} u_n² = u_0² + Σ_{n<N} u_{n+1}²
  have split : ∀ M, sumN K (fun n => K.mul (u n) (u n)) (M + 1)
      = K.add (K.mul (u 0) (u 0)) (sumN K (fun n => K.mul (u (n + 1)) (u (n + 1))) M) := by
    intro M
    induction M with
    | zero => show K.add K.zero (K.mul (u 0) (u 0)) = K.add (K.mul (u 0) (u 0)) K.zero; lib_ring
    | succ M ih =>
      show K.add (sumN K (fun n => K.mul (u n) (u n)) (M + 1)) (K.mul (u (M + 1)) (u (M + 1)))
        = K.add (K.mul (u 0) (u 0)) (K.add (sumN K (fun n => K.mul (u (n + 1)) (u (n + 1))) M)
            (K.mul (u (M + 1)) (u (M + 1))))
      rw [ih]; lib_ring
  rw [split N]
  have t := LatticeSum.tele_le K P u (fun n => K.mul (u n) (u n)) (u_nn K P u hu) (sq_le_diff K P u hu) N
  rw [u0] at t ⊢
  rw [K.one_mul]
  exact Riccati.le_add K P _ _ _ _ (le_refl' K P _) t

/-- **Lattice weight**: Σ_{n<N+1} 26·(n+1)²·u_n⁴ ≤ 26·2. -/
theorem lattice (P : Cone K) (u : Nat → R) (hu : ∀ n, K.mul (cN K (n + 1)) (u n) = K.one) (N : Nat) :
    Le K P (sumN K (fun n => K.mul (cN K 26) (K.mul (K.mul (cN K (n + 1)) (cN K (n + 1)))
        (K.mul (K.mul (u n) (u n)) (K.mul (u n) (u n))))) (N + 1))
      (K.mul (cN K 26) (K.add K.one K.one)) := by
  have e : ∀ n, K.mul (cN K 26) (K.mul (K.mul (cN K (n + 1)) (cN K (n + 1)))
        (K.mul (K.mul (u n) (u n)) (K.mul (u n) (u n)))) = K.mul (cN K 26) (K.mul (u n) (u n)) := by
    intro n
    have h := hu n
    revert h
    generalize cN K (n + 1) = c
    generalize u n = a
    intro h
    have r : K.mul (K.mul c c) (K.mul (K.mul a a) (K.mul a a)) = K.mul (K.mul (K.mul c a) (K.mul c a)) (K.mul a a) := by
      lib_ring
    rw [r, h]; lib_ring
  rw [sumN_ext K _ _ e, sumN_mul_left]
  exact Riccati.le_mul_left K P _ _ _ (cN_nn K P (one_nn K P) 26) (basel K P u hu N)

end Basel

#print axioms Basel.cN_nn
#print axioms Basel.one_nn
#print axioms Basel.u_nn
#print axioms Basel.u_step
#print axioms Basel.sq_le_diff
#print axioms Basel.basel
#print axioms Basel.lattice
