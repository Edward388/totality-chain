/-
  ns/SerrinRun.lean — T37 cycle 158: the discrete Prodi–Serrin continuation bound for a whole run.

  Lean 4 core plus ns/YoungStep, ns/SerrinSum, lib/OField (inv, nn_inv), lib/RingTac. If every step obeys
      Z_{k+1} ≤ Z_k + h (c X_k r_k s_k − ν s_k²),   r_k² = Z_k,
  (X_k = ‖u_k‖_∞, s_k² = ‖Δu_k‖²), then with a_k = h c² X_k² / (2ν) and S_N = Σ_{k<N} a_k ≤ 1,
      Z_N (1 − S_N) ≤ Z_0 .
  The enstrophy of a run stays below Z_0/(1 − S) while (h c²/2ν) Σ_k ‖u_k‖²_∞ < 1 — the L²_t L^∞_x criterion.
-/
import ns.YoungStep
import ns.SerrinSum
import lib.OField

namespace SerrinRun
open DetChain LibRing LibCS LibGron LibOF SerrinDiscrete SerrinSum YoungStep

variable {R : Type} (K : CRing R) (P : Pos K)

def aRun (F : OF K P) (h c ν : R) (X : Nat → R) (k : Nat) : R :=
  K.mul (F.inv (K.add ν ν)) (K.mul h (K.mul (K.mul c c) (K.mul (X k) (X k))))

theorem step_div (F : OF K P) (Z Z' b ν : R) (hν : P.nn ν) (hν0 : K.add ν ν ≠ K.zero)
    (h : le K P (K.mul (K.add ν ν) Z') (K.mul (K.add (K.add ν ν) b) Z)) :
    le K P Z' (K.mul (K.add K.one (K.mul (F.inv (K.add ν ν)) b)) Z) := by
  have m := le_mul_left K P (nn_inv K P F _ (P.nn_add _ _ hν hν) hν0) h
  have hi := F.mul_inv _ hν0
  rw [show K.mul (F.inv (K.add ν ν)) (K.mul (K.add ν ν) Z') = K.mul (K.mul (K.add ν ν) (F.inv (K.add ν ν))) Z' by lib_ring,
      show K.mul (F.inv (K.add ν ν)) (K.mul (K.add (K.add ν ν) b) Z)
        = K.add (K.mul (K.mul (K.add ν ν) (F.inv (K.add ν ν))) Z) (K.mul (K.mul (F.inv (K.add ν ν)) b) Z) by lib_ring,
      hi] at m
  rw [show K.mul (K.add K.one (K.mul (F.inv (K.add ν ν)) b)) Z
      = K.add (K.mul K.one Z) (K.mul (K.mul (F.inv (K.add ν ν)) b) Z) by lib_ring,
    show Z' = K.mul K.one Z' by lib_ring]
  exact m

/-- **Discrete Prodi–Serrin bound for a run.** -/
theorem serrin_run (F : OF K P) (Z r s X : Nat → R) (h c ν : R) (hh : P.nn h) (hν : P.nn ν)
    (hν0 : K.add ν ν ≠ K.zero) (hr : ∀ k, K.mul (r k) (r k) = Z k) (hZ0 : P.nn (Z 0))
    (step : ∀ k, le K P (Z (k + 1))
      (K.add (Z k) (K.mul h (sub K (K.mul (K.mul (K.mul c (X k)) (r k)) (s k)) (K.mul ν (K.mul (s k) (s k)))))))
    (N : Nat) (hS : P.nn (sub K K.one (sumA K (aRun K P F h c ν X) N))) :
    le K P (K.mul (Z N) (sub K K.one (sumA K (aRun K P F h c ν X) N))) (Z 0) := by
  have hone := nn_one K P
  have ha : ∀ k, P.nn (aRun K P F h c ν X k) := fun k =>
    P.nn_mul _ _ (nn_inv K P F _ (P.nn_add _ _ hν hν) hν0)
      (P.nn_mul _ _ hh (P.nn_mul _ _ (P.nn_sq c) (P.nn_sq (X k))))
  exact serrin_sum K P Z (aRun K P F h c ν X) ha hone hZ0
    (fun k => step_div K P F _ _ _ ν hν hν0
      (young_step K P (Z k) (Z (k + 1)) h c (X k) (r k) (s k) ν hh hν (hr k) (step k))) N hS

end SerrinRun

#print axioms SerrinRun.step_div
#print axioms SerrinRun.serrin_run
