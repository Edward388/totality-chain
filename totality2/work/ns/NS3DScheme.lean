/-
  ns/NS3DScheme.lean — T37 cycle 906 (goal G592e): the projected semi-implicit scheme for the Fourier–Galerkin
  truncation of 3D Navier–Stokes on the modes p < N, with an explicit next state, over any ordered field (ℚ included):
    a_{t+1,p} = ((1 − x_p) a_{t,p} + h · P_p N_p(a_t, a_t)) / (1 + x_p)
  (x_p = νh|k_p|²/2 ≥ 0, P_p the Leray projection, N_p the truncated nonlinearity with triad indicator δ and
  coefficient ι). If a_0 is divergence-free and 4T·h²·C·E_0 ≤ 1 with the explicit truncation constant
    C = (Σ_{r<N} (x_r + 2)) · ι² · (Σ_{q<N} |k_q|²) · N,
  then every a_t is divergence-free and E_t ≤ 2E_0 for all t ≤ T.

  Lean 4 core plus ns/Galerkin3D (global3), ns/ProjStep (comb, comb_div, comb_step), ns/GalerkinForce
  (proj_neutral), ns/ForceSum (force_weighted, rl, lsum_rl), ns/RatModel (nn_one').
-/
import ns.Galerkin3D
import ns.ProjStep
import ns.ForceSum

namespace NS3DScheme
open DetChain NSChain DyadicSmallGlobal LibRing FourierGalerkin LerayProj GalerkinForce ProjStep ForceSum Galerkin3D Flatten3

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

/-- The scheme. -/
def sch (inv : R → R) (δ : Nat → Nat → Nat → R) (ι h : R) (k : Nat → V3 R) (x κ : Nat → R) (N : Nat)
    (a0 : Nat → V3 R) : Nat → Nat → V3 R
  | 0 => a0
  | t + 1 => fun p => comb K (inv (K.add K.one (x p))) (x p) h (sch inv δ ι h k x κ N a0 t p)
      (proj K (κ p) (k p) (Nl K (rl N) δ ι k (sch inv δ ι h k x κ N a0 t) (sch inv δ ι h k x κ N a0 t) p))

theorem sch_div (inv : R → R) (δ : Nat → Nat → Nat → R) (ι h : R) (k : Nat → V3 R) (x κ : Nat → R) (N : Nat)
    (a0 : Nat → V3 R) (hκk : ∀ p, K.mul (dot3 K (k p) (k p)) (κ p) = K.one)
    (h0 : ∀ p, dot3 K (k p) (a0 p) = K.zero) : ∀ t p, dot3 K (k p) (sch K inv δ ι h k x κ N a0 t p) = K.zero
  | 0, p => h0 p
  | t + 1, p => comb_div K _ (κ p) (x p) h (k p) _ _ (sch_div inv δ ι h k x κ N a0 hκk h0 t p) (hκk p)

theorem castN_nn : ∀ n, O.nn (castN K n)
  | 0 => O.nn_zero
  | n + 1 => O.nn_add _ _ (RatModel.nn_one' K O.toCone) (castN_nn n)

include O

/-- **Global bound for the projected 3D Galerkin scheme.** -/
theorem global (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)
    (δ : Nat → Nat → Nat → R) (ι h : R) (k : Nat → V3 R) (x κ : Nat → R) (N T : Nat) (a0 : Nat → V3 R)
    (hx : ∀ p, O.nn (x p)) (hκ : ∀ p, O.nn (κ p)) (hκk : ∀ p, K.mul (dot3 K (k p) (k p)) (κ p) = K.one)
    (htri : ∀ p q r, δ p q r = K.zero ∨ (δ p q r = K.one ∧ add3 K (k q) (k r) = neg3 K (k p)))
    (hsym : ∀ p q r, δ p q r = δ p r q) (h2 : ∀ y : R, K.add y y = K.zero → y = K.zero)
    (h0 : ∀ p, dot3 K (k p) (a0 p) = K.zero)
    (small : Le K O.toCone (K.mul (castN K (4 * T)) (K.mul (K.mul (K.mul h h)
        (K.mul (sumN K (fun r => K.add (x r) (K.add K.one K.one)) N)
          (K.mul (K.mul (K.mul ι ι) (sumN K (fun q => dot3 K (k q) (k q)) N)) (castN K N))))
        (sumN K (fun p => dot3 K (a0 p) (a0 p)) N))) K.one) :
    ∀ t, t ≤ T → Le K O.toCone (sumN K (fun p => dot3 K (sch K inv δ ι h k x κ N a0 t p) (sch K inv δ ι h k x κ N a0 t p)) N)
      (K.add (sumN K (fun p => dot3 K (a0 p) (a0 p)) N) (sumN K (fun p => dot3 K (a0 p) (a0 p)) N)) := by
  have hδ : ∀ p q r, δ p q r = K.zero ∨ δ p q r = K.one := fun p q r =>
    (htri p q r).elim Or.inl (fun h => Or.inr h.1)
  have hdiv := sch_div K inv δ ι h k x κ N a0 hκk h0
  have hw : ∀ r, O.nn (K.add (x r) (K.add K.one K.one)) := fun r =>
    O.nn_add _ _ (hx r) (O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone))
  let F : Nat → Nat → V3 R := fun t p =>
    proj K (κ p) (k p) (Nl K (rl N) δ ι k (sch K inv δ ι h k x κ N a0 t) (sch K inv δ ι h k x κ N a0 t) p)
  have hC : O.nn (K.mul (sumN K (fun r => K.add (x r) (K.add K.one K.one)) N)
      (K.mul (K.mul (K.mul ι ι) (sumN K (fun q => dot3 K (k q) (k q)) N)) (castN K N))) :=
    O.nn_mul _ _ (sumN_nn K O.toCone _ hw N) (O.nn_mul _ _ (O.nn_mul _ _ (O.nn_sq ι)
      (sumN_nn K O.toCone _ (fun q => ForceBound.dot3_nn K O.toCone (k q)) N)) (castN_nn K O N))
  refine global3 K O h10 (sch K inv δ ι h k x κ N a0) x F h _ N T hx hC ?_ ?_ ?_ small
  · intro t p c hc
    have e := comb_step K O inv mul_inv h10 (x p) h (comp K (sch K inv δ ι h k x κ N a0 t p) c) (comp K (F t p) c) (hx p)
    have ec : comp K (sch K inv δ ι h k x κ N a0 (t + 1) p) c
        = K.mul (K.add (K.mul (K.add K.one (K.neg (x p))) (comp K (sch K inv δ ι h k x κ N a0 t p) c))
          (K.mul h (comp K (F t p) c))) (inv (K.add K.one (x p))) := by
      cases c with
      | zero => rfl
      | succ c => cases c with
        | zero => rfl
        | succ c => cases c with
          | zero => rfl
          | succ c => exact absurd hc (Nat.not_lt_of_le (Nat.le_add_left 3 c))
    rw [ec]; exact e
  · intro t
    rw [← lsum_rl K _ N]
    exact proj_neutral K (rl N) δ ι k (sch K inv δ ι h k x κ N a0 t) κ
      (fun p => by rw [dot3_comm K]; exact hdiv t p) htri hsym h2
  · intro t
    have fw := force_weighted K O.toCone δ ι k (sch K inv δ ι h k x κ N a0 t) κ (fun r => K.add (x r) (K.add K.one K.one)) N
      hδ hκ hκk hw
    generalize sumN K (fun p => dot3 K (sch K inv δ ι h k x κ N a0 t p) (sch K inv δ ι h k x κ N a0 t p)) N = E at fw ⊢
    cases fw with
    | intro d hd =>
      refine ⟨d, hd.1, hd.2.trans ?_⟩
      generalize sumN K (fun r => K.add (x r) (K.add K.one K.one)) N = W
      generalize sumN K (fun q => dot3 K (k q) (k q)) N = Kk
      generalize castN K N = n
      lib_ring

end Gen

end NS3DScheme

#print axioms NS3DScheme.sch_div
#print axioms NS3DScheme.castN_nn
#print axioms NS3DScheme.global
