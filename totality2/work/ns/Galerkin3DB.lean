/-
  ns/Galerkin3DB.lean — T37 cycle 910 (goal G608): the dissipation budget for the semi-implicit scheme on 3D mode
  arrays (the 3D form of SemiBudgetArr), over any ordered ring without zero divisors (ℚ included): under the
  hypotheses of Galerkin3D.global3,
    Σ_{t<T} Σ_{p<N} x_p |a_{t+1,p} + a_{t,p}|² ≤ 3E_0
  — the discrete ν∫‖∇u‖² dt ≤ (3/2)‖u_0‖² (x_p = νh|k_p|²/2), and (budget) its corollary for NS3DScheme.

  Lean 4 core plus ns/Galerkin3D (flattening), ns/SemiBudgetArr (semi_budget), ns/NS3DScheme.
-/
import ns.Galerkin3D
import ns.SemiBudgetArr
import ns.NS3DScheme

namespace Galerkin3DB
open DetChain NSChain DyadicSmallGlobal LibRing FourierGalerkin Flatten3 Galerkin3D SemiBudgetArr

section Gen
variable {R : Type} (K : CRing R)

theorem diss_flat (x : Nat → R) (a b : Nat → V3 R) (N : Nat) :
    sumN K (fun n => K.mul (fl (vx x) n) (K.mul (K.add (fl b n) (fl a n)) (K.add (fl b n) (fl a n)))) (3 * N)
      = sumN K (fun p => K.mul (x p) (dot3 K (add3 K (b p) (a p)) (add3 K (b p) (a p)))) N := by
  rw [sum_block K _ (fun p c => K.mul (x p) (K.mul (K.add (comp K (b p) c) (comp K (a p) c)) (K.add (comp K (b p) c) (comp K (a p) c))))
    (fun p c hc => by
      show K.mul (fl (vx x) (3 * p + c)) (K.mul (K.add (fl b (3 * p + c)) (fl a (3 * p + c))) (K.add (fl b (3 * p + c)) (fl a (3 * p + c)))) = _
      rw [fl_at K (vx x) p c hc, fl_at K b p c hc, fl_at K a p c hc, comp_vx K x p c hc]) N]
  apply sumN_ext
  intro p
  show K.add (K.add (K.mul (x p) (K.mul (K.add (b p).x (a p).x) (K.add (b p).x (a p).x)))
      (K.mul (x p) (K.mul (K.add (b p).y (a p).y) (K.add (b p).y (a p).y))))
      (K.mul (x p) (K.mul (K.add (b p).z (a p).z) (K.add (b p).z (a p).z)))
    = K.mul (x p) (K.add (K.add (K.mul (K.add (b p).x (a p).x) (K.add (b p).x (a p).x))
      (K.mul (K.add (b p).y (a p).y) (K.add (b p).y (a p).y))) (K.mul (K.add (b p).z (a p).z) (K.add (b p).z (a p).z)))
  generalize (b p).x = b1; generalize (b p).y = b2; generalize (b p).z = b3
  generalize (a p).x = a1; generalize (a p).y = a2; generalize (a p).z = a3; generalize x p = y
  lib_ring

variable (O : OrdR K)
include O

theorem budget3d (h10 : K.one ≠ K.zero) (a : Nat → Nat → V3 R) (x : Nat → R) (F : Nat → Nat → V3 R)
    (h C : R) (N T : Nat) (hx : ∀ p, O.nn (x p)) (hC : O.nn C)
    (st : ∀ t p c, c < 3 → K.add (comp K (a (t + 1) p) c) (K.neg (comp K (a t p) c))
      = K.add (K.neg (K.mul (x p) (K.add (comp K (a (t + 1) p) c) (comp K (a t p) c)))) (K.mul h (comp K (F t p) c)))
    (neutral : ∀ t, sumN K (fun p => dot3 K (a t p) (F t p)) N = K.zero)
    (nb : ∀ t, Le K O.toCone (sumN K (fun p => K.mul (K.add (x p) (K.add K.one K.one)) (dot3 K (F t p) (F t p))) N)
      (K.mul C (K.mul (sumN K (fun p => dot3 K (a t p) (a t p)) N) (sumN K (fun p => dot3 K (a t p) (a t p)) N))))
    (small : Le K O.toCone (K.mul (castN K (4 * T)) (K.mul (K.mul (K.mul h h) C) (sumN K (fun p => dot3 K (a 0 p) (a 0 p)) N)))
      K.one) :
    Le K O.toCone (sumN K (fun t => sumN K (fun p => K.mul (x p) (dot3 K (add3 K (a (t + 1) p) (a t p)) (add3 K (a (t + 1) p) (a t p)))) N) T)
      (K.add (K.add (sumN K (fun p => dot3 K (a 0 p) (a 0 p)) N) (sumN K (fun p => dot3 K (a 0 p) (a 0 p)) N))
        (sumN K (fun p => dot3 K (a 0 p) (a 0 p)) N)) := by
  have g := semi_budget K O h10 (fun t n => fl (a t) n) (fun n => fl (vx x) n) (fun t n => fl (F t) n) h C (3 * N) T
    (fun n => by
      cases go_cover K n 0 with
      | intro p hp => cases hp with
        | intro c hc =>
          show O.nn (go (vx x) n 0)
          rw [hc.2 (vx x), comp_vx K x p c hc.1]; exact hx p)
    hC
    (fun t n => by
      cases go_cover K n 0 with
      | intro p hp => cases hp with
        | intro c hc =>
          show K.add (go (a (t + 1)) n 0) (K.neg (go (a t) n 0))
            = K.add (K.neg (K.mul (go (vx x) n 0) (K.add (go (a (t + 1)) n 0) (go (a t) n 0)))) (K.mul h (go (F t) n 0))
          rw [hc.2 (a (t + 1)), hc.2 (a t), hc.2 (vx x), hc.2 (F t), comp_vx K x p c hc.1]
          exact st t p c hc.1)
    (fun t => by rw [dot_flat K (a t) (F t) N]; exact neutral t)
    (fun t => by rw [weight_flat K x (F t) N, energy_flat K (a t) N]; exact nb t)
    (by rw [energy_flat K (a 0) N]; exact small)
  rw [energy_flat K (a 0) N, sumN_ext K _ _ (fun t => diss_flat K x (a t) (a (t + 1)) N) T] at g
  exact g

end Gen

section Scheme
open LerayProj GalerkinForce ProjStep ForceSum NS3DScheme
variable {R : Type} (K : CRing R) (O : OrdR K)
include O

/-- **Dissipation budget for the projected 3D Galerkin scheme.** -/
theorem scheme_budget (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)
    (δ : Nat → Nat → Nat → R) (ι h : R) (k : Nat → V3 R) (x κ : Nat → R) (N T : Nat) (a0 : Nat → V3 R)
    (hx : ∀ p, O.nn (x p)) (hκ : ∀ p, O.nn (κ p)) (hκk : ∀ p, K.mul (dot3 K (k p) (k p)) (κ p) = K.one)
    (htri : ∀ p q r, δ p q r = K.zero ∨ (δ p q r = K.one ∧ add3 K (k q) (k r) = neg3 K (k p)))
    (hsym : ∀ p q r, δ p q r = δ p r q) (h2 : ∀ y : R, K.add y y = K.zero → y = K.zero)
    (h0 : ∀ p, dot3 K (k p) (a0 p) = K.zero)
    (small : Le K O.toCone (K.mul (castN K (4 * T)) (K.mul (K.mul (K.mul h h)
        (K.mul (sumN K (fun r => K.add (x r) (K.add K.one K.one)) N)
          (K.mul (K.mul (K.mul ι ι) (sumN K (fun q => dot3 K (k q) (k q)) N)) (castN K N))))
        (sumN K (fun p => dot3 K (a0 p) (a0 p)) N))) K.one) :
    Le K O.toCone (sumN K (fun t => sumN K (fun p => K.mul (x p) (dot3 K (add3 K (sch K inv δ ι h k x κ N a0 (t + 1) p)
        (sch K inv δ ι h k x κ N a0 t p)) (add3 K (sch K inv δ ι h k x κ N a0 (t + 1) p) (sch K inv δ ι h k x κ N a0 t p)))) N) T)
      (K.add (K.add (sumN K (fun p => dot3 K (a0 p) (a0 p)) N) (sumN K (fun p => dot3 K (a0 p) (a0 p)) N))
        (sumN K (fun p => dot3 K (a0 p) (a0 p)) N)) := by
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
  refine budget3d K O h10 (sch K inv δ ι h k x κ N a0) x F h _ N T hx hC ?_ ?_ ?_ small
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

end Scheme

end Galerkin3DB

#print axioms Galerkin3DB.diss_flat
#print axioms Galerkin3DB.budget3d
#print axioms Galerkin3DB.scheme_budget
