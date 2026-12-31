/-
  ym/TwLoop — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 72): gain and cost of a chain closed in time, without
  factors from the ends.
  The background and the barrier return after n steps: h, u, v and x have the same values at 0 and at n.
    prd      Π (G_i + x_i)² E(2 Φ_n) v_0 ≤ (Π G_i)² v_n E(2 Φ_0 + Σ (z_i + so_i)) for the barrier itself
    loop     **Π_{i<n} (G_i + x_i)² ≤ (Π G_i)² E(Σ (z_i + so_i))**: the ends cancel
    loopy    **the same for G_i + x_i + y_i with the factor E(Σ y_i)²**, y the barrier of the constant κ of the phases
    one      with ym/TwCycl.turn: the determinant of the closed chain is at most (1 + H²) Π (G_i + x_i) when Π σ ≤ H² Π (G_i + x_i)
  HYPOTHESES as in ym/TwDuo.Bk, and a function E with the rules of the exponential function.  Over every ordered commutative ring.  Lean 4 core only,
  no axioms.
-/
import ym.TwCycl

namespace TwLoop

open YMChain QBinom UVRec GaussLoss
open TwPiv (C)
open TwLog (Hr)
open TwGroup (mul2)
open TwTwo (Pi Pi_nn)
open TwPot (Ph)
open TwEnds (Pg zz so)
open TwDuo (Bk)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)
variable (E : R → R) (Ea : ∀ a b, E (K.add a b) = K.mul (E a) (E b)) (E0 : E K.zero = K.one) (E1 : ∀ a, O.le (K.add K.one a) (E a)) (En : ∀ a, O.le K.zero (E a))
variable {g h u v y : Nat → R} {κ k M s T : R}

include Ea E0 E1 En in
/-- **the barrier along the chain** -/
theorem prd (B : Bk K O g h u v y κ k M s T) (x δ : Nat → R) (d0 : ∀ n, O.le K.zero (δ n))
    (hx : ∀ n, x (n + 1) = K.add (K.mul (K.mul (h n) (h n)) (x n)) (K.add (K.add (h (n + 1)) (K.neg (h n))) (K.neg (K.mul (K.add K.one (tw K)) (δ n)))))
    (r1 : ∀ n, O.le K.one (K.add (K.add K.one (g n)) (x n))) (n : Nat) :
    O.le (K.mul (K.mul (K.mul (Pi K (fun i => K.add (K.add K.one (g i)) (x i)) n) (Pi K (fun i => K.add (K.add K.one (g i)) (x i)) n))
        (E (K.mul (tw K) (Ph K u (fun i => K.mul (h i) (v i)) x s n)))) (v 0))
      (K.mul (K.mul (K.mul (Pg K (fun i => K.add K.one (g i)) n) (Pg K (fun i => K.add K.one (g i)) n)) (v n))
        (E (K.add (K.mul (tw K) (Ph K u (fun i => K.mul (h i) (v i)) x s 0)) (Hr K (fun i => K.add (zz K h g u δ k M T i) (so K h v i)) n)))) := by
  have g3 : ∀ n, O.le K.zero (K.add (K.add K.one (g n)) (x n)) := fun n => O.le_trans _ _ _ B.h1 (r1 n)
  have c := TwEnds.chain K O E Ea E0 E1 En h v x (fun i => K.add (K.add K.one (g i)) (x i)) (fun _ => K.zero) g u
    (fun n => K.add (K.add (h (n + 1)) (K.neg (h n))) (K.neg (K.mul (K.add K.one (tw K)) (δ n)))) δ k M s T B.h1 B.g0 B.hM B.h0 B.u0 B.v0 B.gh B.hu B.hv B.slow B.hs B.s0 B.hk B.T0 B.hT d0
    (fun _ => rfl) hx r1
    (fun n => by
      rw [(TwLine.pi_C K _ n).1]
      exact Pi_nn K O B.h1 _ g3 n) (fun n => by
      rw [(TwLine.pi_C K _ n).1, (TwLine.pi_C K _ n).2]
      exact O.le_refl _) n
  rw [(TwLine.pi_C K _ n).1] at c
  exact c

include Ea E0 E1 En in
/-- **the ends cancel** -/
theorem loop (B : Bk K O g h u v y κ k M s T) (x δ : Nat → R) (d0 : ∀ n, O.le K.zero (δ n))
    (hx : ∀ n, x (n + 1) = K.add (K.mul (K.mul (h n) (h n)) (x n)) (K.add (K.add (h (n + 1)) (K.neg (h n))) (K.neg (K.mul (K.add K.one (tw K)) (δ n)))))
    (r1 : ∀ n, O.le K.one (K.add (K.add K.one (g n)) (x n))) (n : Nat) (ph : h n = h 0) (pu : u n = u 0) (pv : v n = v 0) (px : x n = x 0)
    (hh : O.le (K.mul (h 0) (h 0)) K.one) :
    O.le (K.mul (Pi K (fun i => K.add (K.add K.one (g i)) (x i)) n) (Pi K (fun i => K.add (K.add K.one (g i)) (x i)) n))
      (K.mul (K.mul (Pg K (fun i => K.add K.one (g i)) n) (Pg K (fun i => K.add K.one (g i)) n)) (E (Hr K (fun i => K.add (zz K h g u δ k M T i) (so K h v i)) n))) := by
  have c := prd K O E Ea E0 E1 En B x δ d0 hx r1 n
  have e : Ph K u (fun i => K.mul (h i) (v i)) x s n = Ph K u (fun i => K.mul (h i) (v i)) x s 0 := by
    dsimp only [TwPot.Ph, TwPot.qq]
    rw [ph, pu, pv, px]
  rw [e, pv, Ea] at c
  have i := B.hv 0
  have z : K.mul (E (K.neg (K.mul (tw K) (Ph K u (fun i => K.mul (h i) (v i)) x s 0)))) (E (K.mul (tw K) (Ph K u (fun i => K.mul (h i) (v i)) x s 0))) = K.one := by
    rw [← Ea, ← E0]
    exact congrArg E (by lib_ring)
  have c' := O.mul_nonneg _ _ (O.mul_nonneg _ _ (En (K.neg (K.mul (tw K) (Ph K u (fun i => K.mul (h i) (v i)) x s 0)))) (to_sub K O _ _ hh)) (to_sub K O _ _ c)
  refine of_cert K O _ _ _ c' ?_
  revert z i
  generalize E (K.neg (K.mul (tw K) (Ph K u (fun i => K.mul (h i) (v i)) x s 0))) = a
  generalize E (K.mul (tw K) (Ph K u (fun i => K.mul (h i) (v i)) x s 0)) = b
  generalize E (Hr K (fun i => K.add (zz K h g u δ k M T i) (so K h v i)) n) = w
  generalize Pi K (fun i => K.add (K.add K.one (g i)) (x i)) n = p
  generalize Pg K (fun i => K.add K.one (g i)) n = q
  generalize v 0 = v0
  generalize K.add K.one (K.neg (K.mul (h 0) (h 0))) = m
  intro z i
  first
  | (have f : K.mul (K.mul a m) (K.add (K.mul (K.mul (K.mul q q) v0) (K.mul b w)) (K.neg (K.mul (K.mul (K.mul p p) b) v0))) =
        K.mul (K.mul (K.mul a b) (K.mul v0 m)) (K.add (K.mul (K.mul q q) w) (K.neg (K.mul p p))) := by lib_ring
     rw [f, z, i]
     lib_ring)
  | (have f : K.mul (K.mul a m) (K.add (K.mul (K.mul (K.mul q q) v0) (K.mul b w)) (K.neg (K.mul (K.mul (K.mul p p) b) v0))) =
        K.mul (K.mul (K.mul a b) (K.mul v0 m)) (K.add (K.mul (K.mul q q) w) (K.neg (K.mul p p))) := by lib_ring
     rw [f, i, z]
     lib_ring)

include Ea E0 E1 En in
/-- **with the constant of the phases** -/
theorem loopy (B : Bk K O g h u v y κ k M s T) (x δ : Nat → R) (d0 : ∀ n, O.le K.zero (δ n))
    (hx : ∀ n, x (n + 1) = K.add (K.mul (K.mul (h n) (h n)) (x n)) (K.add (K.add (h (n + 1)) (K.neg (h n))) (K.neg (K.mul (K.add K.one (tw K)) (δ n)))))
    (r1 : ∀ n, O.le K.one (K.add (K.add K.one (g n)) (x n))) (n : Nat) (ph : h n = h 0) (pu : u n = u 0) (pv : v n = v 0) (px : x n = x 0)
    (hh : O.le (K.mul (h 0) (h 0)) K.one) :
    O.le (K.mul (Pi K (fun i => K.add (K.add K.one (g i)) (K.add (x i) (y i))) n) (Pi K (fun i => K.add (K.add K.one (g i)) (K.add (x i) (y i))) n))
      (K.mul (K.mul (K.mul (Pg K (fun i => K.add K.one (g i)) n) (Pg K (fun i => K.add K.one (g i)) n)) (E (Hr K (fun i => K.add (zz K h g u δ k M T i) (so K h v i)) n)))
        (K.mul (E (Hr K y n)) (E (Hr K y n)))) := by
  have yn := TwShift.nn K O h y κ B.hy B.y0 B.k0
  have a := loop K O E Ea E0 E1 En B x δ d0 hx r1 n ph pu pv px hh
  have b := TwShift.prod K O x y B.h1 E Ea E0 E1 En (fun i => K.add K.one (g i)) yn r1 n
  have q0 : O.le K.zero (Pi K (fun i => K.add (K.add K.one (g i)) (K.add (x i) (y i))) n) := Pi_nn K O B.h1 _ (fun i => of_cert K O _ _ _
    (nn_add K O _ _ (O.le_trans _ _ _ B.h1 (r1 i)) (yn i)) (by lib_ring)) n
  have c := mul2 K O _ _ _ _ q0 q0 b b
  have d := O.mul_nonneg _ _ (O.mul_nonneg _ _ (En (Hr K y n)) (En (Hr K y n))) (to_sub K O _ _ a)
  refine of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ c) d) ?_
  generalize E (Hr K y n) = z
  generalize Pi K (fun i => K.add (K.add K.one (g i)) (x i)) n = p
  generalize Pi K (fun i => K.add (K.add K.one (g i)) (K.add (x i) (y i))) n = p'
  generalize E (Hr K (fun i => K.add (zz K h g u δ k M T i) (so K h v i)) n) = w
  generalize Pg K (fun i => K.add K.one (g i)) n = q
  lib_ring

/-- **the second solution** -/
theorem one (D P S H : R) (hD : O.le D (K.add P S)) (hS : O.le S (K.mul (K.mul H H) P)) : O.le D (K.mul (K.add K.one (K.mul H H)) P) :=
  of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ hD) (to_sub K O _ _ hS)) (by lib_ring)

end TwLoop
#print axioms TwLoop.prd
#print axioms TwLoop.loop
#print axioms TwLoop.loopy
#print axioms TwLoop.one
