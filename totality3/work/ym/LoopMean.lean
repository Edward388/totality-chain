/-
  ym/LoopMean — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 22): the loss of the power of a kernel, by the volume of a
  ball of displacements and the mean cost over all closed paths.
  As in ym/BallLoss, but the cost k_t(x,y) of a step may depend on the points and only its mean over the loops enters, at no point a
  quotient: Z = tr Vᵀ is the sum over the loops, and Σ_x w_x kp(x,x) the sum of the cost over the loops.
    sw         exchange of two finite sums
    ball_q     if q_h(x)² ≤ V(p_h x, x) V(m_h x, x) and S ≤ Σ_x w_x q_h(x) for every h, then |H| S² ≤ tr V²
    loop       **if the mean cost over the loops is at most M for every displacement h, then ex(−M)² |H| (tr Vᵀ)² ≤ tr (Vᵀ)²**
  So the loss is at most ex(M)² / |H|.  For a lattice slice the mean cost is, by ym/CurlMove and ym/StepCost, made of the squares of the
  covariant curls and of the mean distance of the plaquettes from 1; a bound of these means is not proved here, and |H| is still
  exponentially small in the volume when all links are displaced.
  Finite sums over an ordered commutative ring with Rt and an exponential function.  Lean 4 core only, no axioms.
-/
import ym.PathMean

namespace LoopMean

open YMChain QBinom UVRec GaussSum CellLoss PathShift FlatStep PathMean
open SU2Char (cN)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem sm_z {B : Type} (H : List B) : sm K (fun _ : B => K.zero) H = K.zero := by
  rw [sm_ct]
  lib_ring

theorem sw {A B : Type} (f : A → B → R) (H : List B) : ∀ l : List A, sm K (fun x => sm K (fun h => f x h) H) l = sm K (fun h => sm K (fun x => f x h) l) H
  | [] => (sm_z K H).symm
  | x :: l => by
    show K.add (sm K (fun h => f x h) H) (sm K (fun x => sm K (fun h => f x h) H) l) = sm K (fun h => K.add (f x h) (sm K (fun x => f x h) l)) H
    rw [sw f H l, sm_ad]

section
variable {A B : Type} (w : A → R) (l : List A) (V : A → A → R) (sy : ∀ x y, V x y = V y x) (H : List B) (v : B → R) (p m : B → A → A)

include sy in
/-- **the volume of the ball, with a function in the place of the diagonal** -/
theorem ball_q (rt : Rt K O) (h1 : O.le K.zero K.one) (w0 : ∀ z, O.le K.zero (w z)) (W : O.le (sm K w l) K.one) (v0 : ∀ h, O.le K.zero (v h))
    (bp : ∀ x (f : A → R), (∀ y, O.le K.zero (f y)) → O.le (sm K (fun h => K.mul (v h) (f (p h x))) H) (sm K (fun y => K.mul (w y) (f y)) l))
    (bm : ∀ x (f : A → R), (∀ y, O.le K.zero (f y)) → O.le (sm K (fun h => K.mul (v h) (f (m h x))) H) (sm K (fun y => K.mul (w y) (f y)) l))
    (q : B → A → R) (q0 : ∀ h x, O.le K.zero (q h x)) (hq : ∀ h x, O.le (K.mul (q h x) (q h x)) (K.mul (V (p h x) x) (V (m h x) x)))
    (S : R) (S0 : O.le K.zero S) (hS : ∀ h, O.le S (sm K (fun x => K.mul (w x) (q h x)) l)) :
    O.le (K.mul (sm K v H) (K.mul S S)) (hs K w V l) := by
  -- one point
  have one : ∀ x, O.le (sm K (fun h => K.mul (v h) (K.mul (q h x) (q h x))) H) (sm K (fun y => K.mul (w y) (K.mul (V x y) (V x y))) l) := fun x => by
    refine CurlMove.half K O _ _ ?_
    have P := bp x (fun y => K.mul (V x y) (V x y)) (fun y => TwistGap.sq0 K O _)
    have M := bm x (fun y => K.mul (V x y) (V x y)) (fun y => TwistGap.sq0 K O _)
    have t := sm_mo K O (fun h => K.add (K.mul (v h) (K.mul (q h x) (q h x))) (K.mul (v h) (K.mul (q h x) (q h x))))
      (fun h => K.add (K.mul (v h) (K.mul (V x (p h x)) (V x (p h x)))) (K.mul (v h) (K.mul (V x (m h x)) (V x (m h x))))) H (fun h _ => by
        have e := to_sub K O _ _ (hq h x)
        rw [sy (p h x) x, sy (m h x) x] at e
        refine of_cert K O _ _ _ (O.mul_nonneg _ _ (v0 h) (nn_add K O _ _ (TwistGap.sq0 K O (K.add (V x (p h x)) (K.neg (V x (m h x))))) (nn_add K O _ _ e e))) ?_
        lib_ring)
    rw [sm_ad, sm_ad] at t
    refine O.le_trans _ _ _ t (of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ P) (to_sub K O _ _ M)) ?_)
    lib_ring
  have a := sm_mo K O (fun x => sm K (fun h => K.mul (w x) (K.mul (v h) (K.mul (q h x) (q h x)))) H) (fun x => sm K (fun y => K.mul (K.mul (w x) (w y)) (K.mul (V x y) (V x y))) l) l (fun x _ => by
    have e : sm K (fun y => K.mul (K.mul (w x) (w y)) (K.mul (V x y) (V x y))) l = K.mul (w x) (sm K (fun y => K.mul (w y) (K.mul (V x y) (V x y))) l) := by
      rw [← sm_sc]
      exact sm_cg K _ _ (fun y => by lib_ring) l
    rw [e, sm_sc]
    exact of_cert K O _ _ _ (O.mul_nonneg _ _ (w0 x) (to_sub K O _ _ (one x))) (by lib_ring))
  rw [sw] at a
  refine O.le_trans _ _ _ ?_ a
  have b := sm_mo K O (fun h => K.mul (K.mul S S) (v h)) (fun h => sm K (fun x => K.mul (w x) (K.mul (v h) (K.mul (q h x) (q h x)))) l) H (fun h _ => by
    have c := BallLoss.wcs K O w l rt h1 w0 W (q h) (q0 h)
    have s := PlaqMove.mul_sq K O _ _ _ _ S0 (sm_nn K O _ l (fun x _ => O.mul_nonneg _ _ (w0 x) (q0 h x))) (hS h) (hS h)
    have e : sm K (fun x => K.mul (w x) (K.mul (v h) (K.mul (q h x) (q h x)))) l = K.mul (v h) (sm K (fun x => K.mul (w x) (K.mul (q h x) (q h x))) l) := by
      rw [← sm_sc]
      exact sm_cg K _ _ (fun x => by lib_ring) l
    rw [e]
    exact of_cert K O _ _ _ (O.mul_nonneg _ _ (v0 h) (to_sub K O _ _ (O.le_trans _ _ _ s c))) (by lib_ring))
  rw [sm_sc, K.mul_comm] at b
  exact b

variable (ex : R → R)

omit sy in
/-- the sum over the loops of the power with cost -/
theorem loops (w0 : ∀ z, O.le K.zero (w z)) (V0 : ∀ x y, O.le K.zero (V x y)) (e0 : ∀ u, O.le K.zero (ex u)) (E : Ex K O ex) (tan : ∀ u, O.le (K.add K.one u) (ex u))
    (k : Nat → A → A → R) (n : Nat) (M : R) (hM : O.le (sm K (fun x => K.mul (w x) (kp K w V l k 0 n x x)) l) (K.mul M (tr K w (pow K w V l n) l))) :
    O.le (K.mul (ex (K.neg M)) (tr K w (pow K w V l n) l)) (sm K (fun x => K.mul (w x) (gp K w V l ex k 0 n x x)) l) := by
  have r := sm_mo K O (fun x => K.mul (ex (K.neg M)) (K.add (K.mul (K.add K.one M) (K.mul (w x) (pow K w V l n x x))) (K.mul (K.neg K.one) (K.mul (w x) (kp K w V l k 0 n x x)))))
    (fun x => K.mul (w x) (gp K w V l ex k 0 n x x)) l (fun x _ => by
      refine of_cert K O _ _ _ (O.mul_nonneg _ _ (w0 x) (to_sub K O _ _ (tangent K O w V l ex k w0 V0 e0 E tan n 0 x x M))) ?_
      generalize ex (K.neg M) = p
      generalize gp K w V l ex k 0 n x x = u
      generalize kp K w V l k 0 n x x = v
      generalize pow K w V l n x x = f
      lib_ring)
  rw [sm_sc, sm_ad, sm_sc, sm_sc] at r
  refine O.le_trans _ _ _ (of_cert K O _ _ _ (O.mul_nonneg _ _ (e0 (K.neg M)) (to_sub K O _ _ hM)) ?_) r
  show K.add (K.mul (ex (K.neg M)) (K.add (K.mul (K.add K.one M) (tr K w (pow K w V l n) l)) (K.mul (K.neg K.one) (sm K (fun x => K.mul (w x) (kp K w V l k 0 n x x)) l)))) _ = _
  generalize ex (K.neg M) = p
  generalize tr K w (pow K w V l n) l = z
  generalize sm K (fun x => K.mul (w x) (kp K w V l k 0 n x x)) l = u
  lib_ring

/-- **the loss by the mean cost over the loops** -/
theorem loop (rt : Rt K O) (h1 : O.le K.zero K.one) (w0 : ∀ z, O.le K.zero (w z)) (W : O.le (sm K w l) K.one) (V0 : ∀ x y, O.le K.zero (V x y)) (v0 : ∀ h, O.le K.zero (v h))
    (e0 : ∀ u, O.le K.zero (ex u)) (E : Ex K O ex) (tan : ∀ u, O.le (K.add K.one u) (ex u)) (n : Nat) (sn : ∀ x y, pow K w V l n x y = pow K w V l n y x)
    (a b : B → Nat → A → A) (k : B → Nat → A → A → R)
    (bp : ∀ x (f : A → R), (∀ y, O.le K.zero (f y)) → O.le (sm K (fun h => K.mul (v h) (f (a h 0 x))) H) (sm K (fun y => K.mul (w y) (f y)) l))
    (bm : ∀ x (f : A → R), (∀ y, O.le K.zero (f y)) → O.le (sm K (fun h => K.mul (v h) (f (b h 0 x))) H) (sm K (fun y => K.mul (w y) (f y)) l))
    (ia : ∀ h t (f : A → R), sm K (fun z => K.mul (w z) (f (a h t z))) l = sm K (fun z => K.mul (w z) (f z)) l)
    (ib : ∀ h t (f : A → R), sm K (fun z => K.mul (w z) (f (b h t z))) l = sm K (fun z => K.mul (w z) (f z)) l)
    (st : ∀ h t x y, O.le (K.mul (g K V ex (k h) t x y) (g K V ex (k h) t x y)) (K.mul (V (a h t x) (a h (t + 1) y)) (V (b h t x) (b h (t + 1) y))))
    (ea : ∀ h y, a h (0 + n + 1) y = y) (eb : ∀ h y, b h (0 + n + 1) y = y) (M : R)
    (hM : ∀ h, O.le (sm K (fun x => K.mul (w x) (kp K w V l (k h) 0 n x x)) l) (K.mul M (tr K w (pow K w V l n) l))) :
    O.le (K.mul (sm K v H) (K.mul (K.mul (ex (K.neg M)) (tr K w (pow K w V l n) l)) (K.mul (ex (K.neg M)) (tr K w (pow K w V l n) l)))) (hs K w (pow K w V l n) l) := by
  have PN := pow_nn K O w V l w0 V0 n
  refine ball_q K O w l (pow K w V l n) sn H v (fun h => a h 0) (fun h => b h 0) rt h1 w0 W v0 bp bm (fun h x => gp K w V l ex (k h) 0 n x x)
    (fun h x => gp_nn K O w V l ex (k h) w0 V0 e0 n 0 x x) (fun h x => ?_) _
    (O.mul_nonneg _ _ (e0 (K.neg M)) (sm_nn K O _ l (fun x _ => O.mul_nonneg _ _ (w0 x) (PN x x)))) (fun h => loops K O w l V ex w0 V0 e0 E tan (k h) n M (hM h))
  have s := sq K O w V l ex (k h) w0 V0 e0 rt h1 (a h) (b h) (ia h) (ib h) (st h) n 0 x x
  rw [ea h x, eb h x] at s
  exact s

end

end LoopMean

#print axioms LoopMean.sw
#print axioms LoopMean.ball_q
#print axioms LoopMean.loops
#print axioms LoopMean.loop
