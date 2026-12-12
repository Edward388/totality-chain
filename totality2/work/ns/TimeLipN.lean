/-
  ns/TimeLipN.lean — T37 cycle 1077 (goal G656c, equicontinuity over many steps): over any commutative ring with a
  nonnegative cone,
    cs_sum     (Σ_{j<n} x_j)² ≤ n · Σ_{j<n} x_j²            (Lagrange: n Q − S² = Σ_{i<j}(x_i − x_j)², by induction)
    lip_n      Σ_r |a_{t+n,r} − a_{t,r}|² ≤ n · Σ_{j<n} Σ_r |a_{t+j+1,r} − a_{t+j,r}|²
  so with TimeLip (each step ≤ 2h²C) the solution moves by at most n²·2h²C = 2C·(nh)² in n steps: Lipschitz in time
  with a constant independent of the truncation.

  Lean 4 core plus NSChain (sumN), ns/EnstDiff (sub3), ns/ForceBound, lib/RingTac.
-/
import ns.EnstDiff

namespace TimeLipN
open DetChain NSChain LibRing DyadicLarge FourierGalerkin ForceBound EnstDiff

section Gen
variable {R : Type} (K : CRing R) (P : Cone K)

/-- Σ_{i<n} (x_i − y)² = Q_n − 2yS_n + n y² -/
theorem sq_dev (x : Nat → R) (y : R) : ∀ n,
    sumN K (fun i => K.mul (K.add (x i) (K.neg y)) (K.add (x i) (K.neg y))) n
      = K.add (K.add (sumN K (fun i => K.mul (x i) (x i)) n) (K.neg (K.mul (K.add y y) (sumN K x n))))
          (K.mul (castN K n) (K.mul y y))
  | 0 => by show K.zero = K.add (K.add K.zero (K.neg (K.mul (K.add y y) K.zero))) (K.mul K.zero (K.mul y y)); lib_ring
  | n + 1 => by
    show K.add (sumN K (fun i => K.mul (K.add (x i) (K.neg y)) (K.add (x i) (K.neg y))) n) (K.mul (K.add (x n) (K.neg y)) (K.add (x n) (K.neg y)))
      = K.add (K.add (K.add (sumN K (fun i => K.mul (x i) (x i)) n) (K.mul (x n) (x n)))
          (K.neg (K.mul (K.add y y) (K.add (sumN K x n) (x n))))) (K.mul (K.add K.one (castN K n)) (K.mul y y))
    rw [sq_dev x y n]; lib_ring

theorem sumN_sq_nn (f : Nat → R) : ∀ m, P.nn (sumN K (fun i => K.mul (f i) (f i)) m)
  | 0 => P.nn_zero
  | m + 1 => P.nn_add _ _ (sumN_sq_nn f m) (P.nn_sq _)

theorem cs_sum (x : Nat → R) : ∀ n, Le K P (K.mul (sumN K x n) (sumN K x n))
    (K.mul (castN K n) (sumN K (fun i => K.mul (x i) (x i)) n))
  | 0 => ⟨K.zero, P.nn_zero, by show K.add (K.mul K.zero K.zero) K.zero = K.mul K.zero K.zero; lib_ring⟩
  | n + 1 => by
    have ih := cs_sum x n
    cases ih with
    | intro D hD =>
      refine ⟨K.add D (sumN K (fun i => K.mul (K.add (x i) (K.neg (x n))) (K.add (x i) (K.neg (x n)))) n),
        P.nn_add _ _ hD.1 (sumN_sq_nn K P (fun i => K.add (x i) (K.neg (x n))) n), ?_⟩
      rw [sq_dev K x (x n) n]
      show K.add (K.mul (K.add (sumN K x n) (x n)) (K.add (sumN K x n) (x n))) _
        = K.mul (K.add K.one (castN K n)) (K.add (sumN K (fun i => K.mul (x i) (x i)) n) (K.mul (x n) (x n)))
      have key := hD.2
      generalize sumN K x n = S at key ⊢
      generalize sumN K (fun i => K.mul (x i) (x i)) n = Q at key ⊢
      generalize castN K n = c at key ⊢
      calc _ = K.add (K.add (K.mul S S) D) (K.add (K.add Q (K.mul (x n) (x n))) (K.mul c (K.mul (x n) (x n)))) := by lib_ring
        _ = K.add (K.mul c Q) (K.add (K.add Q (K.mul (x n) (x n))) (K.mul c (K.mul (x n) (x n)))) := by rw [key]
        _ = _ := by lib_ring

theorem tele_fwd (g : Nat → R) : ∀ n, sumN K (fun j => K.add (g (j + 1)) (K.neg (g j))) n = K.add (g n) (K.neg (g 0))
  | 0 => by show K.zero = K.add (g 0) (K.neg (g 0)); lib_ring
  | n + 1 => by
    show K.add (sumN K (fun j => K.add (g (j + 1)) (K.neg (g j))) n) (K.add (g (n + 1)) (K.neg (g n)))
      = K.add (g (n + 1)) (K.neg (g 0))
    rw [tele_fwd g n]; lib_ring

theorem sumN_add3 (f g h : Nat → R) : ∀ n,
    K.add (K.add (sumN K f n) (sumN K g n)) (sumN K h n) = sumN K (fun j => K.add (K.add (f j) (g j)) (h j)) n
  | 0 => by show K.add (K.add K.zero K.zero) K.zero = K.zero; lib_ring
  | n + 1 => by
    show K.add (K.add (K.add (sumN K f n) (f n)) (K.add (sumN K g n) (g n))) (K.add (sumN K h n) (h n))
      = K.add (sumN K (fun j => K.add (K.add (f j) (g j)) (h j)) n) (K.add (K.add (f n) (g n)) (h n))
    rw [← sumN_add3 f g h n]; lib_ring

/-- one mode: |a_n − a_0|² ≤ n Σ_{j<n} |a_{j+1} − a_j|² -/
theorem mode_lipN (a : Nat → V3 R) (n : Nat) :
    Le K P (dot3 K (sub3 K (a n) (a 0)) (sub3 K (a n) (a 0)))
      (K.mul (castN K n) (sumN K (fun j => dot3 K (sub3 K (a (j + 1)) (a j)) (sub3 K (a (j + 1)) (a j))) n)) := by
  have cx := cs_sum K P (fun j => K.add (a (j + 1)).x (K.neg (a j).x)) n
  have cy := cs_sum K P (fun j => K.add (a (j + 1)).y (K.neg (a j).y)) n
  have cz := cs_sum K P (fun j => K.add (a (j + 1)).z (K.neg (a j).z)) n
  rw [tele_fwd K (fun j => (a j).x)] at cx
  rw [tele_fwd K (fun j => (a j).y)] at cy
  rw [tele_fwd K (fun j => (a j).z)] at cz
  have s := le_add' K P _ _ _ _ (le_add' K P _ _ _ _ cx cy) cz
  refine le_trans' K P _ _ _ s ⟨K.zero, P.nn_zero, ?_⟩
  have e := sumN_add3 K (fun j => K.mul (K.add (a (j + 1)).x (K.neg (a j).x)) (K.add (a (j + 1)).x (K.neg (a j).x)))
    (fun j => K.mul (K.add (a (j + 1)).y (K.neg (a j).y)) (K.add (a (j + 1)).y (K.neg (a j).y)))
    (fun j => K.mul (K.add (a (j + 1)).z (K.neg (a j).z)) (K.add (a (j + 1)).z (K.neg (a j).z))) n
  show K.add (K.add (K.add (K.mul (castN K n) _) (K.mul (castN K n) _)) (K.mul (castN K n) _)) K.zero = K.mul (castN K n) _
  rw [add_zero', ← K.distrib, ← K.distrib, e]
  rfl

theorem lsum_sumN {I : Type} (f : I → Nat → R) (l : List I) : ∀ n,
    lsum K (fun r => sumN K (f r) n) l = sumN K (fun j => lsum K (fun r => f r j) l) n
  | 0 => lsum_zero K l
  | n + 1 => by
    show lsum K (fun r => K.add (sumN K (f r) n) (f r n)) l = K.add (sumN K (fun j => lsum K (fun r => f r j) l) n) (lsum K (fun r => f r n) l)
    rw [lsum_add, lsum_sumN f l n]

/-- Σ_r |a_{n,r} − a_{0,r}|² ≤ n · Σ_{j<n} Σ_r |a_{j+1,r} − a_{j,r}|² -/
theorem lip_n {I : Type} (l : List I) (a : Nat → I → V3 R) (n : Nat) :
    Le K P (lsum K (fun r => dot3 K (sub3 K (a n r) (a 0 r)) (sub3 K (a n r) (a 0 r))) l)
      (K.mul (castN K n) (sumN K (fun j => lsum K (fun r => dot3 K (sub3 K (a (j + 1) r) (a j r)) (sub3 K (a (j + 1) r) (a j r))) l) n)) := by
  have t := lsum_le K P _ _ (fun r => mode_lipN K P (fun j => a j r) n) l
  rw [lsum_mul_left, lsum_sumN K (fun r j => dot3 K (sub3 K (a (j + 1) r) (a j r)) (sub3 K (a (j + 1) r) (a j r))) l n] at t
  exact t

end Gen

end TimeLipN

#print axioms TimeLipN.sq_dev
#print axioms TimeLipN.cs_sum
#print axioms TimeLipN.tele_fwd
#print axioms TimeLipN.mode_lipN
#print axioms TimeLipN.sumN_sq_nn
#print axioms TimeLipN.sumN_add3
#print axioms TimeLipN.lsum_sumN
#print axioms TimeLipN.lip_n
