/-
  ym/RingDet — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 3): the quadratic form of a closed chain with
  a phase, by completing the squares, and the product of its pivots.
  A field (a_i, b_i) with two components on a chain of n = N + 1 sites with mass m, closed by the rotation (co, si):
  (a_n, b_n) = (co a_0 − si b_0, si a_0 + co b_0).  With v_0 = 0, v_1 = 1, v_{k+2} = (2 + m) v_{k+1} − v_k and r_k = 1/v_k:
    cas      v_{k+1}² − v_k v_{k+2} = 1
    ch_v     the trace c_{n} of ym/GaussLoss is v_{n+1} − v_{n−1}
    open_f   the form of the open chain is a sum of squares, each in a_k with the later variables shifted, plus a form in a_0 and a_n
    ring     **Σ_i |φ_{i+1} − φ_i|² + m |φ_i|² = Σ_{0<k<n} p_k |φ_k − …|² + P (a_0² + b_0²)**, the changes of variables triangular
    pivots   **(p_1 ⋯ p_{n−1}) · P = dt m n + (2 − 2 co)**
  So the pivots of one component have the product dt m n + τ, τ = 2 − 2 cos θ, which is the number used in ym/TwistDet.  That a Gaussian integral
  is given by the product of the pivots is not stated here.
  Over every commutative ring in which the v_k are invertible.  Lean 4 core only, no axioms.
-/
import ym.TwistDet

namespace RingDet

open YMChain QBinom UVRec GaussLoss

variable {R : Type} (K : DetChain.CRing R)

/-- the minors of the open chain -/
def vv (x : R) : Nat → R
  | 0 => K.zero
  | 1 => K.one
  | n + 2 => K.add (K.mul x (vv x (n + 1))) (K.neg (vv x n))

theorem cas (x : R) : ∀ n, K.add (K.mul (vv K x (n + 1)) (vv K x (n + 1))) (K.neg (K.mul (vv K x n) (vv K x (n + 2)))) = K.one
  | 0 => by
    show K.add (K.mul K.one K.one) (K.neg (K.mul K.zero (vv K x 2))) = K.one
    generalize vv K x 2 = y
    lib_ring
  | n + 1 => by
    have h := cas x n
    refine Eq.trans ?_ h
    show K.add (K.mul (K.add (K.mul x (vv K x (n + 1))) (K.neg (vv K x n))) (K.add (K.mul x (vv K x (n + 1))) (K.neg (vv K x n))))
      (K.neg (K.mul (vv K x (n + 1)) (K.add (K.mul x (K.add (K.mul x (vv K x (n + 1))) (K.neg (vv K x n)))) (K.neg (vv K x (n + 1)))))) =
      K.add (K.mul (vv K x (n + 1)) (vv K x (n + 1))) (K.neg (K.mul (vv K x n) (K.add (K.mul x (vv K x (n + 1))) (K.neg (vv K x n)))))
    generalize vv K x (n + 1) = y
    generalize vv K x n = z
    lib_ring

/-- **the traces by the minors** -/
theorem ch_v (x : R) : ∀ n, ch K x (n + 1) = K.add (vv K x (n + 2)) (K.neg (vv K x n)) ∧ ch K x (n + 2) = K.add (vv K x (n + 3)) (K.neg (vv K x (n + 1)))
  | 0 => by
    constructor
    · show x = K.add (K.add (K.mul x K.one) (K.neg K.zero)) (K.neg K.zero)
      lib_ring
    · show K.add (K.mul x x) (K.neg (K.add K.one K.one)) = K.add (K.add (K.mul x (K.add (K.mul x K.one) (K.neg K.zero))) (K.neg K.one)) (K.neg K.one)
      lib_ring
  | n + 1 => by
    obtain ⟨a, b⟩ := ch_v x n
    refine ⟨b, ?_⟩
    show K.add (K.mul x (ch K x (n + 2))) (K.neg (ch K x (n + 1))) = K.add (K.add (K.mul x (vv K x (n + 3))) (K.neg (vv K x (n + 2)))) (K.neg (K.add (K.mul x (vv K x (n + 1))) (K.neg (vv K x n))))
    rw [a, b]
    generalize vv K x (n + 3) = y3
    generalize vv K x (n + 2) = y2
    generalize vv K x (n + 1) = y1
    generalize vv K x n = y0
    lib_ring

section
variable (x : R) (r : Nat → R) (hr : ∀ k, K.mul (vv K x (k + 1)) (r (k + 1)) = K.one)

/-- the pivot of the site k + 1 -/
def pv (k : Nat) : R := K.mul (vv K x (k + 2)) (r (k + 1))
/-- its inverse -/
def wv (k : Nat) : R := K.mul (vv K x k) (r (k + 1))

/-- the squares of the sites 1, …, N -/
def sqs (a : Nat → R) : Nat → R
  | 0 => K.zero
  | k + 1 => K.add (sqs a k) (K.mul (pv K x r k) (K.mul (K.add (a (k + 1)) (K.neg (K.mul (wv K x r (k + 1)) (K.add (a (k + 2)) (K.mul (a 0) (r (k + 1)))))))
      (K.add (a (k + 1)) (K.neg (K.mul (wv K x r (k + 1)) (K.add (a (k + 2)) (K.mul (a 0) (r (k + 1)))))))))

/-- the form of the open chain 0, …, N + 1 -/
def op (a : Nat → R) : Nat → R
  | 0 => K.add (K.mul x (K.mul (a 0) (a 0))) (K.neg (K.mul (tw K) (K.mul (a 0) (a 1))))
  | k + 1 => K.add (op a k) (K.add (K.mul x (K.mul (a (k + 1)) (a (k + 1)))) (K.neg (K.mul (tw K) (K.mul (a (k + 1)) (a (k + 2))))))

/-- the rest at the two ends -/
def en (a : Nat → R) (N : Nat) : R := K.add (K.mul (K.add x (K.neg (wv K x r N))) (K.mul (a 0) (a 0)))
  (K.neg (K.add (K.mul (wv K x r N) (K.mul (a (N + 1)) (a (N + 1)))) (K.mul (tw K) (K.mul (r (N + 1)) (K.mul (a 0) (a (N + 1)))))))

/-- the algebra of one step -/
theorem alg (p w w' ρ ρ' a b c : R) (e1 : K.mul p w = K.one) (e2 : K.mul w ρ = ρ') (e3 : K.add (K.mul ρ' ρ) w' = w) (e4 : K.add p w' = x) :
    K.add (K.mul p (K.mul (K.add a (K.neg (K.mul w (K.add b (K.mul c ρ))))) (K.add a (K.neg (K.mul w (K.add b (K.mul c ρ)))))))
      (K.add (K.mul (K.add x (K.neg w)) (K.mul c c)) (K.neg (K.add (K.mul w (K.mul b b)) (K.mul (tw K) (K.mul ρ' (K.mul c b)))))) =
    K.add (K.add (K.mul (K.add x (K.neg w')) (K.mul c c)) (K.neg (K.add (K.mul w' (K.mul a a)) (K.mul (tw K) (K.mul ρ (K.mul c a))))))
      (K.add (K.mul x (K.mul a a)) (K.neg (K.mul (tw K) (K.mul a b)))) := by
  have z1 : K.add (K.mul p w) (K.neg K.one) = K.zero := by
    rw [e1]
    lib_ring
  have z2 : K.add (K.mul w ρ) (K.neg ρ') = K.zero := by
    rw [e2]
    lib_ring
  have z3 : K.add (K.add (K.mul ρ' ρ) w') (K.neg w) = K.zero := by
    rw [e3]
    lib_ring
  have z4 : K.add (K.add p w') (K.neg x) = K.zero := by
    rw [e4]
    lib_ring
  have c0 : ∀ u v s t : R, K.add (K.mul K.zero u) (K.add (K.mul K.zero v) (K.add (K.mul K.zero s) (K.mul K.zero t))) = K.zero := fun u v s t => by lib_ring
  have c1 := c0 (K.add (K.mul w (K.mul (K.add b (K.mul c ρ)) (K.add b (K.mul c ρ)))) (K.neg (K.mul (tw K) (K.mul a (K.add b (K.mul c ρ))))))
    (K.add (K.mul (tw K) (K.mul b c)) (K.mul ρ (K.mul c c))) (K.mul c c) (K.mul a a)
  have g : ∀ X Y Z : R, K.add X (K.neg Y) = Z → Z = K.zero → X = Y := fun X Y Z h hz => by
    have e : X = K.add Y (K.add X (K.neg Y)) := by lib_ring
    rw [e, h, hz]
    lib_ring
  refine g _ _ (K.add (K.mul (K.add (K.mul p w) (K.neg K.one)) (K.add (K.mul w (K.mul (K.add b (K.mul c ρ)) (K.add b (K.mul c ρ)))) (K.neg (K.mul (tw K) (K.mul a (K.add b (K.mul c ρ)))))))
    (K.add (K.mul (K.add (K.mul w ρ) (K.neg ρ')) (K.add (K.mul (tw K) (K.mul b c)) (K.mul ρ (K.mul c c))))
      (K.add (K.mul (K.add (K.add (K.mul ρ' ρ) w') (K.neg w)) (K.mul c c)) (K.mul (K.add (K.add p w') (K.neg x)) (K.mul a a))))) ?_ ?_
  · unfold tw
    lib_ring
  · rw [z1, z2, z3, z4]
    exact c1

include hr in
theorem facts (k : Nat) : K.mul (pv K x r k) (wv K x r (k + 1)) = K.one ∧ K.mul (wv K x r (k + 1)) (r (k + 1)) = r (k + 2) ∧
    K.add (K.mul (r (k + 2)) (r (k + 1))) (wv K x r k) = wv K x r (k + 1) ∧ K.add (pv K x r k) (wv K x r k) = x := by
  have a := hr k
  have b : K.mul (vv K x (k + 2)) (r (k + 2)) = K.one := hr (k + 1)
  have c := cas K x k
  have d : vv K x (k + 2) = K.add (K.mul x (vv K x (k + 1))) (K.neg (vv K x k)) := rfl
  have g1 : K.mul (K.mul (vv K x (k + 2)) (r (k + 1))) (K.mul (vv K x (k + 1)) (r (k + 2))) = K.one := by
    have e : K.mul (K.mul (vv K x (k + 2)) (r (k + 1))) (K.mul (vv K x (k + 1)) (r (k + 2))) = K.mul (K.mul (vv K x (k + 1)) (r (k + 1))) (K.mul (vv K x (k + 2)) (r (k + 2))) := by lib_ring
    rw [e, a, b, K.one_mul]
  have g2 : K.mul (K.mul (vv K x (k + 1)) (r (k + 2))) (r (k + 1)) = r (k + 2) := by
    have e : K.mul (K.mul (vv K x (k + 1)) (r (k + 2))) (r (k + 1)) = K.mul (K.mul (vv K x (k + 1)) (r (k + 1))) (r (k + 2)) := by lib_ring
    rw [e, a, K.one_mul]
  have g3 : K.add (K.mul (r (k + 2)) (r (k + 1))) (K.mul (vv K x k) (r (k + 1))) = K.mul (vv K x (k + 1)) (r (k + 2)) := by
    generalize vv K x (k + 2) = v2 at b c
    generalize vv K x (k + 1) = v1 at a c ⊢
    generalize vv K x k = v0 at c ⊢
    generalize r (k + 2) = r2 at b ⊢
    generalize r (k + 1) = r1 at a ⊢
    have e1 : K.add (K.mul r2 r1) (K.mul v0 r1) = K.add (K.mul (K.mul r2 r1) K.one) (K.mul (K.mul v0 r1) K.one) := by lib_ring
    have e2 : K.add (K.mul (K.mul r2 r1) (K.add (K.mul v1 v1) (K.neg (K.mul v0 v2)))) (K.mul (K.mul v0 r1) (K.mul v2 r2)) = K.mul (K.mul v1 r1) (K.mul v1 r2) := by lib_ring
    rw [c, b, a, K.one_mul] at e2
    rw [e1]
    exact e2
  have g4 : K.add (K.mul (vv K x (k + 2)) (r (k + 1))) (K.mul (vv K x k) (r (k + 1))) = x := by
    have e : K.add (K.mul (vv K x (k + 2)) (r (k + 1))) (K.mul (vv K x k) (r (k + 1))) = K.mul x (K.mul (vv K x (k + 1)) (r (k + 1))) := by
      rw [d]
      lib_ring
    rw [e, a]
    lib_ring
  exact ⟨g1, g2, g3, g4⟩

include hr in
/-- **the open chain** -/
theorem open_f (a : Nat → R) : ∀ N, op K x a N = K.add (sqs K x r a N) (en K x r a N)
  | 0 => by
    have h : r 1 = K.one := by
      have h0 : K.mul K.one (r 1) = K.one := hr 0
      rw [K.one_mul] at h0
      exact h0
    show K.add (K.mul x (K.mul (a 0) (a 0))) (K.neg (K.mul (tw K) (K.mul (a 0) (a 1)))) =
      K.add K.zero (K.add (K.mul (K.add x (K.neg (K.mul K.zero (r 1)))) (K.mul (a 0) (a 0)))
        (K.neg (K.add (K.mul (K.mul K.zero (r 1)) (K.mul (a 1) (a 1))) (K.mul (tw K) (K.mul (r 1) (K.mul (a 0) (a 1)))))))
    rw [h]
    generalize tw K = t
    lib_ring
  | k + 1 => by
    obtain ⟨f1, f2, f3, f4⟩ := facts K x r hr k
    have s := alg K x (pv K x r k) (wv K x r (k + 1)) (wv K x r k) (r (k + 1)) (r (k + 2)) (a (k + 1)) (a (k + 2)) (a 0) f1 f2 f3 f4
    show K.add (op K x a k) _ = K.add (K.add (sqs K x r a k) _) (en K x r a (k + 1))
    rw [open_f a k]
    have as1 : ∀ p q s : R, K.add (K.add p q) s = K.add p (K.add q s) := fun p q s => by lib_ring
    rw [as1, as1]
    exact congrArg (K.add (sqs K x r a k)) s.symm

/-! ## the closed chain -/

/-- the last pivot -/
def Pl (co : R) (N : Nat) : R := K.add x (K.neg (K.add (K.mul (tw K) (wv K x r N)) (K.mul (tw K) (K.mul (r (N + 1)) co))))

include hr in
/-- the closed chain with a phase, two components -/
theorem closed (a b : Nat → R) (co si : R) (u : K.add (K.mul co co) (K.mul si si) = K.one) (N : Nat)
    (ea : a (N + 1) = K.add (K.mul co (a 0)) (K.neg (K.mul si (b 0)))) (eb : b (N + 1) = K.add (K.mul si (a 0)) (K.mul co (b 0))) :
    K.add (op K x a N) (op K x b N) = K.add (K.add (sqs K x r a N) (sqs K x r b N)) (K.mul (Pl K x r co N) (K.add (K.mul (a 0) (a 0)) (K.mul (b 0) (b 0)))) := by
  rw [open_f K x r hr a N, open_f K x r hr b N]
  have q : K.add (K.mul (a (N + 1)) (a (N + 1))) (K.mul (b (N + 1)) (b (N + 1))) = K.add (K.mul (a 0) (a 0)) (K.mul (b 0) (b 0)) := by
    rw [ea, eb]
    have e : K.add (K.mul (K.add (K.mul co (a 0)) (K.neg (K.mul si (b 0)))) (K.add (K.mul co (a 0)) (K.neg (K.mul si (b 0)))))
        (K.mul (K.add (K.mul si (a 0)) (K.mul co (b 0))) (K.add (K.mul si (a 0)) (K.mul co (b 0)))) =
        K.mul (K.add (K.mul co co) (K.mul si si)) (K.add (K.mul (a 0) (a 0)) (K.mul (b 0) (b 0))) := by lib_ring
    rw [e, u, K.one_mul]
  have c : K.add (K.mul (a 0) (a (N + 1))) (K.mul (b 0) (b (N + 1))) = K.mul co (K.add (K.mul (a 0) (a 0)) (K.mul (b 0) (b 0))) := by
    rw [ea, eb]
    lib_ring
  have e : K.add (en K x r a N) (en K x r b N) = K.add (K.mul (K.add x (K.neg (wv K x r N))) (K.add (K.mul (a 0) (a 0)) (K.mul (b 0) (b 0))))
      (K.neg (K.add (K.mul (wv K x r N) (K.add (K.mul (a (N + 1)) (a (N + 1))) (K.mul (b (N + 1)) (b (N + 1)))))
        (K.mul (tw K) (K.mul (r (N + 1)) (K.add (K.mul (a 0) (a (N + 1))) (K.mul (b 0) (b (N + 1)))))))) := by
    unfold en
    generalize wv K x r N = w
    generalize tw K = t
    lib_ring
  rw [q, c] at e
  have as2 : ∀ p q s t : R, K.add (K.add p q) (K.add s t) = K.add (K.add p s) (K.add q t) := fun p q s t => by lib_ring
  rw [as2, e]
  unfold Pl tw
  generalize wv K x r N = w
  lib_ring

/-- the product of the pivots of the sites 1, …, N -/
def pp : Nat → R
  | 0 => K.one
  | k + 1 => K.mul (pp k) (pv K x r k)

include hr in
theorem pp_v : ∀ N, pp K x r N = vv K x (N + 1)
  | 0 => rfl
  | k + 1 => by
    show K.mul (pp K x r k) (K.mul (vv K x (k + 2)) (r (k + 1))) = vv K x (k + 2)
    rw [pp_v k]
    have e : K.mul (vv K x (k + 1)) (K.mul (vv K x (k + 2)) (r (k + 1))) = K.mul (vv K x (k + 2)) (K.mul (vv K x (k + 1)) (r (k + 1))) := by lib_ring
    rw [e, hr k]
    lib_ring
end

/-- the form of the chain with mass m, sites 0, …, N -/
def fr (m : R) (a : Nat → R) : Nat → R
  | 0 => K.add (K.mul (K.add (a 1) (K.neg (a 0))) (K.add (a 1) (K.neg (a 0)))) (K.mul m (K.mul (a 0) (a 0)))
  | k + 1 => K.add (fr m a k) (K.add (K.mul (K.add (a (k + 2)) (K.neg (a (k + 1)))) (K.add (a (k + 2)) (K.neg (a (k + 1))))) (K.mul m (K.mul (a (k + 1)) (a (k + 1)))))

/-- the form by the open chain -/
theorem fr_op (m : R) (a : Nat → R) : ∀ N, fr K m a N = K.add (op K (K.add (tw K) m) a N) (K.add (K.mul (a (N + 1)) (a (N + 1))) (K.neg (K.mul (a 0) (a 0))))
  | 0 => by
    show K.add (K.mul (K.add (a 1) (K.neg (a 0))) (K.add (a 1) (K.neg (a 0)))) (K.mul m (K.mul (a 0) (a 0))) =
      K.add (K.add (K.mul (K.add (tw K) m) (K.mul (a 0) (a 0))) (K.neg (K.mul (tw K) (K.mul (a 0) (a 1))))) (K.add (K.mul (a 1) (a 1)) (K.neg (K.mul (a 0) (a 0))))
    unfold tw
    lib_ring
  | k + 1 => by
    show K.add (fr K m a k) _ = K.add (K.add (op K (K.add (tw K) m) a k) (K.add (K.mul (K.add (tw K) m) (K.mul (a (k + 1)) (a (k + 1)))) (K.neg (K.mul (tw K) (K.mul (a (k + 1)) (a (k + 2)))))))
      (K.add (K.mul (a (k + 2)) (a (k + 2))) (K.neg (K.mul (a 0) (a 0))))
    rw [fr_op m a k]
    generalize op K (K.add (tw K) m) a k = o
    unfold tw
    lib_ring

section
variable (m : R) (r : Nat → R) (hr : ∀ k, K.mul (vv K (K.add (tw K) m) (k + 1)) (r (k + 1)) = K.one)

include hr in
/-- **the form of the closed chain** -/
theorem ring (a b : Nat → R) (co si : R) (u : K.add (K.mul co co) (K.mul si si) = K.one) (N : Nat)
    (ea : a (N + 1) = K.add (K.mul co (a 0)) (K.neg (K.mul si (b 0)))) (eb : b (N + 1) = K.add (K.mul si (a 0)) (K.mul co (b 0))) :
    K.add (fr K m a N) (fr K m b N) = K.add (K.add (sqs K (K.add (tw K) m) r a N) (sqs K (K.add (tw K) m) r b N))
      (K.mul (Pl K (K.add (tw K) m) r co N) (K.add (K.mul (a 0) (a 0)) (K.mul (b 0) (b 0)))) := by
  rw [← closed K (K.add (tw K) m) r hr a b co si u N ea eb, fr_op, fr_op]
  have q : K.add (K.mul (a (N + 1)) (a (N + 1))) (K.mul (b (N + 1)) (b (N + 1))) = K.mul (K.add (K.mul co co) (K.mul si si)) (K.add (K.mul (a 0) (a 0)) (K.mul (b 0) (b 0))) := by
    rw [ea, eb]
    lib_ring
  rw [u, K.one_mul] at q
  have e : ∀ o o' x y z w : R, K.add (K.add o (K.add x (K.neg y))) (K.add o' (K.add z (K.neg w))) = K.add (K.add o o') (K.add (K.add x z) (K.neg (K.add y w))) := fun o o' x y z w => by lib_ring
  rw [e, q]
  generalize K.add (K.mul (a 0) (a 0)) (K.mul (b 0) (b 0)) = y
  generalize op K (K.add (tw K) m) a N = o
  generalize op K (K.add (tw K) m) b N = o'
  lib_ring

include hr in
/-- **the product of the pivots** -/
theorem pivots (co : R) (N : Nat) : K.mul (pp K (K.add (tw K) m) r N) (Pl K (K.add (tw K) m) r co N) = K.add (dt K m (N + 1)) (K.add (tw K) (K.neg (K.mul (tw K) co))) := by
  rw [pp_v K (K.add (tw K) m) r hr N]
  unfold Pl wv dt cs
  rw [(ch_v K (K.add (tw K) m) N).1]
  have h := hr N
  have d : vv K (K.add (tw K) m) (N + 2) = K.add (K.mul (K.add (tw K) m) (vv K (K.add (tw K) m) (N + 1))) (K.neg (vv K (K.add (tw K) m) N)) := rfl
  rw [d]
  generalize K.add (tw K) m = x at h ⊢
  have e : K.mul (vv K x (N + 1)) (K.add x (K.neg (K.add (K.mul (tw K) (K.mul (vv K x N) (r (N + 1)))) (K.mul (tw K) (K.mul (r (N + 1)) co))))) =
      K.add (K.mul x (vv K x (N + 1))) (K.neg (K.mul (K.mul (vv K x (N + 1)) (r (N + 1))) (K.add (K.mul (tw K) (vv K x N)) (K.mul (tw K) co)))) := by
    generalize tw K = t
    lib_ring
  rw [e, h]
  unfold tw
  generalize vv K x (N + 1) = y
  generalize vv K x N = z
  lib_ring
end

end RingDet
#print axioms RingDet.cas
#print axioms RingDet.ch_v
#print axioms RingDet.alg
#print axioms RingDet.facts
#print axioms RingDet.open_f
#print axioms RingDet.closed
#print axioms RingDet.pp_v
#print axioms RingDet.fr_op
#print axioms RingDet.ring
#print axioms RingDet.pivots
