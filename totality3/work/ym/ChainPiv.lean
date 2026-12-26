/-
  ym/ChainPiv — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 8): the quadratic form of a periodic chain as a sum of
  squares, and the product of its pivots.
  The chain has the sites 0, …, k and the site k + 1 is the site 0; its form is Σ (x_{j+1} − x_j)² + m Σ x_j².
    U         U 0 = 0, U 1 = 1, U (j+2) = (2+m) U (j+1) − U j;  v j is the reciprocal of U j (given, for j ≥ 1)
    ch_U      the trace of ym/GaussLoss is U (n+2) − U n
    open_sq   the form of the open chain = Σ of squares with the pivots U(j+1)/U(j) + a form in the two end points
    per_sq    **the form of the periodic chain = Σ of the same squares + (dt(k+1)/U(k+1)) x_0²**
    piv       **the product of all the pivots is dt(k+1)**
  So dt(n) is the product of the pivots when the sites 1, …, k, 0 are eliminated one after the other, which is what a Gaussian integral over
  the chain sees; this closes for the periodic circle the point left open in ym/CircDbl.  No integral is taken here.
  Over every commutative ring.  Lean 4 core only, no axioms.
-/
import ym.GaussLoss

namespace ChainPiv

open YMChain QBinom UVRec GaussLoss

variable {R : Type} (K : DetChain.CRing R)

def U (m : R) : Nat → R
  | 0 => K.zero
  | 1 => K.one
  | n + 2 => K.add (K.mul (K.add (tw K) m) (U m (n + 1))) (K.neg (U m n))

theorem ch_U (m : R) : ∀ n, cs K m (n + 1) = K.add (U K m (n + 2)) (K.neg (U K m n)) ∧ cs K m (n + 2) = K.add (U K m (n + 3)) (K.neg (U K m (n + 1)))
  | 0 => by
    constructor
    · show K.add (tw K) m = K.add (K.add (K.mul (K.add (tw K) m) K.one) (K.neg K.zero)) (K.neg K.zero)
      generalize tw K = t
      lib_ring
    · show K.add (K.mul (K.add (tw K) m) (K.add (tw K) m)) (K.neg (tw K)) =
        K.add (K.add (K.mul (K.add (tw K) m) (K.add (K.mul (K.add (tw K) m) K.one) (K.neg K.zero))) (K.neg K.one)) (K.neg K.one)
      unfold tw
      lib_ring
  | n + 1 => by
    obtain ⟨a, b⟩ := ch_U m n
    refine ⟨b, ?_⟩
    show K.add (K.mul (K.add (tw K) m) (cs K m (n + 2))) (K.neg (cs K m (n + 1))) =
      K.add (K.add (K.mul (K.add (tw K) m) (U K m (n + 3))) (K.neg (U K m (n + 2)))) (K.neg (K.add (K.mul (K.add (tw K) m) (U K m (n + 1))) (K.neg (U K m n))))
    rw [a, b]
    generalize U K m (n + 3) = d
    generalize U K m (n + 2) = c
    generalize U K m (n + 1) = b
    generalize U K m n = a
    generalize K.add (tw K) m = t
    lib_ring

/-- the discrete Wronskian -/
theorem wr (m : R) : ∀ n, K.add (K.mul (U K m (n + 1)) (U K m (n + 1))) (K.neg (K.mul (U K m (n + 2)) (U K m n))) = K.one
  | 0 => by
    show K.add (K.mul K.one K.one) (K.neg (K.mul (U K m 2) K.zero)) = K.one
    generalize U K m 2 = a
    lib_ring
  | n + 1 => by
    rw [← wr m n]
    show K.add (K.mul (U K m (n + 2)) (U K m (n + 2))) (K.neg (K.mul (K.add (K.mul (K.add (tw K) m) (U K m (n + 2))) (K.neg (U K m (n + 1)))) (U K m (n + 1)))) =
      K.add (K.mul (U K m (n + 1)) (U K m (n + 1))) (K.neg (K.mul (U K m (n + 2)) (U K m n)))
    have e : U K m (n + 2) = K.add (K.mul (K.add (tw K) m) (U K m (n + 1))) (K.neg (U K m n)) := rfl
    rw [e]
    generalize U K m (n + 1) = b
    generalize U K m n = a
    generalize K.add (tw K) m = t
    lib_ring

def sqr (x : R) : R := K.mul x x
/-- the form left at the two end points -/
def rest (u0 u1 v1 y z : R) : R := K.mul v1 (K.add (K.mul (K.add u1 (K.neg u0)) (K.add (sqr K y) (sqr K z))) (K.neg (K.add (K.mul y z) (K.mul y z))))

/-- **one elimination** -/
theorem alg (m u0 u1 u2 v1 v2 y w z : R) (h1 : K.mul u1 v1 = K.one) (h2 : K.mul u2 v2 = K.one) (h3 : u2 = K.add (K.mul (K.add (tw K) m) u1) (K.neg u0))
    (h4 : K.add (K.mul u1 u1) (K.neg (K.mul u2 u0)) = K.one) :
    K.add (rest K u0 u1 v1 y z) (K.add (K.mul m (sqr K y)) (sqr K (K.add w (K.neg y)))) =
      K.add (K.mul (K.mul u2 v1) (sqr K (K.add y (K.neg (K.mul v2 (K.add (K.mul u1 w) z)))))) (rest K u1 u2 v2 w z) := by
  have f4 : K.mul u2 v1 = K.add (K.add (tw K) m) (K.neg (K.mul u0 v1)) := by
    have e : K.mul u2 v1 = K.add (K.mul (K.add (tw K) m) (K.mul u1 v1)) (K.neg (K.mul u0 v1)) := by
      rw [h3]
      generalize K.add (tw K) m = t
      lib_ring
    rw [e, h1]
    generalize K.add (tw K) m = t
    lib_ring
  have f3 : K.mul u1 v2 = K.add (K.mul u0 v1) (K.mul v1 v2) := by
    have a : K.mul u1 v2 = K.mul (K.mul u1 v1) (K.mul u1 v2) := by
      rw [h1, K.one_mul]
    have b : K.mul u0 v1 = K.mul (K.mul u2 v2) (K.mul u0 v1) := by
      rw [h2, K.one_mul]
    have c : K.mul (K.mul u1 v1) (K.mul u1 v2) = K.add (K.mul (K.mul u2 v2) (K.mul u0 v1)) (K.mul (K.add (K.mul u1 u1) (K.neg (K.mul u2 u0))) (K.mul v1 v2)) := by
      lib_ring
    rw [h4, ← a, ← b, K.one_mul] at c
    exact c
  have l : K.add (rest K u0 u1 v1 y z) (K.add (K.mul m (sqr K y)) (sqr K (K.add w (K.neg y)))) =
      K.add (K.add (K.mul (K.add (K.mul u1 v1) (K.neg (K.mul u0 v1))) (K.add (sqr K y) (sqr K z))) (K.neg (K.mul v1 (K.add (K.mul y z) (K.mul y z)))))
        (K.add (K.mul m (sqr K y)) (sqr K (K.add w (K.neg y)))) := by
    unfold rest sqr
    lib_ring
  have r : K.add (K.mul (K.mul u2 v1) (sqr K (K.add y (K.neg (K.mul v2 (K.add (K.mul u1 w) z)))))) (rest K u1 u2 v2 w z) =
      K.add (K.add (K.add (K.mul (K.mul u2 v1) (sqr K y)) (K.neg (K.mul (K.mul (K.mul u2 v2) (K.mul u1 v1)) (K.add (K.mul y w) (K.mul y w)))))
          (K.neg (K.mul (K.mul (K.mul u2 v2) v1) (K.add (K.mul y z) (K.mul y z)))))
        (K.add (K.add (K.add (K.mul (K.mul (K.mul u2 v2) (K.mul u1 v1)) (K.mul (K.mul u1 v2) (sqr K w))) (K.mul (K.mul (K.mul u2 v2) (K.mul u1 v1)) (K.mul v2 (K.add (K.mul w z) (K.mul w z)))))
            (K.mul (K.mul (K.mul u2 v2) (K.mul v1 v2)) (sqr K z)))
          (K.add (K.mul (K.add (K.mul u2 v2) (K.neg (K.mul u1 v2))) (K.add (sqr K w) (sqr K z))) (K.neg (K.mul v2 (K.add (K.mul w z) (K.mul w z)))))) := by
    unfold rest sqr
    lib_ring
  rw [l, r, h2, h1, f4, f3]
  generalize K.mul u0 v1 = p
  unfold sqr tw
  lib_ring

section
variable (m : R) (v : Nat → R) (hv : ∀ j, K.mul (U K m (j + 1)) (v (j + 1)) = K.one) (x : Nat → R)

/-- the open chain from 0 to k + 1 -/
def opn : Nat → R
  | 0 => sqr K (K.add (x 1) (K.neg (x 0)))
  | k + 1 => K.add (opn k) (K.add (K.mul m (sqr K (x (k + 1)))) (sqr K (K.add (x (k + 2)) (K.neg (x (k + 1))))))

/-- the squares -/
def sqs : Nat → R
  | 0 => K.zero
  | k + 1 => K.add (sqs k) (K.mul (K.mul (U K m (k + 2)) (v (k + 1))) (sqr K (K.add (x (k + 1)) (K.neg (K.mul (v (k + 2)) (K.add (K.mul (U K m (k + 1)) (x (k + 2))) (x 0)))))))

include hv in
theorem open_sq : ∀ k, opn K m x k = K.add (sqs K m v x k) (rest K (U K m k) (U K m (k + 1)) (v (k + 1)) (x (k + 1)) (x 0))
  | 0 => by
    have a : v 1 = K.one := by
      have h := hv 0
      rw [show U K m (0 + 1) = K.one from rfl, K.one_mul] at h
      exact h
    show sqr K (K.add (x 1) (K.neg (x 0))) = K.add K.zero (rest K K.zero K.one (v 1) (x 1) (x 0))
    rw [a]
    unfold rest sqr
    generalize x 1 = p
    generalize x 0 = q
    lib_ring
  | k + 1 => by
    have i := open_sq k
    have g := alg K m _ _ _ _ _ (x (k + 1)) (x (k + 2)) (x 0) (hv k) (hv (k + 1)) rfl (wr K m k)
    show K.add (opn K m x k) _ = K.add (K.add (sqs K m v x k) _) _
    rw [i]
    have s : ∀ a b c d e : R, K.add b c = K.add d e → K.add (K.add a b) c = K.add (K.add a d) e := fun a b c d e h => by
      have p : K.add (K.add a b) c = K.add a (K.add b c) := by lib_ring
      rw [p, h]
      lib_ring
    exact s _ _ _ _ _ g

/-- the periodic chain with k + 1 sites -/
def per (k : Nat) : R := K.add (opn K m x k) (K.mul m (sqr K (x (k + 1))))

include hv in
/-- **the periodic chain as a sum of squares** -/
theorem per_sq (k : Nat) (hx : x (k + 1) = x 0) : per K m x k = K.add (sqs K m v x k) (K.mul (K.mul (dt K m (k + 1)) (v (k + 1))) (sqr K (x 0))) := by
  unfold per dt
  rw [open_sq K m v hv x k, hx, (ch_U K m k).1]
  have h := hv k
  have e : U K m (k + 2) = K.add (K.mul (K.add (tw K) m) (U K m (k + 1))) (K.neg (U K m k)) := rfl
  rw [e]
  generalize sqs K m v x k = s
  generalize U K m (k + 1) = b at h ⊢
  generalize U K m k = a
  generalize v (k + 1) = c at h ⊢
  generalize x 0 = z
  have q : K.mul m (sqr K z) = K.mul (K.mul b c) (K.mul m (sqr K z)) := by rw [h, K.one_mul]
  rw [q]
  unfold rest sqr tw
  lib_ring

/-- the product of the pivots of the squares -/
def pv : Nat → R
  | 0 => K.one
  | k + 1 => K.mul (pv k) (K.mul (U K m (k + 2)) (v (k + 1)))

include hv in
theorem pv_eq : ∀ k, pv K m v k = U K m (k + 1)
  | 0 => rfl
  | k + 1 => by
    show K.mul (pv K m v k) (K.mul (U K m (k + 2)) (v (k + 1))) = _
    rw [pv_eq k]
    have h := hv k
    have e : K.mul (U K m (k + 1)) (K.mul (U K m (k + 2)) (v (k + 1))) = K.mul (K.mul (U K m (k + 1)) (v (k + 1))) (U K m (k + 2)) := by
      generalize U K m (k + 1) = a
      generalize U K m (k + 2) = b
      generalize v (k + 1) = c
      lib_ring
    rw [e, h, K.one_mul]

include hv in
/-- **the product of all the pivots** -/
theorem piv (k : Nat) : K.mul (pv K m v k) (K.mul (dt K m (k + 1)) (v (k + 1))) = dt K m (k + 1) := by
  rw [pv_eq K m v hv k]
  have h := hv k
  generalize dt K m (k + 1) = d
  have e : K.mul (U K m (k + 1)) (K.mul d (v (k + 1))) = K.mul (K.mul (U K m (k + 1)) (v (k + 1))) d := by
    generalize U K m (k + 1) = a
    generalize v (k + 1) = c
    lib_ring
  rw [e, h, K.one_mul]

end

end ChainPiv

#print axioms ChainPiv.ch_U
#print axioms ChainPiv.alg
#print axioms ChainPiv.open_sq
#print axioms ChainPiv.per_sq
#print axioms ChainPiv.piv
