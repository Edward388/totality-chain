/-
  ym/QuadSwap — T45, CL1-b3 (Band0, region of BandP, step 47m-10n): the exchange of the ends of two paths for a quadratic action, exactly.
  One mode: a step costs s(x,y) = κ (x - y)² + μ (x² + y²).  h_t is a classical solution (El), p_t its momentum.  The two paths are shifted by h_t and - h_t.
    mom      the momentum at the next time from the same step
    step     **the change of the two actions in one step is (x - x' + h_t) p_t - (y - y' + h_(t+1)) p_(t+1)**
    total    so over all steps only the two end times are left
    ends     **with h_0 = 0 and the ends exchanged, X_T + h_T = X'_T, the whole change is (X_0 - X'_0) p_0**
  So the cross ratio of the kernel of one mode is exp(- (y - o) p_0), p_0 the momentum at the first time of the classical path from 0 to z0 - z; no Gaussian integral is
  used.  This is the weight E of ym/EndSwap with constants c_t = 1.  Identities in a commutative ring, for one mode; a sum of modes adds them.
  Not said here: the size of p_0, and the terms of higher order of the action of the box.  Lean 4 core only, no axioms.
-/
import ym.EndSwap

namespace QuadSwap

variable {R : Type} (K : DetChain.CRing R) (κ μ : R) (h : Nat → R)

/-- the difference -/
def sb (a b : R) : R := K.add a (K.neg b)

/-- the cost of one step -/
def s (x y : R) : R := K.add (K.mul κ (K.mul (sb K x y) (sb K x y))) (K.mul μ (K.add (K.mul x x) (K.mul y y)))

/-- the momentum -/
def p (t : Nat) : R := K.add (K.add (K.mul κ (sb K (h t) (h (t + 1)))) (K.mul μ (h t))) (K.add (K.mul κ (sb K (h t) (h (t + 1)))) (K.mul μ (h t)))

/-- **the classical equation** -/
def El : Prop := ∀ t, K.add (K.mul κ (sb K (sb K (h (t + 1)) (h (t + 2))) (sb K (h t) (h (t + 1))))) (K.add (K.mul μ (h (t + 1))) (K.mul μ (h (t + 1)))) = K.zero

theorem mom (E : El K κ μ h) (t : Nat) : p K κ μ h (t + 1) =
    K.add (sb K (K.mul κ (sb K (h t) (h (t + 1)))) (K.mul μ (h (t + 1)))) (sb K (K.mul κ (sb K (h t) (h (t + 1)))) (K.mul μ (h (t + 1)))) := by
  refine Eq.trans (b := K.add (K.add (sb K (K.mul κ (sb K (h t) (h (t + 1)))) (K.mul μ (h (t + 1)))) (sb K (K.mul κ (sb K (h t) (h (t + 1)))) (K.mul μ (h (t + 1)))))
    (K.add (K.add (K.mul κ (sb K (sb K (h (t + 1)) (h (t + 2))) (sb K (h t) (h (t + 1))))) (K.add (K.mul μ (h (t + 1))) (K.mul μ (h (t + 1)))))
      (K.add (K.mul κ (sb K (sb K (h (t + 1)) (h (t + 2))) (sb K (h t) (h (t + 1))))) (K.add (K.mul μ (h (t + 1))) (K.mul μ (h (t + 1))))))) ?_ ?_
  · unfold p sb
    show K.add (K.add (K.mul κ (K.add (h (t + 1)) (K.neg (h (t + 2))))) (K.mul μ (h (t + 1)))) (K.add (K.mul κ (K.add (h (t + 1)) (K.neg (h (t + 2))))) (K.mul μ (h (t + 1)))) = _
    generalize h (t + 1) = x1
    generalize h (t + 2) = x2
    generalize h t = x3
    lib_ring
  · rw [E t]
    generalize sb K (K.mul κ (sb K (h t) (h (t + 1)))) (K.mul μ (h (t + 1))) = x1
    lib_ring

/-- the change of the two actions in one step -/
def ch (t : Nat) (x x' y y' : R) : R :=
  sb K (K.add (s K κ μ (K.add x (h t)) (K.add y (h (t + 1)))) (s K κ μ (sb K x' (h t)) (sb K y' (h (t + 1))))) (K.add (s K κ μ x y) (s K κ μ x' y'))

/-- the term at one time -/
def bt (t : Nat) (x x' : R) : R := K.mul (K.add (sb K x x') (h t)) (p K κ μ h t)

/-- **one step** -/
theorem step (E : El K κ μ h) (t : Nat) (x x' y y' : R) : ch K κ μ h t x x' y y' = sb K (bt K κ μ h t x x') (bt K κ μ h (t + 1) y y') := by
  unfold bt
  rw [mom K κ μ h E t]
  unfold ch p s sb
  generalize h t = x1
  generalize h (t + 1) = x2
  lib_ring

/-- the change over the first n + 1 steps -/
def Ch (X X' : Nat → R) : Nat → R
  | 0 => ch K κ μ h 0 (X 0) (X' 0) (X 1) (X' 1)
  | n + 1 => K.add (Ch X X' n) (ch K κ μ h (n + 1) (X (n + 1)) (X' (n + 1)) (X (n + 2)) (X' (n + 2)))

/-- **all steps** -/
theorem total (E : El K κ μ h) (X X' : Nat → R) : ∀ n, Ch K κ μ h X X' n = sb K (bt K κ μ h 0 (X 0) (X' 0)) (bt K κ μ h (n + 1) (X (n + 1)) (X' (n + 1)))
  | 0 => step K κ μ h E 0 _ _ _ _
  | n + 1 => by
    show K.add (Ch K κ μ h X X' n) (ch K κ μ h (n + 1) (X (n + 1)) (X' (n + 1)) (X (n + 2)) (X' (n + 2))) = _
    rw [total E X X' n, step K κ μ h E (n + 1)]
    generalize bt K κ μ h (n + 1) (X (n + 1)) (X' (n + 1)) = x1
    generalize bt K κ μ h 0 (X 0) (X' 0) = x2
    show K.add (sb K x2 x1) (sb K x1 (bt K κ μ h (n + 2) (X (n + 2)) (X' (n + 2)))) = sb K x2 (bt K κ μ h (n + 2) (X (n + 2)) (X' (n + 2)))
    generalize bt K κ μ h (n + 2) (X (n + 2)) (X' (n + 2)) = x3
    unfold sb
    lib_ring

/-- **the ends exchanged** -/
theorem ends (E : El K κ μ h) (X X' : Nat → R) (n : Nat) (h0 : h 0 = K.zero) (hT : K.add (X (n + 1)) (h (n + 1)) = X' (n + 1)) :
    Ch K κ μ h X X' n = K.mul (sb K (X 0) (X' 0)) (p K κ μ h 0) := by
  rw [total K κ μ h E X X' n]
  unfold bt
  rw [h0, ← hT]
  generalize p K κ μ h 0 = x1
  generalize p K κ μ h (n + 1) = x2
  generalize X (n + 1) = x3
  generalize h (n + 1) = x4
  generalize X 0 = x5
  generalize X' 0 = x6
  unfold sb
  lib_ring

end QuadSwap
#print axioms QuadSwap.mom
#print axioms QuadSwap.step
#print axioms QuadSwap.total
#print axioms QuadSwap.ends
