/-
  ym/Bonf3 — T45, G56e-4b: third-order Bonferroni lower bound for powers in [0,1]:
      y^n ≥ 1 − n·x + C(n,2)·x² − C(n,3)·x³,      x = 1 − y,  0 ≤ y
  with C(n,2), C(n,3) given by the subtraction-free recursions b2 (n+1) = b2 n + n, b3 (n+1) = b3 n + b2 n.
  Proof: f(n+1) = y·f(n) + C(n,3)·x⁴.  (Replaces Bernoulli 1 − y^{4e} ≤ 4e(1−y), whose loss eats the whole
  boundary margin 1/2 of comparison (B); see OPEN_LEMMAS G56e-4b.)
  Lean 4 core only, no axioms.
-/
import ym.DiagStep
import ym.HeatGoodL
import ym.TeleAM
import ym.RingZ

namespace Bonf3

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def b2 : Nat → Nat
  | 0 => 0
  | n + 1 => b2 n + n

def b3 : Nat → Nat
  | 0 => 0
  | n + 1 => b3 n + b2 n

/-- the cubic Bonferroni polynomial 1 − n x + C(n,2) x² − C(n,3) x³ -/
def T3 (y : R) (n : Nat) : R :=
  K.add (K.add (K.add K.one (K.neg (K.mul (cN K n) (K.add K.one (K.neg y)))))
      (K.mul (cN K (b2 n)) (K.mul (K.add K.one (K.neg y)) (K.add K.one (K.neg y)))))
    (K.neg (K.mul (cN K (b3 n)) (K.mul (K.add K.one (K.neg y)) (K.mul (K.add K.one (K.neg y)) (K.add K.one (K.neg y))))))

theorem bon3 (h1 : O.le K.zero K.one) (y : R) (hy0 : O.le K.zero y) :
    ∀ n, O.le K.zero (K.add (pwR K y n) (K.neg (T3 K y n)))
  | 0 => by
    refine N0Close.le_eq K O _ _ ?_
    show K.zero = K.add K.one (K.neg (K.add (K.add (K.add K.one (K.neg (K.mul (cN K 0) (K.add K.one (K.neg y)))))
      (K.mul (cN K 0) (K.mul (K.add K.one (K.neg y)) (K.add K.one (K.neg y)))))
      (K.neg (K.mul (cN K 0) (K.mul (K.add K.one (K.neg y)) (K.mul (K.add K.one (K.neg y)) (K.add K.one (K.neg y))))))))
    have c0 : cN K 0 = K.zero := rfl
    rw [c0]; lib_ring
  | n + 1 => by
    have ih := bon3 h1 y hy0 n
    have x2 := O.mul_nonneg _ _ (TeleAM.sq_nn K O K.one y) (TeleAM.sq_nn K O K.one y)
    have t := HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ hy0 ih)
      (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 (b3 n)) x2)
    refine O.le_trans _ _ _ t (N0Close.le_eq K O _ _ ?_)
    unfold T3
    show _ = K.add (K.mul (pwR K y n) y) (K.neg (K.add (K.add (K.add K.one (K.neg (K.mul (cN K (n + 1)) (K.add K.one (K.neg y)))))
      (K.mul (cN K (b2 n + n)) (K.mul (K.add K.one (K.neg y)) (K.add K.one (K.neg y)))))
      (K.neg (K.mul (cN K (b3 n + b2 n)) (K.mul (K.add K.one (K.neg y)) (K.mul (K.add K.one (K.neg y)) (K.add K.one (K.neg y))))))))
    rw [SU2Char.cN_add K (b2 n) n, SU2Char.cN_add K (b3 n) (b2 n), SU2Char.cN_add K n 1]
    have c1 : cN K 1 = K.one := by unfold cN; lib_ring
    rw [c1]
    generalize pwR K y n = P; generalize cN K n = m; generalize cN K (b2 n) = u; generalize cN K (b3 n) = v
    ring_z

end Bonf3

#print axioms Bonf3.bon3
