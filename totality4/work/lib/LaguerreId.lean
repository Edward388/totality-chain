/-
  lib/LaguerreId.lean — T46 shared library: the Laguerre identity for f(y) = Π_i (y + x_i), over any commutative ring.

  With F = Π v_i, F1 = Σ_i Π_{l≠i} v_l, F2 = Σ_{i≠j} Π_{l≠i,j} v_l (= f'') where v_i = y + x_i, and n = |o|:
    sq_side     Σ_i (t − x_i)² Π_{l≠i} v_l² = u²(F1² − F·F2) − 2u·F·F1 + n·F²     (u = y + t)
    laguerre    (n − 1)·F1² − n·F·F2 = Σ_{i<j} (x_i − x_j)² Π_{l≠i,j} v_l²
    laguerre_ineq  over an ordered ring, n·F·F2 ≤ (n − 1)·F1²  (F1² + n F F2 ≤ n F1²)
  All families are defined by list recursion. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NewtonK2

namespace LibLaguerreId
open DetChain LibRing

variable {R : Type} (K : CRing R) (y : R)

def nat : Nat → R
  | 0 => K.zero
  | n + 1 => K.add (nat n) K.one

/-- f = Π (y + x). -/
def F : List R → R
  | [] => K.one
  | t :: o => K.mul (K.add y t) (F o)

/-- f' = Σ_i Π_{l≠i} (y + x_l). -/
def F1 : List R → R
  | [] => K.zero
  | t :: o => K.add (F K y o) (K.mul (K.add y t) (F1 o))

/-- f'' = Σ_{i≠j} Π_{l≠i,j} (y + x_l). -/
def F2 : List R → R
  | [] => K.zero
  | t :: o => K.add (K.add (F1 K y o) (F1 K y o)) (K.mul (K.add y t) (F2 o))

/-- Σ_i (t − x_i)² Π_{l≠i} (y + x_l)². -/
def S : R → List R → R
  | _, [] => K.zero
  | t, b :: o => K.add (K.mul (K.mul (K.add t (K.neg b)) (K.add t (K.neg b))) (K.mul (F K y o) (F K y o)))
      (K.mul (K.mul (K.add y b) (K.add y b)) (S t o))

/-- Σ_{i<j} (x_i − x_j)² Π_{l≠i,j} (y + x_l)². -/
def P : List R → R
  | [] => K.zero
  | t :: o => K.add (S K y t o) (K.mul (K.mul (K.add y t) (K.add y t)) (P o))

theorem sq_side (t : R) : ∀ o : List R,
    S K y t o = K.add (K.add (K.mul (K.mul (K.add y t) (K.add y t))
        (K.add (K.mul (F1 K y o) (F1 K y o)) (K.neg (K.mul (F K y o) (F2 K y o)))))
      (K.neg (K.mul (K.add (K.add y t) (K.add y t)) (K.mul (F K y o) (F1 K y o)))))
      (K.mul (nat K o.length) (K.mul (F K y o) (F K y o)))
  | [] => by show K.zero = _; show K.zero = K.add (K.add (K.mul _ (K.add (K.mul K.zero K.zero) (K.neg (K.mul K.one K.zero)))) (K.neg (K.mul _ (K.mul K.one K.zero)))) (K.mul K.zero (K.mul K.one K.one)); lib_ring
  | b :: o => by
    show K.add _ (K.mul _ (S K y t o)) = K.add (K.add (K.mul _ (K.add (K.mul (K.add (F K y o) (K.mul (K.add y b) (F1 K y o))) (K.add (F K y o) (K.mul (K.add y b) (F1 K y o))))
      (K.neg (K.mul (K.mul (K.add y b) (F K y o)) (K.add (K.add (F1 K y o) (F1 K y o)) (K.mul (K.add y b) (F2 K y o))))))) (K.neg (K.mul _ (K.mul (K.mul (K.add y b) (F K y o)) (K.add (F K y o) (K.mul (K.add y b) (F1 K y o)))))))
      (K.mul (K.add (nat K o.length) K.one) (K.mul (K.mul (K.add y b) (F K y o)) (K.mul (K.add y b) (F K y o))))
    rw [sq_side t o]; lib_ring

theorem laguerre : ∀ o : List R,
    K.add (K.mul (nat K o.length) (K.mul (F1 K y o) (F1 K y o)))
      (K.neg (K.add (K.mul (F1 K y o) (F1 K y o)) (K.mul (nat K o.length) (K.mul (F K y o) (F2 K y o)))))
    = P K y o
  | [] => by show K.add (K.mul K.zero (K.mul K.zero K.zero)) (K.neg (K.add (K.mul K.zero K.zero) (K.mul K.zero (K.mul K.one K.zero)))) = K.zero; lib_ring
  | t :: o => by
    show K.add (K.mul (K.add (nat K o.length) K.one) (K.mul (K.add (F K y o) (K.mul (K.add y t) (F1 K y o))) (K.add (F K y o) (K.mul (K.add y t) (F1 K y o)))))
      (K.neg (K.add (K.mul (K.add (F K y o) (K.mul (K.add y t) (F1 K y o))) (K.add (F K y o) (K.mul (K.add y t) (F1 K y o))))
        (K.mul (K.add (nat K o.length) K.one) (K.mul (K.mul (K.add y t) (F K y o)) (K.add (K.add (F1 K y o) (F1 K y o)) (K.mul (K.add y t) (F2 K y o)))))))
      = K.add (S K y t o) (K.mul (K.mul (K.add y t) (K.add y t)) (P K y o))
    rw [sq_side, ← laguerre o]; lib_ring

theorem S_nonneg (O : YMChain.ORing K) (t : R) : ∀ o : List R, O.le K.zero (S K y t o)
  | [] => O.le_refl _
  | b :: o => by
    have h1 := O.mul_nonneg _ _ (LibNewtonK2.sq_nn K O (K.add t (K.neg b))) (LibNewtonK2.sq_nn K O (F K y o))
    have h2 := O.mul_nonneg _ _ (LibNewtonK2.sq_nn K O (K.add y b)) (S_nonneg O t o)
    have h3 := O.add_le_add _ _ _ _ h1 h2
    rw [show K.add K.zero K.zero = K.zero by lib_ring] at h3
    exact h3

theorem P_nonneg (O : YMChain.ORing K) : ∀ o : List R, O.le K.zero (P K y o)
  | [] => O.le_refl _
  | t :: o => by
    have h2 := O.mul_nonneg _ _ (LibNewtonK2.sq_nn K O (K.add y t)) (P_nonneg O o)
    have h3 := O.add_le_add _ _ _ _ (S_nonneg K y O t o) h2
    rw [show K.add K.zero K.zero = K.zero by lib_ring] at h3
    exact h3

/-- **Laguerre's inequality** over an ordered commutative ring: n·f·f'' ≤ (n − 1)·f'² (as f'² + n f f'' ≤ n f'²). -/
theorem laguerre_ineq (O : YMChain.ORing K) (o : List R) :
    O.le (K.add (K.mul (F1 K y o) (F1 K y o)) (K.mul (nat K o.length) (K.mul (F K y o) (F2 K y o))))
      (K.mul (nat K o.length) (K.mul (F1 K y o) (F1 K y o))) := by
  have h := O.add_le_add _ _ _ _ (P_nonneg K y O o)
    (O.le_refl (K.add (K.mul (F1 K y o) (F1 K y o)) (K.mul (nat K o.length) (K.mul (F K y o) (F2 K y o)))))
  rw [← laguerre] at h
  have e1 : K.add K.zero (K.add (K.mul (F1 K y o) (F1 K y o)) (K.mul (nat K o.length) (K.mul (F K y o) (F2 K y o))))
      = K.add (K.mul (F1 K y o) (F1 K y o)) (K.mul (nat K o.length) (K.mul (F K y o) (F2 K y o))) := by lib_ring
  have e2 : K.add (K.add (K.mul (nat K o.length) (K.mul (F1 K y o) (F1 K y o)))
      (K.neg (K.add (K.mul (F1 K y o) (F1 K y o)) (K.mul (nat K o.length) (K.mul (F K y o) (F2 K y o))))))
      (K.add (K.mul (F1 K y o) (F1 K y o)) (K.mul (nat K o.length) (K.mul (F K y o) (F2 K y o))))
      = K.mul (nat K o.length) (K.mul (F1 K y o) (F1 K y o)) := by lib_ring
  rw [e1, e2] at h
  exact h

end LibLaguerreId

#print axioms LibLaguerreId.sq_side
#print axioms LibLaguerreId.laguerre
#print axioms LibLaguerreId.P_nonneg
#print axioms LibLaguerreId.laguerre_ineq

#print axioms LibLaguerreId.S_nonneg
