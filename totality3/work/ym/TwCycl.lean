/-
  ym/TwCycl — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 71): a barrier which fits after one turn of a chain
  closed in time.
  x_{n+1} = a_n x_n + D_n with 0 ≤ a_n, the recursion of the barrier of ym/TwMode2 with a_n = h_n², P_n = a_0 ⋯ a_{n−1}, S_n the value at n from 0.
    sol      x_n = P_n x_0 + S_n
    fix      **from x_0 = i S_M, i (1 − P_M) = 1: x_M = x_0**
    bd       **|D_n| ≤ d (1 − a_n) for all n gives −d ≤ x_n ≤ d for this x_0**
    sig      b ≥ 1 − λ and ρ σ = b, ρ = G + x ≥ 1, h G = 1 give σ ≥ h − h² x − λ
    turn     **the determinant of the closed chain with N + 2 sites is at most Π ρ + Π σ**, for a background which returns after one turn, when
             p_{n+1} ≤ G_{n+1} + h_{n+1} − l_n, b_n ≥ 1 − λ_n and x follows the recursion with D_n = h_{n+1} − h_n − (l_n − λ_n) and returns
  One polarisation; p ≥ 2 and b ≤ 1 as in ym/TwMono.  Over every ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.TwMono

namespace TwCycl

open YMChain QBinom UVRec GaussLoss
open TwPiv (C)
open TwTwo (Pi Pi_nn)
open TwGroup (mul2)
open TwClos (lk)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- the recursion -/
def xs (a D : Nat → R) (x0 : R) : Nat → R
  | 0 => x0
  | n + 1 => K.add (K.mul (a n) (xs a D x0 n)) (D n)

variable (a D : Nat → R)

theorem sol (x0 : R) : ∀ n, xs K a D x0 n = K.add (K.mul (Pi K a n) x0) (xs K a D K.zero n)
  | 0 => by
    show x0 = K.add (K.mul K.one x0) K.zero
    lib_ring
  | n + 1 => by
    show K.add (K.mul (a n) (xs K a D x0 n)) (D n) = K.add (K.mul (K.mul (a n) (Pi K a n)) x0) (K.add (K.mul (a n) (xs K a D K.zero n)) (D n))
    rw [sol x0 n]
    generalize Pi K a n = p
    generalize xs K a D K.zero n = s
    lib_ring

/-- **the fixed point of one turn** -/
theorem fix (M : Nat) (i : R) (hi : K.mul i (K.add K.one (K.neg (Pi K a M))) = K.one) : xs K a D (K.mul i (xs K a D K.zero M)) M = K.mul i (xs K a D K.zero M) := by
  rw [sol]
  revert hi
  generalize Pi K a M = p
  generalize xs K a D K.zero M = s
  intro hi
  have e : K.add (K.mul p (K.mul i s)) s = K.add (K.mul i s) (K.add s (K.neg (K.mul (K.mul i (K.add K.one (K.neg p))) s))) := by lib_ring
  rw [e, hi]
  lib_ring

theorem up (d : R) (a0 : ∀ n, O.le K.zero (a n)) (hD : ∀ n, O.le (D n) (K.mul d (K.add K.one (K.neg (a n))))) (x0 : R) (h : O.le x0 d) : ∀ n, O.le (xs K a D x0 n) d
  | 0 => h
  | n + 1 => by
    refine of_cert K O _ _ _ (nn_add K O _ _ (O.mul_nonneg _ _ (a0 n) (to_sub K O _ _ (up d a0 hD x0 h n))) (to_sub K O _ _ (hD n))) ?_
    show K.add d (K.neg (K.add (K.mul (a n) (xs K a D x0 n)) (D n))) = _
    lib_ring

theorem lo (d : R) (a0 : ∀ n, O.le K.zero (a n)) (hD : ∀ n, O.le (K.neg (K.mul d (K.add K.one (K.neg (a n))))) (D n)) (x0 : R) (h : O.le (K.neg d) x0) : ∀ n, O.le (K.neg d) (xs K a D x0 n)
  | 0 => h
  | n + 1 => by
    refine of_cert K O _ _ _ (nn_add K O _ _ (O.mul_nonneg _ _ (a0 n) (to_sub K O _ _ (lo d a0 hD x0 h n))) (to_sub K O _ _ (hD n))) ?_
    show K.add (K.add (K.mul (a n) (xs K a D x0 n)) (D n)) (K.neg (K.neg d)) = _
    lib_ring

/-- **the size of the fixed point** -/
theorem bd (d i : R) (M : Nat) (a0 : ∀ n, O.le K.zero (a n)) (i0 : O.le K.zero i) (hi : K.mul i (K.add K.one (K.neg (Pi K a M))) = K.one)
    (hu : ∀ n, O.le (D n) (K.mul d (K.add K.one (K.neg (a n))))) (hl : ∀ n, O.le (K.neg (K.mul d (K.add K.one (K.neg (a n))))) (D n)) (n : Nat) :
    O.le (K.neg d) (xs K a D (K.mul i (xs K a D K.zero M)) n) ∧ O.le (xs K a D (K.mul i (xs K a D K.zero M)) n) d := by
  have u := up K O a D d a0 hu d (O.le_refl _) M
  have l := lo K O a D d a0 hl (K.neg d) (O.le_refl _) M
  rw [sol] at u l
  have u' : O.le (K.mul i (xs K a D K.zero M)) d := by
    refine of_cert K O _ _ _ (O.mul_nonneg _ _ i0 (to_sub K O _ _ u)) ?_
    revert hi
    generalize Pi K a M = p
    generalize xs K a D K.zero M = s
    intro hi
    have e : K.mul i (K.add d (K.neg (K.add (K.mul p d) s))) = K.add (K.mul (K.mul i (K.add K.one (K.neg p))) d) (K.neg (K.mul i s)) := by lib_ring
    rw [e, hi]
    lib_ring
  have l' : O.le (K.neg d) (K.mul i (xs K a D K.zero M)) := by
    refine of_cert K O _ _ _ (O.mul_nonneg _ _ i0 (to_sub K O _ _ l)) ?_
    revert hi
    generalize Pi K a M = p
    generalize xs K a D K.zero M = s
    intro hi
    have e : K.mul i (K.add (K.add (K.mul p (K.neg d)) s) (K.neg (K.neg d))) = K.add (K.mul (K.mul i (K.add K.one (K.neg p))) d) (K.mul i s) := by lib_ring
    rw [e, hi]
    lib_ring
  exact ⟨lo K O a D d a0 hl _ l' n, up K O a D d a0 hu _ u' n⟩

/-- **the link seen by the barrier** -/
theorem sig (G h x lam b σ j : R) (gh : K.mul h G = K.one) (hb : O.le (K.add K.one (K.neg lam)) b) (l0 : O.le K.zero lam) (r1 : O.le K.one (K.add G x))
    (hσ : K.mul (K.add G x) σ = b) (j0 : O.le K.zero j) (hj : K.mul j (K.add G x) = K.one) : O.le (K.add (K.add h (K.neg (K.mul (K.mul h h) x))) (K.neg lam)) σ := by
  have q := O.mul_nonneg _ _ j0 (nn_add K O _ _ (nn_add K O _ _ (to_sub K O _ _ hb) (O.mul_nonneg _ _ (to_sub K O _ _ r1) l0)) (TwistGap.sq0 K O (K.mul h x)))
  refine of_cert K O _ _ _ q ?_
  rw [← hσ]
  have e : K.mul j (K.add (K.add (K.add (K.mul (K.add G x) σ) (K.neg (K.add K.one (K.neg lam)))) (K.mul (K.add (K.add G x) (K.neg K.one)) lam)) (K.mul (K.mul h x) (K.mul h x))) =
      K.add (K.mul (K.mul j (K.add G x)) (K.add σ (K.add lam (K.add (K.neg h) (K.mul (K.mul h h) x)))))
        (K.mul j (K.add (K.add (K.mul h G) (K.neg K.one)) (K.mul (K.mul h x) (K.add K.one (K.neg (K.mul h G)))))) := by lib_ring
  rw [e, hj, gh]
  lib_ring

/-- **one turn** -/
theorem turn (h1 : O.le K.zero K.one) (p G h x l lam σ j : Nat → R) (N : Nat) (gh : ∀ n, K.mul (h n) (G n) = K.one) (hp2 : ∀ n, O.le (tw K) (p n))
    (hp : ∀ n, O.le (p (n + 1)) (K.add (K.add (G (n + 1)) (h (n + 1))) (K.neg (l n)))) (hb : ∀ n, O.le (K.add K.one (K.neg (lam n))) (K.mul (K.add (G n) (x n)) (σ n)))
    (hb1 : ∀ n, O.le (K.mul (K.add (G n) (x n)) (σ n)) K.one) (l0 : ∀ n, O.le K.zero (lam n)) (r1 : ∀ n, O.le K.one (K.add (G n) (x n))) (j0 : ∀ n, O.le K.zero (j n))
    (hj : ∀ n, K.mul (j n) (K.add (G n) (x n)) = K.one)
    (hx : ∀ n, x (n + 1) = K.add (K.mul (K.mul (h n) (h n)) (x n)) (K.add (K.add (h (n + 1)) (K.neg (h n))) (K.neg (K.add (l n) (K.neg (lam n))))))
    (pp : p (N + 2) = p 0) (pG : G (N + 2) = G 0) (px : x (N + 2) = x 0) :
    O.le (K.add (C K p (lk K (fun n => K.add (G n) (x n)) σ) (N + 2)) (K.neg (K.mul (lk K (fun n => K.add (G n) (x n)) σ (N + 1))
        (C K (fun i => p (i + 1)) (fun i => lk K (fun n => K.add (G n) (x n)) σ (i + 1)) N))))
      (K.add (Pi K (fun n => K.add (G n) (x n)) (N + 2)) (Pi K σ (N + 2))) := by
  have s : ∀ n, O.le (p (n + 1)) (K.add (K.add (G (n + 1)) (x (n + 1))) (σ n)) := fun n => by
    have q := sig K O (G n) (h n) (x n) (lam n) _ (σ n) (j n) (gh n) (hb n) (l0 n) (r1 n) rfl (j0 n) (hj n)
    refine of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ (hp n)) (to_sub K O _ _ q)) ?_
    rw [hx]
    lib_ring
  refine TwMono.bar K O h1 p (fun n => K.add (G n) (x n)) σ N hp2 ?_ s hb1
  have t := s (N + 1)
  show O.le (p 0) (K.add (K.add (G 0) (x 0)) (σ (N + 1)))
  rw [← pp, ← pG, ← px]
  exact t

end TwCycl
#print axioms TwCycl.sol
#print axioms TwCycl.fix
#print axioms TwCycl.up
#print axioms TwCycl.lo
#print axioms TwCycl.bd
#print axioms TwCycl.sig
#print axioms TwCycl.turn
