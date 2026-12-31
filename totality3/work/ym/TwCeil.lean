/-
  ym/TwCeil — T45, CL1-b3 (Band, large boxes, step 47m-16m): **a sum over a cube of modes from above, without a logarithm**.
  r_j = 1/(j + 1), the shell j of ym/TwOnion has 26 + 48 j + 24 j² points.
    drop     r_{j+1}² + r_{j+1} ≤ r_j
    sq       **Σ_{j<N} r_j² ≤ 2**
    lay      F ≤ c r_j² + d r_j⁴ on the shell j gives sh F j ≤ 26 (c + d r_j²)
    upp      **the same for all j < N gives cube F N ≤ F(0,0,0) + 26 (c N + 2 d)**
  Meant for the terms of second order of ym/TwRest.ersize: with u about L/(j + 1) they have this form, and their sum is linear in the number N of
  shells, while the balance summed in ym/TwGrow.grow has the factor Σ r_j.  That the numbers u of the chain have this size is a hypothesis to be put in,
  not proved here.  Over every ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.TwOnion

namespace TwCeil

open YMChain QBinom UVRec GaussLoss
open SU2Char (cN)
open TwLog (Hr)
open TwOrbAll (cube)
open TwOnion (sh On)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem drop (m r r' : R) (r0 : O.le K.zero r) (r0' : O.le K.zero r') (h : K.mul m r = K.one) (h' : K.mul (K.add K.one m) r' = K.one) :
    O.le (K.add (K.mul r' r') r') r := by
  have e : K.add r (K.neg r') = K.mul r r' := by
    have f : K.mul r r' = K.add (K.mul r (K.mul (K.add K.one m) r')) (K.neg (K.mul r' (K.mul m r))) := by lib_ring
    rw [f, h, h']
    lib_ring
  have p := O.mul_nonneg _ _ r0' (O.mul_nonneg _ _ r0 r0')
  refine of_cert K O _ _ _ p ?_
  have g : K.add r (K.neg (K.add (K.mul r' r') r')) = K.add (K.add r (K.neg r')) (K.neg (K.mul r' r')) := by lib_ring
  have k : K.mul r' (K.mul r r') = K.mul r' (K.add r (K.neg r')) := by rw [e]
  rw [g, e, k]
  lib_ring

variable (r : Nat → R) (hr : ∀ j, K.mul (cN K (j + 1)) (r j) = K.one) (r0 : ∀ j, O.le K.zero (r j))

include hr r0 in
theorem sq1 : ∀ N, O.le (K.add (Hr K (fun j => K.mul (r j) (r j)) (N + 1)) (r N)) (tw K)
  | 0 => by
    have e1 : r 0 = K.one := by
      rw [← hr 0]
      show r 0 = K.mul (K.add K.one K.zero) (r 0)
      generalize r 0 = u
      lib_ring
    show O.le (K.add (K.add K.zero (K.mul (r 0) (r 0))) (r 0)) (tw K)
    rw [e1]
    refine R2aAbs.leq K O _ _ ?_
    unfold tw
    lib_ring
  | N + 1 => by
    have p := sq1 N
    have q := drop K O (cN K (N + 1)) (r N) (r (N + 1)) (r0 N) (r0 (N + 1)) (hr N) (hr (N + 1))
    show O.le (K.add (K.add (Hr K (fun j => K.mul (r j) (r j)) (N + 1)) (K.mul (r (N + 1)) (r (N + 1)))) (r (N + 1))) (tw K)
    refine of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ p) (to_sub K O _ _ q)) ?_
    generalize Hr K (fun j => K.mul (r j) (r j)) (N + 1) = x
    generalize tw K = t
    lib_ring

include hr r0 in
/-- **the sum of the squares** -/
theorem sq (h1 : O.le K.zero K.one) : ∀ N, O.le (Hr K (fun j => K.mul (r j) (r j)) N) (tw K)
  | 0 => nn_add K O _ _ h1 h1
  | N + 1 => by
    refine O.le_trans _ _ _ ?_ (sq1 K O r hr r0 N)
    refine of_cert K O _ _ _ (r0 N) ?_
    generalize Hr K (fun j => K.mul (r j) (r j)) (N + 1) = x
    lib_ring

/-- 26 -/
def c26 : R := K.add (K.mul (fo K) (K.mul (tw K) (K.add K.one (tw K)))) (tw K)

include hr in
/-- **one shell** -/
theorem lay (h1 : O.le K.zero K.one) (F : R → R → R → R) (c d : R) (c0 : O.le K.zero c) (d0 : O.le K.zero d) (j : Nat)
    (h : ∀ x y z, On K j x y z → O.le (F x y z) (K.add (K.mul c (K.mul (r j) (r j))) (K.mul d (K.mul (K.mul (r j) (r j)) (K.mul (r j) (r j)))))) :
    O.le (sh K F j) (K.mul (c26 K) (K.add c (K.mul d (K.mul (r j) (r j))))) := by
  have s := TwistGap.sq0 K O (r j)
  refine O.le_trans _ _ _ (TwOnion.le K O h1 F _ (nn_add K O _ _ (O.mul_nonneg _ _ c0 s) (O.mul_nonneg _ _ d0 (O.mul_nonneg _ _ s s))) j h) (R2aAbs.leq K O _ _ ?_)
  have e : K.mul (K.add (cN K j) K.one) (r j) = K.one := by
    refine Eq.trans ?_ (hr j)
    show K.mul (K.add (cN K j) K.one) (r j) = K.mul (K.add K.one (cN K j)) (r j)
    generalize cN K j = n
    lib_ring
  show K.mul (K.mul (c26 K) (K.mul (K.add (cN K j) K.one) (K.add (cN K j) K.one))) (K.add (K.mul c (K.mul (r j) (r j))) (K.mul d (K.mul (K.mul (r j) (r j)) (K.mul (r j) (r j))))) = _
  revert e
  generalize K.add (cN K j) K.one = n
  generalize c26 K = k
  generalize r j = u
  intro e
  have f : K.mul (K.mul k (K.mul n n)) (K.add (K.mul c (K.mul u u)) (K.mul d (K.mul (K.mul u u) (K.mul u u)))) = K.mul (K.mul (K.mul n u) (K.mul n u)) (K.mul k (K.add c (K.mul d (K.mul u u)))) := by lib_ring
  rw [f, e]
  lib_ring

include hr r0 in
/-- **the cube** -/
theorem upp (h1 : O.le K.zero K.one) (F : R → R → R → R) (c d : R) (c0 : O.le K.zero c) (d0 : O.le K.zero d) (N : Nat)
    (h : ∀ j, j < N → ∀ x y z, On K j x y z → O.le (F x y z) (K.add (K.mul c (K.mul (r j) (r j))) (K.mul d (K.mul (K.mul (r j) (r j)) (K.mul (r j) (r j)))))) :
    O.le (cube K F N) (K.add (F K.zero K.zero K.zero) (K.mul (c26 K) (K.add (K.mul c (cN K N)) (K.mul (tw K) d)))) := by
  rw [TwOnion.tele]
  refine O.add_le_add _ _ _ _ (O.le_refl _) ?_
  have a := TwOrbAll.Hr_le K O (fun j => sh K F j) (fun j => K.mul (c26 K) (K.add c (K.mul d (K.mul (r j) (r j))))) N N (Nat.le_refl N)
    (fun j hj => lay K O r hr h1 F c d c0 d0 j (h j hj))
  refine O.le_trans _ _ _ a ?_
  have e : ∀ n, Hr K (fun j => K.mul (c26 K) (K.add c (K.mul d (K.mul (r j) (r j))))) n = K.mul (c26 K) (K.add (K.mul c (cN K n)) (K.mul d (Hr K (fun j => K.mul (r j) (r j)) n))) := by
    intro n
    induction n with
    | zero =>
      show K.zero = K.mul (c26 K) (K.add (K.mul c K.zero) (K.mul d K.zero))
      generalize c26 K = k
      lib_ring
    | succ n ih =>
      show K.add (Hr K (fun j => K.mul (c26 K) (K.add c (K.mul d (K.mul (r j) (r j))))) n) (K.mul (c26 K) (K.add c (K.mul d (K.mul (r n) (r n))))) =
        K.mul (c26 K) (K.add (K.mul c (K.add K.one (cN K n))) (K.mul d (K.add (Hr K (fun j => K.mul (r j) (r j)) n) (K.mul (r n) (r n)))))
      rw [ih]
      generalize Hr K (fun j => K.mul (r j) (r j)) n = x
      generalize cN K n = m
      generalize c26 K = k
      lib_ring
  rw [e N]
  have t0 : O.le K.zero (tw K) := nn_add K O _ _ h1 h1
  have k0 : O.le K.zero (c26 K) := nn_add K O _ _ (O.mul_nonneg _ _ (nn_add K O _ _ t0 t0) (O.mul_nonneg _ _ t0 (nn_add K O _ _ h1 t0))) t0
  refine of_cert K O _ _ _ (O.mul_nonneg _ _ k0 (O.mul_nonneg _ _ d0 (to_sub K O _ _ (sq K O r hr r0 h1 N)))) ?_
  generalize Hr K (fun j => K.mul (r j) (r j)) N = x
  generalize c26 K = k
  generalize tw K = t
  generalize cN K N = m
  lib_ring

end TwCeil
#print axioms TwCeil.drop
#print axioms TwCeil.sq1
#print axioms TwCeil.sq
#print axioms TwCeil.lay
#print axioms TwCeil.upp
