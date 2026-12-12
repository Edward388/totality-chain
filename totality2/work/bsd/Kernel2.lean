/-
  bsd/Kernel2.lean — T39 (goal G289e-7c): the kernel of the 2-descent map on E : y² = x(x − n)(x + n) is 2E at the
  x-level.  If x and x − n are squares (the trivial class) then so is x + n, and x is the x-coordinate of the double
  of a point Q with 2y_Q ≠ 0 (bsd/Halving with r₁ = s, r₂ = r, r₃ = u, u = y/(sr)).  Proved over any commutative ring
  without zero divisors, with an inverse on nonzero elements and 2 ≠ 0, for a symbolic n ≠ 0; then instantiated
  for ℚ and n = 42486 by application only (no rewriting with literals).
    f_bridge     DoublingGen.f = DescentHomFull.f
    kernel_gen   x = s², x − n = r², x(x − n) ≠ 0, y² = f(x)  ⇒  ∃ Q on E, 2y_Q·w = 1, x₂(Q) = x
    kernel_Q     the same for E_42486 over ℚ (QModel.OnE)
  Lean 4 core plus bsd/Halving, bsd/QCls, lib/RatField.
-/
import bsd.Halving
import bsd.QCls
import lib.RatField

namespace Kernel2
open DetChain LibRing TrianglePoint

section gen
variable {R : Type} (K : CRing R)

theorem f_bridge (e1 e2 e3 x : R) : DoublingGen.f K e1 e2 e3 x = DescentHomFull.f K e1 e2 e3 x := by
  unfold DoublingGen.f DescentHomFull.f LibRing.sub; lib_ring

theorem ne_of_sq (x s : R) (hx : x ≠ K.zero) (hs : x = K.mul s s) : s ≠ K.zero := fun h => hx (by
  rw [hs, h]; lib_ring)

theorem mul_ne_gen (hK : NoZD K) (a b : R) (ha : a ≠ K.zero) (hb : b ≠ K.zero) : K.mul a b ≠ K.zero :=
  fun h => (hK a b h).elim ha hb

/-- **The trivial class is 2E (x-level), generic.** -/
theorem kernel_gen (hK : NoZD K) (inv : R → R) (hinv : ∀ a, a ≠ K.zero → K.mul a (inv a) = K.one)
    (h2 : two K K.one ≠ K.zero) (n x y s r : R) (hn : n ≠ K.zero)
    (o : K.mul y y = DescentHomFull.f K K.zero n (K.neg n) x)
    (hs : x = K.mul s s) (hr : sub K x n = K.mul r r) (hx : x ≠ K.zero) (hxn : sub K x n ≠ K.zero) :
    ∃ xq yq w : R, K.mul yq yq = DescentHomFull.f K K.zero n (K.neg n) xq ∧ K.mul (two K yq) w = K.one ∧
      DoublingGen.x2 K K.zero n (K.neg n) xq w = x := by
  have hs0 := ne_of_sq K x s hx hs
  have hr0 := ne_of_sq K (sub K x n) r hxn hr
  have hsr := mul_ne_gen K hK s r hs0 hr0
  have hi := hinv (K.mul s r) hsr
  have hx0 : sub K x K.zero = K.mul s s := by
    rw [← hs]; unfold LibRing.sub; lib_ring
  have e2 : DescentHomFull.f K K.zero n (K.neg n) x
      = K.mul (K.mul (K.mul s s) (K.mul r r)) (sub K x (K.neg n)) := by
    unfold DescentHomFull.f; rw [hx0, hr]
  have e1 : K.mul (K.mul y (inv (K.mul s r))) (K.mul y (inv (K.mul s r)))
      = K.mul (K.mul y y) (K.mul (inv (K.mul s r)) (inv (K.mul s r))) := by lib_ring
  have hu : sub K x (K.neg n) = K.mul (K.mul y (inv (K.mul s r))) (K.mul y (inv (K.mul s r))) := by
    calc sub K x (K.neg n)
        = K.mul (sub K x (K.neg n))
            (K.mul (K.mul (K.mul s r) (inv (K.mul s r))) (K.mul (K.mul s r) (inv (K.mul s r)))) := by
          rw [hi]; lib_ring
      _ = K.mul (K.mul (K.mul (K.mul s s) (K.mul r r)) (sub K x (K.neg n)))
            (K.mul (inv (K.mul s r)) (inv (K.mul s r))) := by lib_ring
      _ = K.mul (K.mul y y) (K.mul (inv (K.mul s r)) (inv (K.mul s r))) := by rw [← e2, ← o]
      _ = _ := e1.symm
  generalize K.mul y (inv (K.mul s r)) = u at hu
  have e1' : Halving.e K x s = K.zero := by
    unfold Halving.e TrianglePoint.sq; rw [← hs]; lib_ring
  have e2' : Halving.e K x r = n := by
    unfold Halving.e TrianglePoint.sq; rw [← hr]; unfold LibRing.sub; lib_ring
  have e3' : Halving.e K x u = K.neg n := by
    unfold Halving.e TrianglePoint.sq; rw [← hu]; unfold LibRing.sub; lib_ring
  have f1 : K.add s r ≠ K.zero := fun h => hn (by
    calc n = K.add x (K.neg (sub K x n)) := by unfold LibRing.sub; lib_ring
      _ = K.add (K.mul s s) (K.neg (K.mul r r)) := by rw [hr, ← hs]
      _ = K.mul (K.add s r) (K.add s (K.neg r)) := by lib_ring
      _ = K.zero := by rw [h]; lib_ring)
  have f2 : K.add s u ≠ K.zero := fun h => hn (by
    calc n = K.add (sub K x (K.neg n)) (K.neg x) := by unfold LibRing.sub; lib_ring
      _ = K.add (K.mul u u) (K.neg (K.mul s s)) := by rw [hu, ← hs]
      _ = K.mul (K.add s u) (K.add u (K.neg s)) := by lib_ring
      _ = K.zero := by rw [h]; lib_ring)
  have f3 : K.add r u ≠ K.zero := fun h => by
    have h2n : K.mul (two K K.one) n = K.zero := by
      calc K.mul (two K K.one) n = K.add (sub K x (K.neg n)) (K.neg (sub K x n)) := by
            unfold TrianglePoint.two LibRing.sub; lib_ring
        _ = K.add (K.mul u u) (K.neg (K.mul r r)) := by rw [hu, hr]
        _ = K.mul (K.add r u) (K.add u (K.neg r)) := by lib_ring
        _ = K.zero := by rw [h]; lib_ring
    exact (hK _ _ h2n).elim h2 hn
  have hyQ : Halving.yQ K s r u ≠ K.zero := mul_ne_gen K hK _ _ (mul_ne_gen K hK _ _ f1 f2) f3
  have h2y : two K (Halving.yQ K s r u) ≠ K.zero := fun h => by
    have et : K.mul (two K K.one) (Halving.yQ K s r u) = two K (Halving.yQ K s r u) := by
      unfold TrianglePoint.two; lib_ring
    exact (hK _ _ (et.trans h)).elim h2 hyQ
  refine ⟨Halving.xQ K x s r u, Halving.yQ K s r u, inv (two K (Halving.yQ K s r u)), ?_, hinv _ h2y, ?_⟩
  · have h := Halving.half_on K x s r u
    rw [e1', e2', e3'] at h
    exact h.trans (f_bridge K _ _ _ _)
  · have h := Halving.halving K x s r u (inv (two K (Halving.yQ K s r u))) (hinv _ h2y)
    rw [e1', e2', e3'] at h
    exact h

end gen

open LibRat QModel

theorem n_lit_ne : (42486 : Int) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

theorem nQ_ne : nQ ≠ zeroQ := QCls.normQ_ne_zero (Nat.succ_pos 0) n_lit_ne

theorem two_one_ne : two ratR ratR.one ≠ ratR.zero := fun h => by
  have e1 : (two ratR ratR.one).num = 0 := num_eq_zero_of _ h
  have e2 : (two ratR ratR.one).num = 2 := rfl
  exact Nat.noConfusion (Int.ofNat.inj (e2.symm.trans e1))

/-- **The trivial class of E_42486 is 2E (x-level).** -/
theorem kernel_Q (x y s r : Q) (o : OnE x y) (hs : x = ratR.mul s s) (hr : sub ratR x nQ = ratR.mul r r)
    (hx : x ≠ zeroQ) (hxn : sub ratR x nQ ≠ zeroQ) :
    ∃ xq yq w : Q, OnE xq yq ∧ ratR.mul (two ratR yq) w = ratR.one ∧
      DoublingGen.x2 ratR zeroQ nQ (negQ nQ) xq w = x :=
  kernel_gen ratR rat_noZD invQ mul_invQ two_one_ne nQ x y s r nQ_ne o hs hr hx hxn

end Kernel2

#print axioms Kernel2.f_bridge
#print axioms Kernel2.ne_of_sq
#print axioms Kernel2.mul_ne_gen
#print axioms Kernel2.kernel_gen
#print axioms Kernel2.n_lit_ne
#print axioms Kernel2.nQ_ne
#print axioms Kernel2.two_one_ne
#print axioms Kernel2.kernel_Q
