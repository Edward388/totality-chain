/-
  bsd/Kernel3.lean — T39 (goal G289e-7c): a point whose 2-descent class equals the class of T0 = (0, 0) becomes 2E
  after translation by T0 (x-level).  On y² = x(x − n)(x + n): if x = −s² and x − n = −n·r², then P + T0 has
  x' = (n s v)² and x' − n = (y r⁻¹ v)² (v = x⁻¹, bsd/TorTrans), so bsd/Kernel2 applies to P + T0.
  Generic over a commutative ring with no zero divisors, inverses and 2 ≠ 0, symbolic n ≠ 0; then for E_42486.
    one_ne, ne_of_inv     1 ≠ 0; a·b = 1 ⇒ a, b ≠ 0
    kernel_T0_gen         class(P) = class(T0) ⇒ x(P + T0) = x₂(Q) for some Q with 2y_Q invertible
    kernel_T0_Q           the same for E_42486 over ℚ
  Lean 4 core plus bsd/Kernel2, bsd/TorTrans.
-/
import bsd.Kernel2
import bsd.TorTrans

namespace Kernel3
open DetChain LibRing TrianglePoint

section gen
variable {R : Type} (K : CRing R)

theorem one_ne (h2 : two K K.one ≠ K.zero) : K.one ≠ K.zero := fun h => h2 (by
  unfold TrianglePoint.two; rw [h]; lib_ring)

theorem ne_of_inv_l (h2 : two K K.one ≠ K.zero) (a b : R) (h : K.mul a b = K.one) : a ≠ K.zero := fun ha =>
  one_ne K h2 (h.symm.trans (by rw [ha]; lib_ring))

theorem ne_of_inv_r (h2 : two K K.one ≠ K.zero) (a b : R) (h : K.mul a b = K.one) : b ≠ K.zero := fun hb =>
  one_ne K h2 (h.symm.trans (by rw [hb]; lib_ring))

/-- **Class of T0 ⇒ P + T0 ∈ 2E (x-level), generic.** -/
theorem kernel_T0_gen (hK : NoZD K) (inv : R → R) (hinv : ∀ a, a ≠ K.zero → K.mul a (inv a) = K.one)
    (h2 : two K K.one ≠ K.zero) (n x y s r : R) (hn : n ≠ K.zero)
    (o : K.mul y y = DescentHomFull.f K K.zero n (K.neg n) x)
    (hs : x = K.neg (K.mul s s)) (hr : sub K x n = K.mul (K.neg n) (K.mul r r))
    (hx : x ≠ K.zero) (hxn : sub K x n ≠ K.zero) (hxm : sub K x (K.neg n) ≠ K.zero) :
    ∃ xq yq w : R, K.mul yq yq = DescentHomFull.f K K.zero n (K.neg n) xq ∧ K.mul (two K yq) w = K.one ∧
      DoublingGen.x2 K K.zero n (K.neg n) xq w = TorTrans.xT K K.zero n (K.neg n) (inv (sub K x K.zero)) := by
  have hx0 : sub K x K.zero ≠ K.zero := fun h => hx (by
    calc x = sub K x K.zero := by unfold LibRing.sub; lib_ring
      _ = K.zero := h)
  have hv := hinv (sub K x K.zero) hx0
  generalize inv (sub K x K.zero) = v at hv ⊢
  have hv0 := ne_of_inv_r K h2 _ _ hv
  have hs0 : s ≠ K.zero := fun h => hx (by rw [hs, h]; lib_ring)
  have hr0 : r ≠ K.zero := fun h => hxn (by rw [hr, h]; lib_ring)
  have hir := hinv r hr0
  have o' := TorTrans.tor_on K K.zero n (K.neg n) x y v o hv
  -- x' is a square
  have hs' : TorTrans.xT K K.zero n (K.neg n) v
      = K.mul (K.mul (K.mul n s) v) (K.mul (K.mul n s) v) := by
    have d1 := TorTrans.tor_d1 K K.zero n (K.neg n) x v hv
    calc TorTrans.xT K K.zero n (K.neg n) v = sub K (TorTrans.xT K K.zero n (K.neg n) v) K.zero := by
          unfold LibRing.sub; lib_ring
      _ = K.mul (K.mul (TorTrans.A K K.zero n (K.neg n)) (sub K x K.zero)) (K.mul v v) := d1
      _ = K.mul (K.mul (TorTrans.A K K.zero n (K.neg n)) (sub K (K.neg (K.mul s s)) K.zero)) (K.mul v v) := by
          rw [← hs]
      _ = _ := by unfold TorTrans.A LibRing.sub; lib_ring
  -- x' − n is a square
  have hr' : sub K (TorTrans.xT K K.zero n (K.neg n) v) n
      = K.mul (K.mul (K.mul y (inv r)) v) (K.mul (K.mul y (inv r)) v) := by
    have d2 := TorTrans.tor_d2 K K.zero n (K.neg n) x v hv
    have ef : DescentHomFull.f K K.zero n (K.neg n) x
        = K.mul (K.mul (sub K x K.zero) (K.mul (K.neg n) (K.mul r r))) (sub K x (K.neg n)) := by
      unfold DescentHomFull.f; rw [hr]
    calc sub K (TorTrans.xT K K.zero n (K.neg n) v) n
        = K.mul (K.mul (K.mul (sub K K.zero n) (sub K x (K.neg n))) (sub K x K.zero)) (K.mul v v) := d2
      _ = K.mul (K.mul (K.mul (K.mul (sub K x K.zero) (K.mul (K.neg n) (K.mul r r))) (sub K x (K.neg n)))
            (K.mul (inv r) (inv r))) (K.mul v v) := by
          rw [show K.mul (K.mul (K.mul (sub K x K.zero) (K.mul (K.neg n) (K.mul r r))) (sub K x (K.neg n)))
                (K.mul (inv r) (inv r))
              = K.mul (K.mul (K.mul (sub K x K.zero) (K.neg n)) (sub K x (K.neg n)))
                  (K.mul (K.mul r (inv r)) (K.mul r (inv r))) by lib_ring, hir]
          unfold LibRing.sub; lib_ring
      _ = K.mul (K.mul (K.mul y y) (K.mul (inv r) (inv r))) (K.mul v v) := by rw [← ef, ← o]
      _ = _ := by lib_ring
  -- nonvanishing
  have hy : y ≠ K.zero := fun h => by
    have e : DescentHomFull.f K K.zero n (K.neg n) x = K.zero := o.symm.trans (by rw [h]; lib_ring)
    unfold DescentHomFull.f at e
    cases hK _ _ e with
    | inl h' => cases hK _ _ h' with
      | inl h'' => exact hx0 h''
      | inr h'' => exact hxn h''
    | inr h' => exact hxm h'
  have hs1 : K.mul (K.mul n s) v ≠ K.zero :=
    Kernel2.mul_ne_gen K hK _ _ (Kernel2.mul_ne_gen K hK _ _ hn hs0) hv0
  have hr1 : K.mul (K.mul y (inv r)) v ≠ K.zero :=
    Kernel2.mul_ne_gen K hK _ _ (Kernel2.mul_ne_gen K hK _ _ hy (ne_of_inv_r K h2 _ _ hir)) hv0
  have hx' : TorTrans.xT K K.zero n (K.neg n) v ≠ K.zero := by
    rw [hs']; exact Kernel2.mul_ne_gen K hK _ _ hs1 hs1
  have hxn' : sub K (TorTrans.xT K K.zero n (K.neg n) v) n ≠ K.zero := by
    rw [hr']; exact Kernel2.mul_ne_gen K hK _ _ hr1 hr1
  exact Kernel2.kernel_gen K hK inv hinv h2 n _ _ _ _ hn o' hs' hr' hx' hxn'

end gen

open LibRat QModel

/-- **Class of T0 ⇒ P + T0 ∈ 2E for E_42486 (x-level).** -/
theorem kernel_T0_Q (x y s r : Q) (o : OnE x y) (hs : x = ratR.neg (ratR.mul s s))
    (hr : sub ratR x nQ = ratR.mul (ratR.neg nQ) (ratR.mul r r))
    (hx : x ≠ zeroQ) (hxn : sub ratR x nQ ≠ zeroQ) (hxm : sub ratR x (negQ nQ) ≠ zeroQ) :
    ∃ xq yq w : Q, OnE xq yq ∧ ratR.mul (two ratR yq) w = ratR.one ∧
      DoublingGen.x2 ratR zeroQ nQ (negQ nQ) xq w = TorTrans.xT ratR zeroQ nQ (negQ nQ) (invQ (sub ratR x zeroQ)) :=
  kernel_T0_gen ratR rat_noZD invQ mul_invQ Kernel2.two_one_ne nQ x y s r Kernel2.nQ_ne o hs hr hx hxn hxm

end Kernel3

#print axioms Kernel3.one_ne
#print axioms Kernel3.ne_of_inv_l
#print axioms Kernel3.ne_of_inv_r
#print axioms Kernel3.kernel_T0_gen
#print axioms Kernel3.kernel_T0_Q
