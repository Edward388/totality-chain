/-
  bsd/Kernel4.lean — T39 (goal G289e-7c): the same as bsd/Kernel3 for T1 = (n, 0) and T2 = (−n, 0) on
  y² = x(x − n)(x + n).  The classes of T1 and T2 are (n, 2) and (−n, −2n):
    kernel_T1_gen   x = n·s², x − n = 2·r²       ⇒ x(P + T1) = x₂(Q)   (v = (x − n)⁻¹; x' = (y s⁻¹ v)², x' − n = (2nrv)²)
    kernel_T2_gen   x = −n·s², x − n = −2n·r²    ⇒ x(P + T2) = x₂(Q)   (v = (x + n)⁻¹; x' = (y s⁻¹ v)², x' − n = (y r⁻¹ v)²)
    kernel_T1_Q, kernel_T2_Q   the same for E_42486 over ℚ
  Lean 4 core plus bsd/Kernel3.
-/
import bsd.Kernel3

namespace Kernel4
open DetChain LibRing TrianglePoint

section gen
variable {R : Type} (K : CRing R)

theorem perm1 (n x : R) : DescentHomFull.f K K.zero n (K.neg n) x = DescentHomFull.f K n K.zero (K.neg n) x := by
  unfold DescentHomFull.f LibRing.sub; lib_ring

theorem perm2 (n x : R) : DescentHomFull.f K K.zero n (K.neg n) x = DescentHomFull.f K (K.neg n) K.zero n x := by
  unfold DescentHomFull.f LibRing.sub; lib_ring

theorem y_ne (hK : NoZD K) (n x y : R) (o : K.mul y y = DescentHomFull.f K K.zero n (K.neg n) x)
    (hx0 : sub K x K.zero ≠ K.zero) (hxn : sub K x n ≠ K.zero) (hxm : sub K x (K.neg n) ≠ K.zero) :
    y ≠ K.zero := fun h => by
  have e : DescentHomFull.f K K.zero n (K.neg n) x = K.zero := o.symm.trans (by rw [h]; lib_ring)
  unfold DescentHomFull.f at e
  cases hK _ _ e with
  | inl h' => cases hK _ _ h' with
    | inl h'' => exact hx0 h''
    | inr h'' => exact hxn h''
  | inr h' => exact hxm h'

theorem sub0_ne (x : R) (hx : x ≠ K.zero) : sub K x K.zero ≠ K.zero := fun h => hx (by
  calc x = sub K x K.zero := by unfold LibRing.sub; lib_ring
    _ = K.zero := h)

/-- **Class of T1 ⇒ P + T1 ∈ 2E (x-level), generic.** -/
theorem kernel_T1_gen (hK : NoZD K) (inv : R → R) (hinv : ∀ a, a ≠ K.zero → K.mul a (inv a) = K.one)
    (h2 : two K K.one ≠ K.zero) (n x y s r : R) (hn : n ≠ K.zero)
    (o : K.mul y y = DescentHomFull.f K K.zero n (K.neg n) x)
    (hs : x = K.mul n (K.mul s s)) (hr : sub K x n = K.mul (two K K.one) (K.mul r r))
    (hx : x ≠ K.zero) (hxn : sub K x n ≠ K.zero) (hxm : sub K x (K.neg n) ≠ K.zero) :
    ∃ xq yq w : R, K.mul yq yq = DescentHomFull.f K K.zero n (K.neg n) xq ∧ K.mul (two K yq) w = K.one ∧
      DoublingGen.x2 K K.zero n (K.neg n) xq w = TorTrans.xT K n K.zero (K.neg n) (inv (sub K x n)) := by
  have hy := y_ne K hK n x y o (sub0_ne K x hx) hxn hxm
  have hv := hinv (sub K x n) hxn
  generalize inv (sub K x n) = v at hv ⊢
  have hv0 := Kernel3.ne_of_inv_r K h2 _ _ hv
  have hs0 : s ≠ K.zero := fun h => hx (by rw [hs, h]; lib_ring)
  have hr0 : r ≠ K.zero := fun h => hxn (by rw [hr, h]; lib_ring)
  have his := hinv s hs0
  have o' : K.mul (TorTrans.yT K n K.zero (K.neg n) y v) (TorTrans.yT K n K.zero (K.neg n) y v)
      = DescentHomFull.f K K.zero n (K.neg n) (TorTrans.xT K n K.zero (K.neg n) v) :=
    (TorTrans.tor_on K n K.zero (K.neg n) x y v (o.trans (perm1 K n x)) hv).trans (perm1 K n _).symm
  have hr' : sub K (TorTrans.xT K n K.zero (K.neg n) v) n
      = K.mul (K.mul (K.mul (K.mul (two K K.one) n) r) v) (K.mul (K.mul (K.mul (two K K.one) n) r) v) := by
    calc sub K (TorTrans.xT K n K.zero (K.neg n) v) n
        = K.mul (K.mul (TorTrans.A K n K.zero (K.neg n)) (sub K x n)) (K.mul v v) :=
          TorTrans.tor_d1 K n K.zero (K.neg n) x v hv
      _ = K.mul (K.mul (TorTrans.A K n K.zero (K.neg n)) (K.mul (two K K.one) (K.mul r r))) (K.mul v v) := by
          rw [hr]
      _ = _ := by unfold TorTrans.A TrianglePoint.two LibRing.sub; lib_ring
  have hx0s : sub K x K.zero = K.mul n (K.mul s s) := by
    rw [← hs]; unfold LibRing.sub; lib_ring
  have ef : DescentHomFull.f K K.zero n (K.neg n) x
      = K.mul (K.mul (sub K x K.zero) (sub K x n)) (sub K x (K.neg n)) := rfl
  have hs' : TorTrans.xT K n K.zero (K.neg n) v
      = K.mul (K.mul (K.mul y (inv s)) v) (K.mul (K.mul y (inv s)) v) := by
    calc TorTrans.xT K n K.zero (K.neg n) v = sub K (TorTrans.xT K n K.zero (K.neg n) v) K.zero := by
          unfold LibRing.sub; lib_ring
      _ = K.mul (K.mul (K.mul (sub K n K.zero) (sub K x (K.neg n))) (sub K x n)) (K.mul v v) :=
          TorTrans.tor_d2 K n K.zero (K.neg n) x v hv
      _ = K.mul (K.mul (K.mul (K.mul (K.mul n (K.mul s s)) (sub K x n)) (sub K x (K.neg n)))
            (K.mul (inv s) (inv s))) (K.mul v v) := by
          rw [show K.mul (K.mul (K.mul (K.mul n (K.mul s s)) (sub K x n)) (sub K x (K.neg n)))
                (K.mul (inv s) (inv s))
              = K.mul (K.mul (K.mul n (sub K x n)) (sub K x (K.neg n)))
                  (K.mul (K.mul s (inv s)) (K.mul s (inv s))) by lib_ring, his]
          unfold LibRing.sub; lib_ring
      _ = K.mul (K.mul (K.mul (K.mul (sub K x K.zero) (sub K x n)) (sub K x (K.neg n)))
            (K.mul (inv s) (inv s))) (K.mul v v) := by rw [hx0s]
      _ = K.mul (K.mul (K.mul y y) (K.mul (inv s) (inv s))) (K.mul v v) := by rw [← ef, ← o]
      _ = _ := by lib_ring
  have hs1 : K.mul (K.mul y (inv s)) v ≠ K.zero :=
    Kernel2.mul_ne_gen K hK _ _ (Kernel2.mul_ne_gen K hK _ _ hy (Kernel3.ne_of_inv_r K h2 _ _ his)) hv0
  have hr1 : K.mul (K.mul (K.mul (two K K.one) n) r) v ≠ K.zero :=
    Kernel2.mul_ne_gen K hK _ _ (Kernel2.mul_ne_gen K hK _ _ (Kernel2.mul_ne_gen K hK _ _ h2 hn) hr0) hv0
  have hx' : TorTrans.xT K n K.zero (K.neg n) v ≠ K.zero := by
    rw [hs']; exact Kernel2.mul_ne_gen K hK _ _ hs1 hs1
  have hxn' : sub K (TorTrans.xT K n K.zero (K.neg n) v) n ≠ K.zero := by
    rw [hr']; exact Kernel2.mul_ne_gen K hK _ _ hr1 hr1
  exact Kernel2.kernel_gen K hK inv hinv h2 n _ _ _ _ hn o' hs' hr' hx' hxn'

/-- **Class of T2 ⇒ P + T2 ∈ 2E (x-level), generic.** -/
theorem kernel_T2_gen (hK : NoZD K) (inv : R → R) (hinv : ∀ a, a ≠ K.zero → K.mul a (inv a) = K.one)
    (h2 : two K K.one ≠ K.zero) (n x y s r : R) (hn : n ≠ K.zero)
    (o : K.mul y y = DescentHomFull.f K K.zero n (K.neg n) x)
    (hs : x = K.mul (K.neg n) (K.mul s s)) (hr : sub K x n = K.mul (K.neg (K.add n n)) (K.mul r r))
    (hx : x ≠ K.zero) (hxn : sub K x n ≠ K.zero) (hxm : sub K x (K.neg n) ≠ K.zero) :
    ∃ xq yq w : R, K.mul yq yq = DescentHomFull.f K K.zero n (K.neg n) xq ∧ K.mul (two K yq) w = K.one ∧
      DoublingGen.x2 K K.zero n (K.neg n) xq w = TorTrans.xT K (K.neg n) K.zero n (inv (sub K x (K.neg n))) := by
  have hy := y_ne K hK n x y o (sub0_ne K x hx) hxn hxm
  have hv := hinv (sub K x (K.neg n)) hxm
  generalize inv (sub K x (K.neg n)) = v at hv ⊢
  have hv0 := Kernel3.ne_of_inv_r K h2 _ _ hv
  have hs0 : s ≠ K.zero := fun h => hx (by rw [hs, h]; lib_ring)
  have hr0 : r ≠ K.zero := fun h => hxn (by rw [hr, h]; lib_ring)
  have his := hinv s hs0
  have hir := hinv r hr0
  have o' : K.mul (TorTrans.yT K (K.neg n) K.zero n y v) (TorTrans.yT K (K.neg n) K.zero n y v)
      = DescentHomFull.f K K.zero n (K.neg n) (TorTrans.xT K (K.neg n) K.zero n v) :=
    (TorTrans.tor_on K (K.neg n) K.zero n x y v (o.trans (perm2 K n x)) hv).trans (perm2 K n _).symm
  have hx0s : sub K x K.zero = K.mul (K.neg n) (K.mul s s) := by
    rw [← hs]; unfold LibRing.sub; lib_ring
  have ef : DescentHomFull.f K K.zero n (K.neg n) x
      = K.mul (K.mul (sub K x K.zero) (sub K x n)) (sub K x (K.neg n)) := rfl
  have hs' : TorTrans.xT K (K.neg n) K.zero n v
      = K.mul (K.mul (K.mul y (inv s)) v) (K.mul (K.mul y (inv s)) v) := by
    calc TorTrans.xT K (K.neg n) K.zero n v = sub K (TorTrans.xT K (K.neg n) K.zero n v) K.zero := by
          unfold LibRing.sub; lib_ring
      _ = K.mul (K.mul (K.mul (sub K (K.neg n) K.zero) (sub K x n)) (sub K x (K.neg n))) (K.mul v v) :=
          TorTrans.tor_d2 K (K.neg n) K.zero n x v hv
      _ = K.mul (K.mul (K.mul (K.mul (K.mul (K.neg n) (K.mul s s)) (sub K x n)) (sub K x (K.neg n)))
            (K.mul (inv s) (inv s))) (K.mul v v) := by
          rw [show K.mul (K.mul (K.mul (K.mul (K.neg n) (K.mul s s)) (sub K x n)) (sub K x (K.neg n)))
                (K.mul (inv s) (inv s))
              = K.mul (K.mul (K.mul (K.neg n) (sub K x n)) (sub K x (K.neg n)))
                  (K.mul (K.mul s (inv s)) (K.mul s (inv s))) by lib_ring, his]
          unfold LibRing.sub; lib_ring
      _ = K.mul (K.mul (K.mul (K.mul (sub K x K.zero) (sub K x n)) (sub K x (K.neg n)))
            (K.mul (inv s) (inv s))) (K.mul v v) := by rw [hx0s]
      _ = K.mul (K.mul (K.mul y y) (K.mul (inv s) (inv s))) (K.mul v v) := by rw [← ef, ← o]
      _ = _ := by lib_ring
  have hr' : sub K (TorTrans.xT K (K.neg n) K.zero n v) n
      = K.mul (K.mul (K.mul y (inv r)) v) (K.mul (K.mul y (inv r)) v) := by
    calc sub K (TorTrans.xT K (K.neg n) K.zero n v) n
        = K.mul (K.mul (K.mul (sub K (K.neg n) n) (sub K x K.zero)) (sub K x (K.neg n))) (K.mul v v) :=
          TorTrans.tor_d3 K (K.neg n) K.zero n x v hv
      _ = K.mul (K.mul (K.mul (K.mul (sub K x K.zero) (K.mul (K.neg (K.add n n)) (K.mul r r)))
            (sub K x (K.neg n))) (K.mul (inv r) (inv r))) (K.mul v v) := by
          rw [show K.mul (K.mul (K.mul (sub K x K.zero) (K.mul (K.neg (K.add n n)) (K.mul r r)))
                (sub K x (K.neg n))) (K.mul (inv r) (inv r))
              = K.mul (K.mul (K.mul (sub K x K.zero) (K.neg (K.add n n))) (sub K x (K.neg n)))
                  (K.mul (K.mul r (inv r)) (K.mul r (inv r))) by lib_ring, hir]
          unfold LibRing.sub; lib_ring
      _ = K.mul (K.mul (K.mul (K.mul (sub K x K.zero) (sub K x n)) (sub K x (K.neg n)))
            (K.mul (inv r) (inv r))) (K.mul v v) := by rw [hr]
      _ = K.mul (K.mul (K.mul y y) (K.mul (inv r) (inv r))) (K.mul v v) := by rw [← ef, ← o]
      _ = _ := by lib_ring
  have hs1 : K.mul (K.mul y (inv s)) v ≠ K.zero :=
    Kernel2.mul_ne_gen K hK _ _ (Kernel2.mul_ne_gen K hK _ _ hy (Kernel3.ne_of_inv_r K h2 _ _ his)) hv0
  have hr1 : K.mul (K.mul y (inv r)) v ≠ K.zero :=
    Kernel2.mul_ne_gen K hK _ _ (Kernel2.mul_ne_gen K hK _ _ hy (Kernel3.ne_of_inv_r K h2 _ _ hir)) hv0
  have hx' : TorTrans.xT K (K.neg n) K.zero n v ≠ K.zero := by
    rw [hs']; exact Kernel2.mul_ne_gen K hK _ _ hs1 hs1
  have hxn' : sub K (TorTrans.xT K (K.neg n) K.zero n v) n ≠ K.zero := by
    rw [hr']; exact Kernel2.mul_ne_gen K hK _ _ hr1 hr1
  exact Kernel2.kernel_gen K hK inv hinv h2 n _ _ _ _ hn o' hs' hr' hx' hxn'

end gen

open LibRat QModel

/-- **Class of T1 ⇒ P + T1 ∈ 2E for E_42486 (x-level).** -/
theorem kernel_T1_Q (x y s r : Q) (o : OnE x y) (hs : x = ratR.mul nQ (ratR.mul s s))
    (hr : sub ratR x nQ = ratR.mul (two ratR ratR.one) (ratR.mul r r))
    (hx : x ≠ zeroQ) (hxn : sub ratR x nQ ≠ zeroQ) (hxm : sub ratR x (negQ nQ) ≠ zeroQ) :
    ∃ xq yq w : Q, OnE xq yq ∧ ratR.mul (two ratR yq) w = ratR.one ∧
      DoublingGen.x2 ratR zeroQ nQ (negQ nQ) xq w = TorTrans.xT ratR nQ zeroQ (negQ nQ) (invQ (sub ratR x nQ)) :=
  kernel_T1_gen ratR rat_noZD invQ mul_invQ Kernel2.two_one_ne nQ x y s r Kernel2.nQ_ne o hs hr hx hxn hxm

/-- **Class of T2 ⇒ P + T2 ∈ 2E for E_42486 (x-level).** -/
theorem kernel_T2_Q (x y s r : Q) (o : OnE x y) (hs : x = ratR.mul (negQ nQ) (ratR.mul s s))
    (hr : sub ratR x nQ = ratR.mul (ratR.neg (ratR.add nQ nQ)) (ratR.mul r r))
    (hx : x ≠ zeroQ) (hxn : sub ratR x nQ ≠ zeroQ) (hxm : sub ratR x (negQ nQ) ≠ zeroQ) :
    ∃ xq yq w : Q, OnE xq yq ∧ ratR.mul (two ratR yq) w = ratR.one ∧
      DoublingGen.x2 ratR zeroQ nQ (negQ nQ) xq w
        = TorTrans.xT ratR (negQ nQ) zeroQ nQ (invQ (sub ratR x (negQ nQ))) :=
  kernel_T2_gen ratR rat_noZD invQ mul_invQ Kernel2.two_one_ne nQ x y s r Kernel2.nQ_ne o hs hr hx hxn hxm

end Kernel4

#print axioms Kernel4.perm1
#print axioms Kernel4.perm2
#print axioms Kernel4.y_ne
#print axioms Kernel4.sub0_ne
#print axioms Kernel4.kernel_T1_gen
#print axioms Kernel4.kernel_T2_gen
#print axioms Kernel4.kernel_T1_Q
#print axioms Kernel4.kernel_T2_Q
