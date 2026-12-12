/-
  bsd/DblCls.lean — T39 (goal G289e-7b3): the doubled point 2P of a rational point P of E_42486 (2y ≠ 0) lies away
  from E[2] and has the trivial 2-descent class.  x₂ − eᵢ = (gᵢ·w)² for each root (bsd/DoublingGen.dbl_sq with the
  roots permuted); x₂ = 0, n, −n would make −n, n or −n a rational square, which the class bits forbid (bits_of_eq).
    x2_perm12, x2_perm13, f_perm12, f_perm13     symmetry of x₂ and f in the roots
    dbl_sq1, dbl_sq2, dbl_sq3                     x₂ − eᵢ is a square, i = 1, 2, 3
    cq0, no_sq                                    cq 0 = 1; castQ(cls κ) is not a square for κ ≠ 0
    dbl_nd_cls                                    ND (x₂) and class (0, 0)
  Lean 4 core plus bsd/TransStep2, bsd/Kernel2.
-/
import bsd.TransStep2
import bsd.Kernel2

namespace DblCls
open DetChain LibRing TrianglePoint

section gen
variable {R : Type} (K : CRing R)

theorem x2_perm12 (e1 e2 e3 x w : R) : DoublingGen.x2 K e1 e2 e3 x w = DoublingGen.x2 K e2 e1 e3 x w := by
  unfold DoublingGen.x2 DoublingGen.f' TrianglePoint.sq TrianglePoint.two; lib_ring

theorem x2_perm13 (e1 e2 e3 x w : R) : DoublingGen.x2 K e1 e2 e3 x w = DoublingGen.x2 K e3 e2 e1 x w := by
  unfold DoublingGen.x2 DoublingGen.f' TrianglePoint.sq TrianglePoint.two; lib_ring

theorem f_perm12 (e1 e2 e3 x : R) : DescentHomFull.f K e1 e2 e3 x = DoublingGen.f K e2 e1 e3 x := by
  unfold DescentHomFull.f DoublingGen.f LibRing.sub; lib_ring

theorem f_perm13 (e1 e2 e3 x : R) : DescentHomFull.f K e1 e2 e3 x = DoublingGen.f K e3 e2 e1 x := by
  unfold DescentHomFull.f DoublingGen.f LibRing.sub; lib_ring

theorem dbl_sq1 (e1 e2 e3 x y w : R) (hy : K.mul y y = DescentHomFull.f K e1 e2 e3 x)
    (hw : K.mul (two K y) w = K.one) :
    sub K (DoublingGen.x2 K e1 e2 e3 x w) e1 = sq K (K.mul (DoublingGen.g K e1 e2 e3 x) w) :=
  DoublingGen.dbl_sq K e1 e2 e3 x y w (hy.trans (Kernel2.f_bridge K e1 e2 e3 x).symm) hw

theorem dbl_sq2 (e1 e2 e3 x y w : R) (hy : K.mul y y = DescentHomFull.f K e1 e2 e3 x)
    (hw : K.mul (two K y) w = K.one) :
    sub K (DoublingGen.x2 K e1 e2 e3 x w) e2 = sq K (K.mul (DoublingGen.g K e2 e1 e3 x) w) := by
  have h := DoublingGen.dbl_sq K e2 e1 e3 x y w (hy.trans (f_perm12 K e1 e2 e3 x)) hw
  rw [← x2_perm12 K e1 e2 e3 x w] at h
  exact h

theorem dbl_sq3 (e1 e2 e3 x y w : R) (hy : K.mul y y = DescentHomFull.f K e1 e2 e3 x)
    (hw : K.mul (two K y) w = K.one) :
    sub K (DoublingGen.x2 K e1 e2 e3 x w) e3 = sq K (K.mul (DoublingGen.g K e3 e2 e1 x) w) := by
  have h := DoublingGen.dbl_sq K e3 e2 e1 x y w (hy.trans (f_perm13 K e1 e2 e3 x)) hw
  rw [← x2_perm13 K e1 e2 e3 x w] at h
  exact h

end gen

open LibRat QModel QCls B5S TransStep TransStep2

def z5 : B5 := ⟨false, false, false, false, false⟩

theorem cq0_one : cq z5 = ratR.one := rfl

theorem cq0 (a : Q) : ratR.mul (cq z5) a = a := by
  rw [cq0_one]; lib_ring

theorem no_sq (κ : B5) (hκ : κ ≠ z5) (T : Q) (h : castQ (κ.cls * (1 * 1)) = ratR.mul T T) : False :=
  hκ (bits_of_eq κ z5 1 one_ne T (h.trans (cq0 _).symm)).symm

theorem KT0_ne : KT0 ≠ z5 := fun h => Bool.noConfusion (congrArg B5.s h)
theorem KN_ne : KN ≠ z5 := fun h => Bool.noConfusion (congrArg B5.a h)

/-- **2P is away from E[2] with the trivial class.** -/
theorem dbl_nd_cls (x y w : Q) (o : OnE x y) (hw : ratR.mul (two ratR y) w = ratR.one) :
    ND (DoublingGen.x2 ratR zeroQ nQ (negQ nQ) x w) ∧ HC (DoublingGen.x2 ratR zeroQ nQ (negQ nQ) x w) z5 z5 := by
  have h0 := dbl_sq1 ratR zeroQ nQ (negQ nQ) x y w o hw
  have hn := dbl_sq2 ratR zeroQ nQ (negQ nQ) x y w o hw
  have hm := dbl_sq3 ratR zeroQ nQ (negQ nQ) x y w o hw
  generalize DoublingGen.x2 ratR zeroQ nQ (negQ nQ) x w = X at h0 hn hm ⊢
  have nx : X ≠ zeroQ := fun h => by
    rw [h] at hn
    exact no_sq KT0 KT0_ne _ (tor_0n.symm.trans hn)
  have nxn : sub ratR X nQ ≠ zeroQ := fun h => by
    have e := LibVieta.sub_zero_eq ratR _ _ h
    rw [e] at h0
    exact no_sq KN KN_ne _ (tor_n0.symm.trans h0)
  have nxm : sub ratR X (negQ nQ) ≠ zeroQ := fun h => by
    have e := LibVieta.sub_zero_eq ratR _ _ h
    rw [e] at h0
    exact no_sq KT0 KT0_ne _ (tor_m0.symm.trans h0)
  refine ⟨⟨nx, nxn, nxm⟩, ?_⟩
  have h0' : sub ratR X zeroQ ≠ zeroQ := fun h => nx ((sub0 X).symm.trans h)
  unfold HC HasCls
  refine ⟨ratR.mul (DoublingGen.g ratR zeroQ nQ (negQ nQ) x) w, ratR.mul (DoublingGen.g ratR nQ zeroQ (negQ nQ) x) w,
    T_ne z5 _ _ h0' (h0.trans (cq0 _).symm), T_ne z5 _ _ nxn (hn.trans (cq0 _).symm),
    (sub0 X).symm.trans (h0.trans (cq0 _).symm), hn.trans (cq0 _).symm⟩

end DblCls

#print axioms DblCls.x2_perm12
#print axioms DblCls.x2_perm13
#print axioms DblCls.f_perm12
#print axioms DblCls.f_perm13
#print axioms DblCls.dbl_sq1
#print axioms DblCls.dbl_sq2
#print axioms DblCls.dbl_sq3
#print axioms DblCls.cq0_one
#print axioms DblCls.cq0
#print axioms DblCls.no_sq
#print axioms DblCls.KT0_ne
#print axioms DblCls.KN_ne
#print axioms DblCls.dbl_nd_cls
