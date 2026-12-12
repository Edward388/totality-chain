/-
  bsd/TorCls12.lean — T39 (goal G289e-7b3, case 3b for T1 = (n, 0) and T2 = (−n, 0)): for P = (x, y) of E_42486 away
  from E[2] with class (γ₁, γ₂), the translates P + T1 and P + T2 are away from E[2] with classes
  (KN ⊕ γ₁, K2 ⊕ γ₂) and (KT0 ⊕ γ₁, Km2N ⊕ γ₂), the classes of T1 = ((n), (2)) and T2 = ((−n), (−2n)).
      P + T1:  x' − n = 2n²(x − n)v²,  x' = n(x + n)(x − n)v²,  x' + n = 2n·x(x − n)v²          (v = (x − n)⁻¹)
      P + T2:  x' + n = 2n²(x + n)v²,  x' = (−n)(x − n)(x + n)v²,  x' − n = (−2n)·x(x + n)v²   (v = (x + n)⁻¹)
    g1_xn, g1_x0, g2_x0, g2_xn     the products, any commutative ring
    xor3b, xor3c, xor3d            B5 identities
    cls_T1, cls_T2                 ND and the classes of the translates
  Lean 4 core plus bsd/TorCls0.
-/
import bsd.TorCls0

namespace TorCls12
open DetChain LibRing

section gen
variable {R : Type} (K : CRing R)

theorem g1_xn (e1 e2 e3 x2 v r w c0 c1 cg2 : R) (hA : TorTrans.A K e1 e2 e3 = K.mul c0 (K.mul c1 (K.mul w w)))
    (hr : sub K x2 e1 = K.mul cg2 (K.mul r r)) (hv : K.mul (sub K x2 e1) v = K.one) :
    sub K (TorTrans.xT K e1 e2 e3 v) e1
      = K.mul (K.mul (K.mul c0 c1) cg2) (K.mul (K.mul (K.mul w r) v) (K.mul (K.mul w r) v)) := by
  rw [TorTrans.tor_d1 K e1 e2 e3 x2 v hv, hA, hr]; lib_ring

theorem g1_x0 (e1 e2 e3 x2 v r T c0 cg12 cg2 : R) (h0 : sub K e1 e2 = c0)
    (hm : sub K x2 e3 = K.mul cg12 (K.mul T T)) (hr : sub K x2 e1 = K.mul cg2 (K.mul r r))
    (hv : K.mul (sub K x2 e1) v = K.one) :
    sub K (TorTrans.xT K e1 e2 e3 v) e2
      = K.mul (K.mul (K.mul c0 cg12) cg2) (K.mul (K.mul (K.mul T r) v) (K.mul (K.mul T r) v)) := by
  rw [TorTrans.tor_d2 K e1 e2 e3 x2 v hv, hm, hr, h0]; lib_ring

theorem g2_x0 (e1 e2 e3 x2 v r T c0 cg2 cg12 : R) (h0 : sub K e1 e2 = c0)
    (hr : sub K x2 e3 = K.mul cg2 (K.mul r r)) (hm : sub K x2 e1 = K.mul cg12 (K.mul T T))
    (hv : K.mul (sub K x2 e1) v = K.one) :
    sub K (TorTrans.xT K e1 e2 e3 v) e2
      = K.mul (K.mul (K.mul c0 cg2) cg12) (K.mul (K.mul (K.mul r T) v) (K.mul (K.mul r T) v)) := by
  rw [TorTrans.tor_d2 K e1 e2 e3 x2 v hv, hr, hm, h0]; lib_ring

theorem g2_xn (e1 e2 e3 x2 v s T c0 c2 cg1 cg12 : R) (h0 : sub K e1 e3 = K.mul c0 (K.mul c2 c2))
    (hx2 : sub K x2 e2 = K.mul cg1 (K.mul s s)) (hm : sub K x2 e1 = K.mul cg12 (K.mul T T))
    (hv : K.mul (sub K x2 e1) v = K.one) :
    sub K (TorTrans.xT K e1 e2 e3 v) e3
      = K.mul (K.mul (K.mul c0 cg1) cg12) (K.mul (K.mul (K.mul (K.mul c2 s) T) v) (K.mul (K.mul (K.mul c2 s) T) v)) := by
  rw [TorTrans.tor_d3 K e1 e2 e3 x2 v hv, hm, h0, hx2]; lib_ring

theorem two_n_ne (hK : NoZD K) (h2 : TrianglePoint.two K K.one ≠ K.zero) (n : R) (hn : n ≠ K.zero) :
    sub K n (K.neg n) ≠ K.zero := fun h =>
  Kernel2.mul_ne_gen K hK _ _ h2 hn
    ((show K.mul (TrianglePoint.two K K.one) n = sub K n (K.neg n) by
      unfold TrianglePoint.two LibRing.sub; lib_ring).trans h)

theorem two_n_ne' (hK : NoZD K) (h2 : TrianglePoint.two K K.one ≠ K.zero) (n : R) (hn : n ≠ K.zero) :
    sub K (K.neg n) n ≠ K.zero := fun h =>
  Kernel2.mul_ne_gen K hK _ _ h2 hn
    ((show K.mul (TrianglePoint.two K K.one) n = K.neg (sub K (K.neg n) n) by
      unfold TrianglePoint.two LibRing.sub; lib_ring).trans (by rw [h]; lib_ring))

end gen

open LibRat QModel QCls B5S TransStep TransStep2 StepFull DblCls TorCls0

theorem bxor3b : ∀ x y z : Bool, Bool.xor (Bool.xor x (Bool.xor y z)) z = Bool.xor x y := by
  intro x y z; cases x <;> cases y <;> cases z <;> rfl

theorem bxor3c : ∀ x y z : Bool, Bool.xor (Bool.xor x y) (Bool.xor z y) = Bool.xor x z := by
  intro x y z; cases x <;> cases y <;> cases z <;> rfl

theorem bxor3d : ∀ x y z : Bool, Bool.xor (Bool.xor x y) (Bool.xor y z) = Bool.xor x z := by
  intro x y z; cases x <;> cases y <;> cases z <;> rfl

theorem xor3b (a b c : B5) : (a.xor (b.xor c)).xor c = a.xor b := by
  cases a with
  | mk s1 a1 b1 c1 d1 =>
    cases b with
    | mk s2 a2 b2 c2 d2 =>
      cases c with
      | mk s3 a3 b3 c3 d3 =>
        show B5.mk (Bool.xor (Bool.xor s1 (Bool.xor s2 s3)) s3) (Bool.xor (Bool.xor a1 (Bool.xor a2 a3)) a3) (Bool.xor (Bool.xor b1 (Bool.xor b2 b3)) b3) (Bool.xor (Bool.xor c1 (Bool.xor c2 c3)) c3) (Bool.xor (Bool.xor d1 (Bool.xor d2 d3)) d3)
          = B5.mk (Bool.xor s1 s2) (Bool.xor a1 a2) (Bool.xor b1 b2) (Bool.xor c1 c2) (Bool.xor d1 d2)
        rw [bxor3b s1 s2 s3, bxor3b a1 a2 a3, bxor3b b1 b2 b3, bxor3b c1 c2 c3, bxor3b d1 d2 d3]

theorem xor3c (a b c : B5) : (a.xor b).xor (c.xor b) = a.xor c := by
  cases a with
  | mk s1 a1 b1 c1 d1 =>
    cases b with
    | mk s2 a2 b2 c2 d2 =>
      cases c with
      | mk s3 a3 b3 c3 d3 =>
        show B5.mk (Bool.xor (Bool.xor s1 s2) (Bool.xor s3 s2)) (Bool.xor (Bool.xor a1 a2) (Bool.xor a3 a2)) (Bool.xor (Bool.xor b1 b2) (Bool.xor b3 b2)) (Bool.xor (Bool.xor c1 c2) (Bool.xor c3 c2)) (Bool.xor (Bool.xor d1 d2) (Bool.xor d3 d2))
          = B5.mk (Bool.xor s1 s3) (Bool.xor a1 a3) (Bool.xor b1 b3) (Bool.xor c1 c3) (Bool.xor d1 d3)
        rw [bxor3c s1 s2 s3, bxor3c a1 a2 a3, bxor3c b1 b2 b3, bxor3c c1 c2 c3, bxor3c d1 d2 d3]

theorem xor3d (a b c : B5) : (a.xor b).xor (b.xor c) = a.xor c := by
  cases a with
  | mk s1 a1 b1 c1 d1 =>
    cases b with
    | mk s2 a2 b2 c2 d2 =>
      cases c with
      | mk s3 a3 b3 c3 d3 =>
        show B5.mk (Bool.xor (Bool.xor s1 s2) (Bool.xor s2 s3)) (Bool.xor (Bool.xor a1 a2) (Bool.xor a2 a3)) (Bool.xor (Bool.xor b1 b2) (Bool.xor b2 b3)) (Bool.xor (Bool.xor c1 c2) (Bool.xor c2 c3)) (Bool.xor (Bool.xor d1 d2) (Bool.xor d2 d3))
          = B5.mk (Bool.xor s1 s3) (Bool.xor a1 a3) (Bool.xor b1 b3) (Bool.xor c1 c3) (Bool.xor d1 d3)
        rw [bxor3d s1 s2 s3, bxor3d a1 a2 a3, bxor3d b1 b2 b3, bxor3d c1 c2 c3, bxor3d d1 d2 d3]

/-- the class of 2 -/
def K2 : B5 := ⟨false, true, false, false, false⟩

theorem cqK2 : cq K2 = TrianglePoint.two ratR ratR.one := rfl

theorem c2_ne : castQ 2 ≠ zeroQ := normQ_ne_zero (Nat.succ_pos 0) two_ne

/-- **The translate by T1 is away from E[2] with class (KN ⊕ γ₁, K2 ⊕ γ₂).** -/
theorem cls_T1 (x2 y2 : Q) (o : OnE x2 y2) (nd : ND x2) (γ1 γ2 : B5) (hc : HC x2 γ1 γ2) :
    ND (TorTrans.xT ratR nQ zeroQ (negQ nQ) (invQ (sub ratR x2 nQ))) ∧
      HC (TorTrans.xT ratR nQ zeroQ (negQ nQ) (invQ (sub ratR x2 nQ))) (KN.xor γ1) (K2.xor γ2) := by
  obtain ⟨T, eT⟩ := cls3 x2 y2 o γ1 γ2 hc nd.1 nd.2.1
  have hT : T ≠ zeroQ := T_ne _ _ T nd.2.2 eT
  obtain ⟨s, r, _, hr, _, exn⟩ := hc
  have h0x : sub ratR x2 zeroQ ≠ zeroQ := fun h => nd.1 ((sub0 x2).symm.trans h)
  have hv := mul_invQ _ nd.2.1
  have hv0 : invQ (sub ratR x2 nQ) ≠ zeroQ := Kernel3.ne_of_inv_r ratR Kernel2.two_one_ne _ _ hv
  have tn0 : sub ratR nQ zeroQ = cq KN := tor_n0
  have hnm : sub ratR nQ (negQ nQ) = ratR.mul (cq K2N) (ratR.mul (castQ 2) (castQ 2)) :=
    tor_nm.trans ((castQ_mul _ _).trans (congrArg (ratR.mul (cq K2N)) (castQ_mul 2 2)))
  have hA1 : TorTrans.A ratR nQ zeroQ (negQ nQ) = ratR.mul (cq KN) (ratR.mul (cq K2N) (ratR.mul (castQ 2) (castQ 2))) := by
    unfold TorTrans.A; rw [tn0, hnm]
  have A := g1_xn ratR nQ zeroQ (negQ nQ) x2 _ r (castQ 2) (cq KN) (cq K2N) (cq γ2) hA1 exn hv
  have B := g1_x0 ratR nQ zeroQ (negQ nQ) x2 _ r T (cq KN) (cq (γ1.xor γ2)) (cq γ2) tn0 eT exn hv
  have C := TorTrans.tor_d3 ratR nQ zeroQ (negQ nQ) x2 _ hv
  generalize invQ (sub ratR x2 nQ) = v at hv hv0 A B C ⊢
  generalize TorTrans.xT ratR nQ zeroQ (negQ nQ) v = X at A B C ⊢
  have A' := A.trans (prod3 KN K2N γ2 _)
  rw [show KN.xor K2N = K2 from rfl] at A'
  have B' := B.trans (prod3 KN (γ1.xor γ2) γ2 _)
  rw [xor3b] at B'
  have k : sub ratR nQ (negQ nQ) ≠ zeroQ := fun h =>
    mul_ne _ _ (cq_ne _) (mul_ne _ _ c2_ne c2_ne) (hnm.symm.trans h)
  have nx0 := ne_of_eqQ B' (mul_ne _ _ (cq_ne _)
      (mul_ne _ _ (mul_ne _ _ (mul_ne _ _ (cq_ne _) (cq_ne _)) (mul_ne _ _ (mul_ne _ _ hT hr) hv0))
        (mul_ne _ _ (mul_ne _ _ (cq_ne _) (cq_ne _)) (mul_ne _ _ (mul_ne _ _ hT hr) hv0))))
  have nxn := ne_of_eqQ A' (mul_ne _ _ (cq_ne _)
      (mul_ne _ _ (mul_ne _ _ (mul_ne _ _ (cq_ne _) (cq_ne _)) (mul_ne _ _ (mul_ne _ _ c2_ne hr) hv0))
        (mul_ne _ _ (mul_ne _ _ (cq_ne _) (cq_ne _)) (mul_ne _ _ (mul_ne _ _ c2_ne hr) hv0))))
  have nxm := ne_of_eqQ C (mul_ne _ _ (mul_ne _ _ (mul_ne _ _ k h0x) nd.2.1) (mul_ne _ _ hv0 hv0))
  refine ⟨⟨ne_of_eqQ (sub0 X).symm nx0, nxn, nxm⟩, ?_⟩
  unfold HC HasCls
  refine ⟨_, _, ?_, ?_, (sub0 X).symm.trans B', A'⟩
  · exact mul_ne _ _ (mul_ne _ _ (cq_ne _) (cq_ne _)) (mul_ne _ _ (mul_ne _ _ hT hr) hv0)
  · exact mul_ne _ _ (mul_ne _ _ (cq_ne _) (cq_ne _)) (mul_ne _ _ (mul_ne _ _ c2_ne hr) hv0)

/-- **The translate by T2 is away from E[2] with class (KT0 ⊕ γ₁, Km2N ⊕ γ₂).** -/
theorem cls_T2 (x2 y2 : Q) (o : OnE x2 y2) (nd : ND x2) (γ1 γ2 : B5) (hc : HC x2 γ1 γ2) :
    ND (TorTrans.xT ratR (negQ nQ) zeroQ nQ (invQ (sub ratR x2 (negQ nQ)))) ∧
      HC (TorTrans.xT ratR (negQ nQ) zeroQ nQ (invQ (sub ratR x2 (negQ nQ)))) (KT0.xor γ1) (Km2N.xor γ2) := by
  obtain ⟨T, eT⟩ := cls3 x2 y2 o γ1 γ2 hc nd.1 nd.2.1
  have hT : T ≠ zeroQ := T_ne _ _ T nd.2.2 eT
  obtain ⟨s, r, hs, hr, ex, exn⟩ := hc
  have hv := mul_invQ _ nd.2.2
  have hv0 : invQ (sub ratR x2 (negQ nQ)) ≠ zeroQ := Kernel3.ne_of_inv_r ratR Kernel2.two_one_ne _ _ hv
  have hmn : sub ratR (negQ nQ) nQ = ratR.mul (cq Km2N) (ratR.mul (castQ 2) (castQ 2)) :=
    tor_mn.trans ((castQ_mul _ _).trans (congrArg (ratR.mul (cq Km2N)) (castQ_mul 2 2)))
  have tm0 : sub ratR (negQ nQ) zeroQ = cq KT0 := tor_m0
  have ex0 : sub ratR x2 zeroQ = ratR.mul (cq γ1) (ratR.mul s s) := (sub0 x2).trans ex
  have A := g2_x0 ratR (negQ nQ) zeroQ nQ x2 _ r T (cq KT0) (cq γ2) (cq (γ1.xor γ2)) tm0 exn eT hv
  have B := g2_xn ratR (negQ nQ) zeroQ nQ x2 _ s T (cq Km2N) (castQ 2) (cq γ1) (cq (γ1.xor γ2)) hmn ex0 eT hv
  have C := TorTrans.tor_d1 ratR (negQ nQ) zeroQ nQ x2 _ hv
  generalize invQ (sub ratR x2 (negQ nQ)) = v at hv hv0 A B C ⊢
  generalize TorTrans.xT ratR (negQ nQ) zeroQ nQ v = X at A B C ⊢
  have A' := A.trans (prod3 KT0 γ2 (γ1.xor γ2) _)
  rw [xor3c] at A'
  have B' := B.trans (prod3 Km2N γ1 (γ1.xor γ2) _)
  rw [xor3d] at B'
  have k1 : sub ratR (negQ nQ) zeroQ ≠ zeroQ := fun h => cq_ne KT0 (tor_m0.symm.trans h)
  have k2 : sub ratR (negQ nQ) nQ ≠ zeroQ := fun h =>
    mul_ne _ _ (cq_ne _) (mul_ne _ _ c2_ne c2_ne) (hmn.symm.trans h)
  have hA : TorTrans.A ratR (negQ nQ) zeroQ nQ ≠ zeroQ := mul_ne _ _ k1 k2
  have nx0 := ne_of_eqQ A' (mul_ne _ _ (cq_ne _)
      (mul_ne _ _ (mul_ne _ _ (mul_ne _ _ (cq_ne _) (cq_ne _)) (mul_ne _ _ (mul_ne _ _ hr hT) hv0))
        (mul_ne _ _ (mul_ne _ _ (cq_ne _) (cq_ne _)) (mul_ne _ _ (mul_ne _ _ hr hT) hv0))))
  have nxn := ne_of_eqQ B' (mul_ne _ _ (cq_ne _)
      (mul_ne _ _ (mul_ne _ _ (mul_ne _ _ (cq_ne _) (cq_ne _)) (mul_ne _ _ (mul_ne _ _ (mul_ne _ _ c2_ne hs) hT) hv0))
        (mul_ne _ _ (mul_ne _ _ (cq_ne _) (cq_ne _)) (mul_ne _ _ (mul_ne _ _ (mul_ne _ _ c2_ne hs) hT) hv0))))
  have nxm := ne_of_eqQ C (mul_ne _ _ (mul_ne _ _ hA nd.2.2) (mul_ne _ _ hv0 hv0))
  refine ⟨⟨ne_of_eqQ (sub0 X).symm nx0, nxn, nxm⟩, ?_⟩
  unfold HC HasCls
  refine ⟨_, _, ?_, ?_, (sub0 X).symm.trans A', B'⟩
  · exact mul_ne _ _ (mul_ne _ _ (cq_ne _) (cq_ne _)) (mul_ne _ _ (mul_ne _ _ hr hT) hv0)
  · exact mul_ne _ _ (mul_ne _ _ (cq_ne _) (cq_ne _)) (mul_ne _ _ (mul_ne _ _ (mul_ne _ _ c2_ne hs) hT) hv0)

end TorCls12

#print axioms TorCls12.g1_xn
#print axioms TorCls12.g1_x0
#print axioms TorCls12.g2_x0
#print axioms TorCls12.g2_xn
#print axioms TorCls12.two_n_ne
#print axioms TorCls12.two_n_ne'
#print axioms TorCls12.bxor3b
#print axioms TorCls12.bxor3c
#print axioms TorCls12.bxor3d
#print axioms TorCls12.xor3b
#print axioms TorCls12.xor3c
#print axioms TorCls12.xor3d
#print axioms TorCls12.cqK2
#print axioms TorCls12.cls_T1
#print axioms TorCls12.c2_ne
#print axioms TorCls12.cls_T2
