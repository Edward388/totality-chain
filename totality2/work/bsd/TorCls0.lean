/-
  bsd/TorCls0.lean — T39 (goal G289e-7b3, case 3b for T0 = (0, 0)): for a point P = (x, y) of E_42486 away from E[2]
  with class (γ₁, γ₂), the translate P + T0 (abscissa TorTrans.xT with e₁ = 0, v = x⁻¹) is away from E[2] with class
  (κ₁ ⊕ γ₁, κ₂ ⊕ γ₂), (κ₁, κ₂) = ((−1), (−n)) the class of T0.
      x' = (−1)·x·(nv)²,   x' − n = (−n)(x + n)·x·v²,   x' + n = n(x − n)·x·v²     (TorTrans.tor_d1..d3)
    gen_x, gen_xn, gen_xm      the three products, any commutative ring, class constants abstract
    sq_mul, prod2, prod3       c²w² = (cw)²; cq κ·cq γ and cq κ·cq γ·cq δ as one class times a square
    bxor3, xor3                (a ⊕ (b ⊕ c)) ⊕ b = a ⊕ c
    cls_T0                     ND and the class of P + T0
  Lean 4 core plus bsd/StepFull, bsd/DblCls, bsd/TorTrans.
-/
import bsd.StepFull
import bsd.DblCls
import bsd.TorTrans
import bsd.Kernel3

namespace TorCls0
open DetChain LibRing

section gen
variable {R : Type} (K : CRing R)

theorem gen_x (e1 e2 e3 x2 v s c0 cm c1 : R) (hA : TorTrans.A K e1 e2 e3 = K.mul c0 cm)
    (hx2 : sub K x2 e1 = K.mul c1 (K.mul s s)) (hv : K.mul (sub K x2 e1) v = K.one) :
    sub K (TorTrans.xT K e1 e2 e3 v) e1
      = K.mul (K.mul (K.mul c0 cm) c1) (K.mul (K.mul v s) (K.mul v s)) := by
  rw [TorTrans.tor_d1 K e1 e2 e3 x2 v hv, hA, hx2]; lib_ring

theorem gen_xn (e1 n e3 x2 v s T c1 c12 c0 : R) (h0 : sub K e1 n = c0) (hx2 : sub K x2 e1 = K.mul c1 (K.mul s s))
    (hm : sub K x2 e3 = K.mul c12 (K.mul T T)) (hv : K.mul (sub K x2 e1) v = K.one) :
    sub K (TorTrans.xT K e1 n e3 v) n
      = K.mul (K.mul (K.mul c0 c12) c1) (K.mul (K.mul (K.mul T s) v) (K.mul (K.mul T s) v)) := by
  rw [TorTrans.tor_d2 K e1 n e3 x2 v hv, hm, hx2, h0]; lib_ring

theorem gen_xm (n x2 v : R) (hv : K.mul (sub K x2 K.zero) v = K.one) :
    sub K (TorTrans.xT K K.zero n (K.neg n) v) (K.neg n)
      = K.mul (K.mul (K.mul (sub K K.zero (K.neg n)) (sub K x2 n)) (sub K x2 K.zero)) (K.mul v v) :=
  TorTrans.tor_d3 K K.zero n (K.neg n) x2 v hv

theorem sub0' (x : R) : sub K x K.zero = x := by unfold LibRing.sub; lib_ring

theorem sub_zero_neg (n : R) : n = sub K K.zero (K.neg n) := by unfold LibRing.sub; lib_ring

theorem sq_mul (c w : R) : K.mul (K.mul c c) (K.mul w w) = K.mul (K.mul c w) (K.mul c w) := by lib_ring

end gen

open LibRat QModel QCls B5S TransStep TransStep2 StepFull DblCls

theorem ne_of_eqQ {a b : Q} (h : a = b) (hb : b ≠ zeroQ) : a ≠ zeroQ := fun e => hb (h.symm.trans e)

theorem prod2 (κ γ : B5) (w : Q) :
    ratR.mul (ratR.mul (cq κ) (cq γ)) (ratR.mul w w)
      = ratR.mul (cq (κ.xor γ)) (ratR.mul (ratR.mul (cq (κ.and γ)) w) (ratR.mul (cq (κ.and γ)) w)) := by
  rw [cq_mul κ γ]; lib_ring

theorem prod3 (κ γ δ : B5) (w : Q) :
    ratR.mul (ratR.mul (ratR.mul (cq κ) (cq γ)) (cq δ)) (ratR.mul w w)
      = ratR.mul (cq ((κ.xor γ).xor δ))
          (ratR.mul (ratR.mul (ratR.mul (cq ((κ.xor γ).and δ)) (cq (κ.and γ))) w)
            (ratR.mul (ratR.mul (cq ((κ.xor γ).and δ)) (cq (κ.and γ))) w)) := by
  calc ratR.mul (ratR.mul (ratR.mul (cq κ) (cq γ)) (cq δ)) (ratR.mul w w)
      = ratR.mul (ratR.mul (cq (κ.xor γ)) (cq δ))
          (ratR.mul (ratR.mul (cq (κ.and γ)) (cq (κ.and γ))) (ratR.mul w w)) := by
        rw [cq_mul κ γ]; lib_ring
    _ = _ := by rw [cq_mul (κ.xor γ) δ]; lib_ring

theorem bxor3 : ∀ x y z : Bool, Bool.xor (Bool.xor x (Bool.xor y z)) y = Bool.xor x z := by
  intro x y z; cases x <;> cases y <;> cases z <;> rfl

theorem xor3 (a b c : B5) : (a.xor (b.xor c)).xor b = a.xor c := by
  cases a with
  | mk s1 a1 b1 c1 d1 =>
    cases b with
    | mk s2 a2 b2 c2 d2 =>
      cases c with
      | mk s3 a3 b3 c3 d3 =>
        show B5.mk (Bool.xor (Bool.xor s1 (Bool.xor s2 s3)) s2) (Bool.xor (Bool.xor a1 (Bool.xor a2 a3)) a2)
            (Bool.xor (Bool.xor b1 (Bool.xor b2 b3)) b2) (Bool.xor (Bool.xor c1 (Bool.xor c2 c3)) c2)
            (Bool.xor (Bool.xor d1 (Bool.xor d2 d3)) d2)
          = B5.mk (Bool.xor s1 s3) (Bool.xor a1 a3) (Bool.xor b1 b3) (Bool.xor c1 c3) (Bool.xor d1 d3)
        rw [bxor3 s1 s2 s3, bxor3 a1 a2 a3, bxor3 b1 b2 b3, bxor3 c1 c2 c3, bxor3 d1 d2 d3]

/-- the class of (−1) -/
def K1 : B5 := ⟨true, false, false, false, false⟩

theorem cqK1 : cq K1 = ratR.neg ratR.one := rfl

/-- **The translate by T0 is away from E[2] with class (K1 ⊕ γ₁, KT0 ⊕ γ₂).** -/
theorem cls_T0 (x2 y2 : Q) (o : OnE x2 y2) (nd : ND x2) (γ1 γ2 : B5) (hc : HC x2 γ1 γ2) :
    ND (TorTrans.xT ratR zeroQ nQ (negQ nQ) (invQ (sub ratR x2 zeroQ))) ∧
      HC (TorTrans.xT ratR zeroQ nQ (negQ nQ) (invQ (sub ratR x2 zeroQ))) (K1.xor γ1) (KT0.xor γ2) := by
  obtain ⟨T, eT⟩ := cls3 x2 y2 o γ1 γ2 hc nd.1 nd.2.1
  have hT : T ≠ zeroQ := T_ne _ _ T nd.2.2 eT
  obtain ⟨s, r, hs, _, ex, _⟩ := hc
  have h0 : sub ratR x2 zeroQ ≠ zeroQ := fun h => nd.1 ((sub0 x2).symm.trans h)
  have hv := mul_invQ _ h0
  have hv0 : invQ (sub ratR x2 zeroQ) ≠ zeroQ := Kernel3.ne_of_inv_r ratR Kernel2.two_one_ne _ _ hv
  have hx2 : sub ratR x2 zeroQ = ratR.mul (cq γ1) (ratR.mul s s) := (sub0 x2).trans ex
  have t0 : sub ratR zeroQ nQ = cq KT0 := tor_0n
  have tm : sub ratR zeroQ (negQ nQ) = cq KN := tor_0m
  have hA : TorTrans.A ratR zeroQ nQ (negQ nQ) = ratR.mul (cq KT0) (cq KN) := by
    unfold TorTrans.A; rw [t0, tm]
  have A := gen_x ratR zeroQ nQ (negQ nQ) x2 _ s (cq KT0) (cq KN) (cq γ1) hA hx2 hv
  have B := gen_xn ratR zeroQ nQ (negQ nQ) x2 _ s T (cq γ1) (cq (γ1.xor γ2)) (cq KT0) t0 hx2 eT hv
  have C := TorTrans.tor_d3 ratR zeroQ nQ (negQ nQ) x2 _ hv
  generalize invQ (sub ratR x2 zeroQ) = v at hv hv0 A B C ⊢
  generalize TorTrans.xT ratR zeroQ nQ (negQ nQ) v = X at A B C ⊢
  have A' := A.trans (prod3 KT0 KN γ1 _)
  rw [show KT0.xor KN = K1 from rfl] at A'
  have B' := B.trans (prod3 KT0 (γ1.xor γ2) γ1 _)
  rw [xor3] at B'
  have nx0 := ne_of_eqQ A' (mul_ne _ _ (cq_ne _)
    (mul_ne _ _ (mul_ne _ _ (mul_ne _ _ (cq_ne _) (cq_ne _)) (mul_ne _ _ hv0 hs))
      (mul_ne _ _ (mul_ne _ _ (cq_ne _) (cq_ne _)) (mul_ne _ _ hv0 hs))))
  have nxn := ne_of_eqQ B' (mul_ne _ _ (cq_ne _)
    (mul_ne _ _ (mul_ne _ _ (mul_ne _ _ (cq_ne _) (cq_ne _)) (mul_ne _ _ (mul_ne _ _ hT hs) hv0))
      (mul_ne _ _ (mul_ne _ _ (cq_ne _) (cq_ne _)) (mul_ne _ _ (mul_ne _ _ hT hs) hv0))))
  have k : sub ratR zeroQ (negQ nQ) ≠ zeroQ := fun h => cq_ne KN (tor_0m.symm.trans h)
  have nxm := ne_of_eqQ C (mul_ne _ _ (mul_ne _ _ (mul_ne _ _ k nd.2.1) h0) (mul_ne _ _ hv0 hv0))
  refine ⟨⟨ne_of_eqQ (sub0 X).symm nx0, nxn, nxm⟩, ?_⟩
  unfold HC HasCls
  refine ⟨_, _, ?_, ?_, (sub0 X).symm.trans A', B'⟩
  · exact mul_ne _ _ (mul_ne _ _ (cq_ne _) (cq_ne _)) (mul_ne _ _ hv0 hs)
  · exact mul_ne _ _ (mul_ne _ _ (cq_ne _) (cq_ne _)) (mul_ne _ _ (mul_ne _ _ hT hs) hv0)

end TorCls0

#print axioms TorCls0.gen_x
#print axioms TorCls0.gen_xn
#print axioms TorCls0.gen_xm
#print axioms TorCls0.sub0'
#print axioms TorCls0.sub_zero_neg
#print axioms TorCls0.sq_mul
#print axioms TorCls0.ne_of_eqQ
#print axioms TorCls0.prod2
#print axioms TorCls0.prod3
#print axioms TorCls0.bxor3
#print axioms TorCls0.xor3
#print axioms TorCls0.cqK1
#print axioms TorCls0.cls_T0
