/-
  bsd/TorClsN0.lean — T39 (goal G289f-4f, first piece): translation by T0 = (0, 0) on E_n, n a rational parameter,
  classes over a certified prime list (bsd/TorCls0 fixes n = 42486).  For P = (x, y) away from E[2] with class (γ₁, γ₂)
  the translate P + T0 (abscissa TorTrans.xT with e₁ = 0, v = x⁻¹) is away from E[2] with class
  (δ₁(T0) ⊕ γ₁, δ₂(T0) ⊕ γ₂), where δ(T0) is the class of T0 in PtClsN.TorClsN.
    castQ_sq         castQ (c·m²) = castQ c · (castQ m)²
    prod3L           three classes times a square = one class times a square
    xor3B, xor3L     (a ⊕ (b ⊕ c)) ⊕ b = a ⊕ c
    cls_T0N          the statement above
  Lean 4 core plus bsd/PtClsN, bsd/TorCls0.
-/
import bsd.PtClsN
import bsd.TorCls0

namespace TorClsN0
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL QModelN TransStepL StepN PtClsN

theorem castQ_sq (c m : Int) : castQ (c * (m * m)) = ratR.mul (castQ c) (ratR.mul (castQ m) (castQ m)) :=
  (castQ_mul c (m * m)).trans (congrArg (ratR.mul (castQ c)) (castQ_mul m m))

theorem castQ_ne (m : Int) (hm : m ≠ 0) : castQ m ≠ zeroQ := normQ_ne_zero (Nat.succ_pos 0) hm

theorem prod3L (ps : List Nat) (k1 k2 k3 : Bool) (b1 b2 b3 : List Bool) (l1 : b1.length = ps.length)
    (l2 : b2.length = ps.length) (l3 : b3.length = ps.length) (w : Q) :
    ∃ W : Q, ratR.mul (ratR.mul (ratR.mul (cqL ps k1 b1) (cqL ps k2 b2)) (cqL ps k3 b3)) (ratR.mul w w)
      = ratR.mul (cqL ps (xor (xor k1 k2) k3) (xorL (xorL b1 b2) b3)) (ratR.mul W W) := by
  refine ⟨ratR.mul (ratR.mul (cqL ps (xor k1 k2 && k3) (andL (xorL b1 b2) b3)) (cqL ps (k1 && k2) (andL b1 b2))) w, ?_⟩
  calc ratR.mul (ratR.mul (ratR.mul (cqL ps k1 b1) (cqL ps k2 b2)) (cqL ps k3 b3)) (ratR.mul w w)
      = ratR.mul (ratR.mul (cqL ps (xor k1 k2) (xorL b1 b2)) (cqL ps k3 b3))
          (ratR.mul (ratR.mul (cqL ps (k1 && k2) (andL b1 b2)) (cqL ps (k1 && k2) (andL b1 b2))) (ratR.mul w w)) := by
        rw [cqL_mul ps k1 k2 b1 b2 l1 l2]; lib_ring
    _ = _ := by rw [cqL_mul ps (xor k1 k2) k3 (xorL b1 b2) b3 (xorL_lenL ps b1 b2 l1 l2) l3]; lib_ring

theorem xor3B : ∀ x y z : Bool, xor (xor x (xor y z)) y = xor x z
  | true, true, true => rfl
  | true, true, false => rfl
  | true, false, true => rfl
  | true, false, false => rfl
  | false, true, true => rfl
  | false, true, false => rfl
  | false, false, true => rfl
  | false, false, false => rfl

theorem xor3L : ∀ a b c : List Bool, a.length = b.length → b.length = c.length →
    xorL (xorL a (xorL b c)) b = xorL a c
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, h, _ => Nat.noConfusion h
  | _ :: _, _ :: _, [], _, h => Nat.noConfusion h
  | x :: a, y :: b, z :: c, h1, h2 => by
    show xor (xor x (xor y z)) y :: xorL (xorL a (xorL b c)) b = xor x z :: xorL a c
    rw [xor3B x y z, xor3L a b c (Nat.succ.inj h1) (Nat.succ.inj h2)]

theorem ne_of_eqQ {a b : Q} (h : a = b) (hb : b ≠ zeroQ) : a ≠ zeroQ := fun e => hb (h.symm.trans e)

/-- **The translate by T0 (general n).** -/
theorem cls_T0N (n : Q) (ps : List Nat) (hp : posL ps = true) (D : TorData n ps) (x2 y2 : Q) (o : OnEn n x2 y2)
    (nd : NDn n x2) (g1 g2 : CL) (w1 : WF ps g1) (w2 : WF ps g2) (hc : HCc n ps x2 g1 g2) :
    NDn n (TorTrans.xT ratR zeroQ n (negQ n) (invQ (sub ratR x2 zeroQ))) ∧
      HCc n ps (TorTrans.xT ratR zeroQ n (negQ n) (invQ (sub ratR x2 zeroQ)))
        (cxor ⟨xor D.k0m D.k0n, xorL D.b0m D.b0n⟩ g1) (cxor ⟨D.k0n, D.b0n⟩ g2) := by
  obtain ⟨T, eT⟩ := cls3n n x2 y2 ps o g1.s g2.s g1.b g2.b w1 w2 hc nd.1 nd.2.1
  have hT : T ≠ zeroQ := T_neQ _ _ T nd.2.2 eT
  obtain ⟨s, r, hs, _, ex, _⟩ := hc
  have h0 : sub ratR x2 zeroQ ≠ zeroQ := fun h => nd.1 ((TransStep.sub0 x2).symm.trans h)
  have hv := mul_invQ _ h0
  have hv0 : invQ (sub ratR x2 zeroQ) ≠ zeroQ := Kernel3.ne_of_inv_r ratR Kernel2.two_one_ne _ _ hv
  have hx2 : sub ratR x2 zeroQ = ratR.mul (cqL ps g1.s g1.b) (ratR.mul s s) := (TransStep.sub0 x2).trans ex
  have t0 : sub ratR zeroQ n = ratR.mul (cqL ps D.k0n D.b0n) (ratR.mul (castQ D.m0n) (castQ D.m0n)) :=
    D.e0n.trans (castQ_sq _ _)
  have tm : sub ratR zeroQ (negQ n) = ratR.mul (cqL ps D.k0m D.b0m) (ratR.mul (castQ D.m0m) (castQ D.m0m)) :=
    D.e0m.trans (castQ_sq _ _)
  have M0 := castQ_ne _ D.h0n
  have M1 := castQ_ne _ D.h0m
  have c0ne : sub ratR zeroQ n ≠ zeroQ := ne_of_eqQ t0 (TransStep.mul_ne _ _ (cqL_ne ps hp _ _) (TransStep.mul_ne _ _ M0 M0))
  have cmne : sub ratR zeroQ (negQ n) ≠ zeroQ :=
    ne_of_eqQ tm (TransStep.mul_ne _ _ (cqL_ne ps hp _ _) (TransStep.mul_ne _ _ M1 M1))
  have hA : TorTrans.A ratR zeroQ n (negQ n) = ratR.mul (sub ratR zeroQ n) (sub ratR zeroQ (negQ n)) := rfl
  have A := TorCls0.gen_x ratR zeroQ n (negQ n) x2 _ s (sub ratR zeroQ n) (sub ratR zeroQ (negQ n))
    (cqL ps g1.s g1.b) hA hx2 hv
  have B := TorCls0.gen_xn ratR zeroQ n (negQ n) x2 _ s T (cqL ps g1.s g1.b) (cqL ps (xor g1.s g2.s) (xorL g1.b g2.b))
    (sub ratR zeroQ n) rfl hx2 eT hv
  have C := TorTrans.tor_d3 ratR zeroQ n (negQ n) x2 _ hv
  generalize invQ (sub ratR x2 zeroQ) = v at hv hv0 A B C ⊢
  generalize TorTrans.xT ratR zeroQ n (negQ n) v = X at A B C ⊢
  have nx0 : sub ratR X zeroQ ≠ zeroQ := ne_of_eqQ A (TransStep.mul_ne _ _
    (TransStep.mul_ne _ _ (TransStep.mul_ne _ _ c0ne cmne) (cqL_ne ps hp _ _))
    (TransStep.mul_ne _ _ (TransStep.mul_ne _ _ hv0 hs) (TransStep.mul_ne _ _ hv0 hs)))
  have nxn : sub ratR X n ≠ zeroQ := ne_of_eqQ B (TransStep.mul_ne _ _
    (TransStep.mul_ne _ _ (TransStep.mul_ne _ _ c0ne (cqL_ne ps hp _ _)) (cqL_ne ps hp _ _))
    (TransStep.mul_ne _ _ (TransStep.mul_ne _ _ (TransStep.mul_ne _ _ hT hs) hv0)
      (TransStep.mul_ne _ _ (TransStep.mul_ne _ _ hT hs) hv0)))
  have nxm : sub ratR X (negQ n) ≠ zeroQ := ne_of_eqQ C (TransStep.mul_ne _ _
    (TransStep.mul_ne _ _ (TransStep.mul_ne _ _ cmne nd.2.1) h0) (TransStep.mul_ne _ _ hv0 hv0))
  -- X − 0 as a class times a square
  rw [tm, t0] at A
  rw [t0] at B
  have A1 : sub ratR X zeroQ = ratR.mul (ratR.mul (ratR.mul (cqL ps D.k0m D.b0m) (cqL ps D.k0n D.b0n))
      (cqL ps g1.s g1.b)) (ratR.mul (ratR.mul (ratR.mul (castQ D.m0n) (castQ D.m0m)) (ratR.mul v s))
        (ratR.mul (ratR.mul (castQ D.m0n) (castQ D.m0m)) (ratR.mul v s))) := by
    rw [A]; lib_ring
  have B1 : sub ratR X n = ratR.mul (ratR.mul (ratR.mul (cqL ps D.k0n D.b0n) (cqL ps (xor g1.s g2.s) (xorL g1.b g2.b)))
      (cqL ps g1.s g1.b)) (ratR.mul (ratR.mul (castQ D.m0n) (ratR.mul (ratR.mul T s) v))
        (ratR.mul (castQ D.m0n) (ratR.mul (ratR.mul T s) v))) := by
    rw [B]; lib_ring
  obtain ⟨WA, eA⟩ := prod3L ps D.k0m D.k0n g1.s D.b0m D.b0n g1.b D.l0m D.l0n w1 (ratR.mul (ratR.mul (castQ D.m0n) (castQ D.m0m)) (ratR.mul v s))
  obtain ⟨WB, eB⟩ := prod3L ps D.k0n (xor g1.s g2.s) g1.s D.b0n (xorL g1.b g2.b) g1.b D.l0n (xorL_lenL ps g1.b g2.b w1 w2) w1
    (ratR.mul (castQ D.m0n) (ratR.mul (ratR.mul T s) v))
  have A2 := A1.trans eA
  have B2 := B1.trans eB
  rw [xor3B, xor3L _ _ _ (D.l0n.trans (Eq.symm w1)) (Eq.trans w1 (Eq.symm w2))] at B2
  have A3 : sub ratR X zeroQ = ratR.mul (cqL ps (xor (xor D.k0m D.k0n) g1.s) (xorL (xorL D.b0m D.b0n) g1.b))
      (ratR.mul WA WA) := A2
  refine ⟨⟨fun h => nx0 ((TransStep.sub0 X).trans h), nxn, nxm⟩, ?_⟩
  exact ⟨WA, WB, T_neQ _ _ WA nx0 A3, T_neQ _ _ WB nxn B2, (TransStep.sub0 X).symm.trans A3, B2⟩

end TorClsN0

#print axioms TorClsN0.castQ_sq
#print axioms TorClsN0.castQ_ne
#print axioms TorClsN0.prod3L
#print axioms TorClsN0.xor3B
#print axioms TorClsN0.xor3L
#print axioms TorClsN0.ne_of_eqQ
#print axioms TorClsN0.cls_T0N
