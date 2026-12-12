/-
  bsd/TorClsN12.lean — T39 (goal G289f-4f): translation by T1 = (n, 0) and T2 = (−n, 0) on E_n, n a rational
  parameter, classes over a certified prime list (bsd/TorCls12 fixes n = 42486).  For P = (x, y) away from E[2] with
  class (γ₁, γ₂) the translates are away from E[2] with classes δ(T1) ⊕ γ and δ(T2) ⊕ γ (PtClsN.TorClsN).
      P + T1:  x' − n = (n − 0)(n + n)(x − n)v²,  x' − 0 = (n − 0)(x + n)(x − n)v²     (v = (x − n)⁻¹)
      P + T2:  x' − 0 = (−n − 0)(x − n)(x + n)v²,  x' − n = (−n − n)·x(x + n)v²        (v = (x + n)⁻¹)
    xor3bB, xor3cB, xor3dB and list forms     bit identities
    cls_T1N, cls_T2N                          the statements above
  Lean 4 core plus bsd/TorClsN0.
-/
import bsd.TorClsN0

namespace TorClsN12
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL QModelN TransStepL StepN PtClsN TorClsN0

theorem xor3bB : ∀ x y z : Bool, xor (xor x (xor y z)) z = xor x y
  | true, true, true => rfl
  | true, true, false => rfl
  | true, false, true => rfl
  | true, false, false => rfl
  | false, true, true => rfl
  | false, true, false => rfl
  | false, false, true => rfl
  | false, false, false => rfl

theorem xor3cB : ∀ x y z : Bool, xor (xor x y) (xor z y) = xor x z
  | true, true, true => rfl
  | true, true, false => rfl
  | true, false, true => rfl
  | true, false, false => rfl
  | false, true, true => rfl
  | false, true, false => rfl
  | false, false, true => rfl
  | false, false, false => rfl

theorem xor3dB : ∀ x y z : Bool, xor (xor x y) (xor y z) = xor x z
  | true, true, true => rfl
  | true, true, false => rfl
  | true, false, true => rfl
  | true, false, false => rfl
  | false, true, true => rfl
  | false, true, false => rfl
  | false, false, true => rfl
  | false, false, false => rfl

theorem xor3bL : ∀ a b c : List Bool, a.length = b.length → b.length = c.length →
    xorL (xorL a (xorL b c)) c = xorL a b
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, h, _ => Nat.noConfusion h
  | _ :: _, _ :: _, [], _, h => Nat.noConfusion h
  | x :: a, y :: b, z :: c, h1, h2 => by
    show xor (xor x (xor y z)) z :: xorL (xorL a (xorL b c)) c = xor x y :: xorL a b
    rw [xor3bB x y z, xor3bL a b c (Nat.succ.inj h1) (Nat.succ.inj h2)]

theorem xor3cL : ∀ a b c : List Bool, a.length = b.length → b.length = c.length →
    xorL (xorL a b) (xorL c b) = xorL a c
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, h, _ => Nat.noConfusion h
  | _ :: _, _ :: _, [], _, h => Nat.noConfusion h
  | x :: a, y :: b, z :: c, h1, h2 => by
    show xor (xor x y) (xor z y) :: xorL (xorL a b) (xorL c b) = xor x z :: xorL a c
    rw [xor3cB x y z, xor3cL a b c (Nat.succ.inj h1) (Nat.succ.inj h2)]

theorem xor3dL : ∀ a b c : List Bool, a.length = b.length → b.length = c.length →
    xorL (xorL a b) (xorL b c) = xorL a c
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, h, _ => Nat.noConfusion h
  | _ :: _, _ :: _, [], _, h => Nat.noConfusion h
  | x :: a, y :: b, z :: c, h1, h2 => by
    show xor (xor x y) (xor y z) :: xorL (xorL a b) (xorL b c) = xor x z :: xorL a c
    rw [xor3dB x y z, xor3dL a b c (Nat.succ.inj h1) (Nat.succ.inj h2)]

/-- **The translate by T1 (general n).** -/
theorem cls_T1N (n : Q) (ps : List Nat) (hp : posL ps = true) (D : TorData n ps) (x2 y2 : Q) (o : OnEn n x2 y2)
    (nd : NDn n x2) (g1 g2 : CL) (w1 : WF ps g1) (w2 : WF ps g2) (hc : HCc n ps x2 g1 g2) :
    NDn n (TorTrans.xT ratR n zeroQ (negQ n) (invQ (sub ratR x2 n))) ∧
      HCc n ps (TorTrans.xT ratR n zeroQ (negQ n) (invQ (sub ratR x2 n)))
        (cxor ⟨D.kn0, D.bn0⟩ g1) (cxor ⟨xor D.knm D.kn0, xorL D.bnm D.bn0⟩ g2) := by
  obtain ⟨T, eT⟩ := cls3n n x2 y2 ps o g1.s g2.s g1.b g2.b w1 w2 hc nd.1 nd.2.1
  obtain ⟨_, r, _, _, _, exn⟩ := hc
  have h0x : sub ratR x2 zeroQ ≠ zeroQ := fun h => nd.1 ((TransStep.sub0 x2).symm.trans h)
  have hv := mul_invQ _ nd.2.1
  have hv0 : invQ (sub ratR x2 n) ≠ zeroQ := Kernel3.ne_of_inv_r ratR Kernel2.two_one_ne _ _ hv
  have t1 : sub ratR n zeroQ = ratR.mul (cqL ps D.kn0 D.bn0) (ratR.mul (castQ D.mn0) (castQ D.mn0)) :=
    D.en0.trans (castQ_sq _ _)
  have t2 : sub ratR n (negQ n) = ratR.mul (cqL ps D.knm D.bnm) (ratR.mul (castQ D.mnm) (castQ D.mnm)) :=
    D.enm.trans (castQ_sq _ _)
  have M1 := castQ_ne _ D.hn0
  have M2 := castQ_ne _ D.hnm
  have c1ne : sub ratR n zeroQ ≠ zeroQ :=
    ne_of_eqQ t1 (TransStep.mul_ne _ _ (cqL_ne ps hp _ _) (TransStep.mul_ne _ _ M1 M1))
  have c2ne : sub ratR n (negQ n) ≠ zeroQ :=
    ne_of_eqQ t2 (TransStep.mul_ne _ _ (cqL_ne ps hp _ _) (TransStep.mul_ne _ _ M2 M2))
  have A := TorTrans.tor_d1 ratR n zeroQ (negQ n) x2 _ hv
  have B := TorTrans.tor_d2 ratR n zeroQ (negQ n) x2 _ hv
  have C := TorTrans.tor_d3 ratR n zeroQ (negQ n) x2 _ hv
  generalize invQ (sub ratR x2 n) = v at hv hv0 A B C ⊢
  generalize TorTrans.xT ratR n zeroQ (negQ n) v = X at A B C ⊢
  have hA : TorTrans.A ratR n zeroQ (negQ n) = ratR.mul (sub ratR n zeroQ) (sub ratR n (negQ n)) := rfl
  rw [hA] at A
  have nxn : sub ratR X n ≠ zeroQ := ne_of_eqQ A (TransStep.mul_ne _ _
    (TransStep.mul_ne _ _ (TransStep.mul_ne _ _ c1ne c2ne) nd.2.1) (TransStep.mul_ne _ _ hv0 hv0))
  have nx0 : sub ratR X zeroQ ≠ zeroQ := ne_of_eqQ B (TransStep.mul_ne _ _
    (TransStep.mul_ne _ _ (TransStep.mul_ne _ _ c1ne nd.2.2) nd.2.1) (TransStep.mul_ne _ _ hv0 hv0))
  have nxm : sub ratR X (negQ n) ≠ zeroQ := ne_of_eqQ C (TransStep.mul_ne _ _
    (TransStep.mul_ne _ _ (TransStep.mul_ne _ _ c2ne h0x) nd.2.1) (TransStep.mul_ne _ _ hv0 hv0))
  rw [t1, t2, exn] at A
  rw [t1, eT, exn] at B
  have A1 : sub ratR X n = ratR.mul (ratR.mul (ratR.mul (cqL ps D.knm D.bnm) (cqL ps D.kn0 D.bn0))
      (cqL ps g2.s g2.b)) (ratR.mul (ratR.mul (ratR.mul (castQ D.mn0) (castQ D.mnm)) (ratR.mul r v))
        (ratR.mul (ratR.mul (castQ D.mn0) (castQ D.mnm)) (ratR.mul r v))) := by
    rw [A]; lib_ring
  have B1 : sub ratR X zeroQ = ratR.mul (ratR.mul (ratR.mul (cqL ps D.kn0 D.bn0)
      (cqL ps (xor g1.s g2.s) (xorL g1.b g2.b))) (cqL ps g2.s g2.b))
        (ratR.mul (ratR.mul (castQ D.mn0) (ratR.mul (ratR.mul T r) v))
          (ratR.mul (castQ D.mn0) (ratR.mul (ratR.mul T r) v))) := by
    rw [B]; lib_ring
  obtain ⟨WA, eA⟩ := prod3L ps D.knm D.kn0 g2.s D.bnm D.bn0 g2.b D.lnm D.ln0 w2
    (ratR.mul (ratR.mul (castQ D.mn0) (castQ D.mnm)) (ratR.mul r v))
  obtain ⟨WB, eB⟩ := prod3L ps D.kn0 (xor g1.s g2.s) g2.s D.bn0 (xorL g1.b g2.b) g2.b D.ln0
    (xorL_lenL ps g1.b g2.b w1 w2) w2 (ratR.mul (castQ D.mn0) (ratR.mul (ratR.mul T r) v))
  have A2 := A1.trans eA
  have B2 := B1.trans eB
  rw [xor3bB, xor3bL _ _ _ (D.ln0.trans (Eq.symm w1)) (Eq.trans w1 (Eq.symm w2))] at B2
  have h0' : sub ratR X zeroQ = ratR.mul (cqL ps (xor D.kn0 g1.s) (xorL D.bn0 g1.b)) (ratR.mul WB WB) := B2
  refine ⟨⟨fun h => nx0 ((TransStep.sub0 X).trans h), nxn, nxm⟩, ?_⟩
  exact ⟨WB, WA, T_neQ _ _ WB nx0 h0', T_neQ _ _ WA nxn A2, (TransStep.sub0 X).symm.trans h0', A2⟩

/-- **The translate by T2 (general n).** -/
theorem cls_T2N (n : Q) (ps : List Nat) (hp : posL ps = true) (D : TorData n ps) (x2 y2 : Q) (o : OnEn n x2 y2)
    (nd : NDn n x2) (g1 g2 : CL) (w1 : WF ps g1) (w2 : WF ps g2) (hc : HCc n ps x2 g1 g2) :
    NDn n (TorTrans.xT ratR (negQ n) zeroQ n (invQ (sub ratR x2 (negQ n)))) ∧
      HCc n ps (TorTrans.xT ratR (negQ n) zeroQ n (invQ (sub ratR x2 (negQ n))))
        (cxor ⟨D.km0, D.bm0⟩ g1) (cxor ⟨D.kmn, D.bmn⟩ g2) := by
  obtain ⟨T, eT⟩ := cls3n n x2 y2 ps o g1.s g2.s g1.b g2.b w1 w2 hc nd.1 nd.2.1
  obtain ⟨s, r, _, _, ex, exn⟩ := hc
  have h0x : sub ratR x2 zeroQ ≠ zeroQ := fun h => nd.1 ((TransStep.sub0 x2).symm.trans h)
  have ex' : sub ratR x2 zeroQ = ratR.mul (cqL ps g1.s g1.b) (ratR.mul s s) := (TransStep.sub0 x2).trans ex
  have hv := mul_invQ _ nd.2.2
  have hv0 : invQ (sub ratR x2 (negQ n)) ≠ zeroQ := Kernel3.ne_of_inv_r ratR Kernel2.two_one_ne _ _ hv
  have t1 : sub ratR (negQ n) zeroQ = ratR.mul (cqL ps D.km0 D.bm0) (ratR.mul (castQ D.mm0) (castQ D.mm0)) :=
    D.em0.trans (castQ_sq _ _)
  have t2 : sub ratR (negQ n) n = ratR.mul (cqL ps D.kmn D.bmn) (ratR.mul (castQ D.mmn) (castQ D.mmn)) :=
    D.emn.trans (castQ_sq _ _)
  have M1 := castQ_ne _ D.hm0
  have M2 := castQ_ne _ D.hmn
  have c1ne : sub ratR (negQ n) zeroQ ≠ zeroQ :=
    ne_of_eqQ t1 (TransStep.mul_ne _ _ (cqL_ne ps hp _ _) (TransStep.mul_ne _ _ M1 M1))
  have c2ne : sub ratR (negQ n) n ≠ zeroQ :=
    ne_of_eqQ t2 (TransStep.mul_ne _ _ (cqL_ne ps hp _ _) (TransStep.mul_ne _ _ M2 M2))
  have A := TorTrans.tor_d1 ratR (negQ n) zeroQ n x2 _ hv
  have B := TorTrans.tor_d2 ratR (negQ n) zeroQ n x2 _ hv
  have C := TorTrans.tor_d3 ratR (negQ n) zeroQ n x2 _ hv
  generalize invQ (sub ratR x2 (negQ n)) = v at hv hv0 A B C ⊢
  generalize TorTrans.xT ratR (negQ n) zeroQ n v = X at A B C ⊢
  have hA : TorTrans.A ratR (negQ n) zeroQ n = ratR.mul (sub ratR (negQ n) zeroQ) (sub ratR (negQ n) n) := rfl
  rw [hA] at A
  have nxm : sub ratR X (negQ n) ≠ zeroQ := ne_of_eqQ A (TransStep.mul_ne _ _
    (TransStep.mul_ne _ _ (TransStep.mul_ne _ _ c1ne c2ne) nd.2.2) (TransStep.mul_ne _ _ hv0 hv0))
  have nx0 : sub ratR X zeroQ ≠ zeroQ := ne_of_eqQ B (TransStep.mul_ne _ _
    (TransStep.mul_ne _ _ (TransStep.mul_ne _ _ c1ne nd.2.1) nd.2.2) (TransStep.mul_ne _ _ hv0 hv0))
  have nxn : sub ratR X n ≠ zeroQ := ne_of_eqQ C (TransStep.mul_ne _ _
    (TransStep.mul_ne _ _ (TransStep.mul_ne _ _ c2ne h0x) nd.2.2) (TransStep.mul_ne _ _ hv0 hv0))
  rw [t1, exn, eT] at B
  rw [t2, ex', eT] at C
  have B1 : sub ratR X zeroQ = ratR.mul (ratR.mul (ratR.mul (cqL ps D.km0 D.bm0) (cqL ps g2.s g2.b))
      (cqL ps (xor g1.s g2.s) (xorL g1.b g2.b)))
        (ratR.mul (ratR.mul (castQ D.mm0) (ratR.mul (ratR.mul r T) v))
          (ratR.mul (castQ D.mm0) (ratR.mul (ratR.mul r T) v))) := by
    rw [B]; lib_ring
  have C1 : sub ratR X n = ratR.mul (ratR.mul (ratR.mul (cqL ps D.kmn D.bmn) (cqL ps g1.s g1.b))
      (cqL ps (xor g1.s g2.s) (xorL g1.b g2.b)))
        (ratR.mul (ratR.mul (castQ D.mmn) (ratR.mul (ratR.mul s T) v))
          (ratR.mul (castQ D.mmn) (ratR.mul (ratR.mul s T) v))) := by
    rw [C]; lib_ring
  obtain ⟨WB, eB⟩ := prod3L ps D.km0 g2.s (xor g1.s g2.s) D.bm0 g2.b (xorL g1.b g2.b) D.lm0 w2
    (xorL_lenL ps g1.b g2.b w1 w2) (ratR.mul (castQ D.mm0) (ratR.mul (ratR.mul r T) v))
  obtain ⟨WC, eC⟩ := prod3L ps D.kmn g1.s (xor g1.s g2.s) D.bmn g1.b (xorL g1.b g2.b) D.lmn w1
    (xorL_lenL ps g1.b g2.b w1 w2) (ratR.mul (castQ D.mmn) (ratR.mul (ratR.mul s T) v))
  have B2 := B1.trans eB
  have C2 := C1.trans eC
  rw [xor3cB, xor3cL _ _ _ (D.lm0.trans (Eq.symm w2)) (Eq.trans w2 (Eq.symm w1))] at B2
  rw [xor3dB, xor3dL _ _ _ (D.lmn.trans (Eq.symm w1)) (Eq.trans w1 (Eq.symm w2))] at C2
  have h0' : sub ratR X zeroQ = ratR.mul (cqL ps (xor D.km0 g1.s) (xorL D.bm0 g1.b)) (ratR.mul WB WB) := B2
  refine ⟨⟨fun h => nx0 ((TransStep.sub0 X).trans h), nxn, nxm⟩, ?_⟩
  exact ⟨WB, WC, T_neQ _ _ WB nx0 h0', T_neQ _ _ WC nxn C2, (TransStep.sub0 X).symm.trans h0', C2⟩

end TorClsN12

#print axioms TorClsN12.xor3bB
#print axioms TorClsN12.xor3cB
#print axioms TorClsN12.xor3dB
#print axioms TorClsN12.xor3bL
#print axioms TorClsN12.xor3cL
#print axioms TorClsN12.xor3dL
#print axioms TorClsN12.cls_T1N
#print axioms TorClsN12.cls_T2N
