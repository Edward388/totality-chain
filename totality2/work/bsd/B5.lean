/-
  bsd/B5.lean — T39 (goal G289e-6b): bit vectors over {−1, 2, 3, 73, 97} as a structure, with the class map, xor, and
  the cast to Q.
    B5, B5.cls, B5.xor, B5.and          (cls β = (−1)^s 2^a 3^b 73^c 97^d)
    cls_mul       cls β · cls γ = cls (β ⊕ γ) · (cls (β ∧ γ))²
    eq_of_cls     cls β · P² = cls γ · Q², P ≠ 0  ⇒  β = γ           (bsd/BitsEq)
    castQ_mul     castQ (a·b) = castQ a · castQ b
    cq β          castQ (cls β) ∈ Q, nonzero
  Lean 4 core plus bsd/BitsEq, bsd/QCls.
-/
import bsd.BitsEq
import bsd.QCls

namespace B5S
open LibRat LibInt QModel QCls

structure B5 where
  s : Bool
  a : Bool
  b : Bool
  c : Bool
  d : Bool

def B5.cls (β : B5) : Int := SqClass.cls β.s β.a β.b β.c β.d
def B5.xor (β γ : B5) : B5 := ⟨Bool.xor β.s γ.s, Bool.xor β.a γ.a, Bool.xor β.b γ.b, Bool.xor β.c γ.c, Bool.xor β.d γ.d⟩
def B5.and (β γ : B5) : B5 := ⟨β.s && γ.s, β.a && γ.a, β.b && γ.b, β.c && γ.c, β.d && γ.d⟩

theorem cls_mul (β γ : B5) : β.cls * γ.cls = (β.xor γ).cls * ((β.and γ).cls * (β.and γ).cls) :=
  SqClass.cls_mul _ _ _ _ _ _ _ _ _ _

theorem cls_ne (β : B5) : β.cls ≠ 0 := SqClass.cls_ne_zero _ _ _ _ _

theorem eq_of_cls (β γ : B5) (P Q : Int) (hP : P ≠ 0) (h : β.cls * (P * P) = γ.cls * (Q * Q)) : β = γ := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := BitsEq.bits_eq _ _ _ _ _ _ _ _ _ _ P Q hP h
  cases β; cases γ
  cases e1; cases e2; cases e3; cases e4; cases e5; rfl

theorem castQ_mul (a b : Int) : castQ (a * b) = ratR.mul (castQ a) (castQ b) :=
  ((normQ_eq_iff (a * b) (a * b) 1 (1 * 1) (Nat.succ_pos 0) (mul_pos' (Nat.succ_pos 0) (Nat.succ_pos 0))).2
    (by lib_int)).trans (rmul a b 1 1 (Nat.succ_pos 0) (Nat.succ_pos 0)).symm

def cq (β : B5) : Q := castQ β.cls

theorem cq_ne (β : B5) : cq β ≠ zeroQ := normQ_ne_zero (Nat.succ_pos 0) (cls_ne β)

/-- cq β · cq γ = cq (β ⊕ γ) · (cq (β ∧ γ))² -/
theorem cq_mul (β γ : B5) : ratR.mul (cq β) (cq γ) = ratR.mul (cq (β.xor γ)) (ratR.mul (cq (β.and γ)) (cq (β.and γ))) :=
  calc ratR.mul (cq β) (cq γ) = castQ (β.cls * γ.cls) := (castQ_mul β.cls γ.cls).symm
    _ = castQ ((β.xor γ).cls * ((β.and γ).cls * (β.and γ).cls)) := congrArg castQ (cls_mul β γ)
    _ = ratR.mul (cq (β.xor γ)) (castQ ((β.and γ).cls * (β.and γ).cls)) := castQ_mul _ _
    _ = _ := congrArg (ratR.mul (cq (β.xor γ))) (castQ_mul _ _)

end B5S

#print axioms B5S.cls_mul
#print axioms B5S.cls_ne
#print axioms B5S.eq_of_cls
#print axioms B5S.castQ_mul
#print axioms B5S.cq_ne
#print axioms B5S.cq_mul
