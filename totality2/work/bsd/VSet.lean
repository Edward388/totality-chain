/-
  bsd/VSet.lean — T39 (goal G289e-6f): the subgroup V of descent classes of E_42486 spanned by G1, G2, G3 (Rank3Cert12)
  and E[2], in bits (sign, 2, 3, 73, 97 of x; the same of x − n).  The first five bits are pivots:
      β ∈ V  ⇔  β₂ = L(β₁),   L(s, a, b, c, d) = (s, s ⊕ b, s ⊕ a ⊕ b, s ⊕ b ⊕ d, s ⊕ c ⊕ d)
  (computed by tools/g289e6_cosets.py; the generators' classes are checked here by rfl).
    inV          the Boolean test
    inV_gen      the classes of G1 (2, 3), G2 (3, 438), G3 (−219, −1), T0 (−1, −42486), T1 (42486, 2) are in V
    inV_xor      β, γ ∈ V ⇒ β ⊕ γ ∈ V; and inV (β ⊕ γ) = inV β for γ ∈ V (all 1024 β, rfl)
  Lean 4 core.
-/

namespace VSet

def beqB (x y : Bool) : Bool := (x && y) || (!x && !y)

def inV (s1 a1 b1 c1 d1 s2 a2 b2 c2 d2 : Bool) : Bool :=
  beqB s2 s1 && beqB a2 (xor s1 b1) && beqB b2 (xor s1 (xor a1 b1)) && beqB c2 (xor s1 (xor b1 d1))
    && beqB d2 (xor s1 (xor c1 d1))

theorem inV_G1 : inV false true false false false false false true false false = true := rfl
theorem inV_G2 : inV false false true false false false true true true false = true := rfl
theorem inV_G3 : inV true false true true false true false false false false = true := rfl
theorem inV_T0 : inV true false false false false true true true true true = true := rfl
theorem inV_T1 : inV false true true true true false true false false false = true := rfl

def all2 (f : Bool → Bool) : Bool := f true && f false

/-- translating by a class γ ∈ V does not change membership (checked for all 2¹⁰ classes β) -/
def xorInv (g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 : Bool) : Bool :=
  all2 fun s1 => all2 fun a1 => all2 fun b1 => all2 fun c1 => all2 fun d1 =>
  all2 fun s2 => all2 fun a2 => all2 fun b2 => all2 fun c2 => all2 fun d2 =>
    beqB (inV (xor s1 g1) (xor a1 g2) (xor b1 g3) (xor c1 g4) (xor d1 g5)
              (xor s2 g6) (xor a2 g7) (xor b2 g8) (xor c2 g9) (xor d2 g10))
         (inV s1 a1 b1 c1 d1 s2 a2 b2 c2 d2)

theorem xorInv_G1 : xorInv false true false false false false false true false false = true := rfl
theorem xorInv_G2 : xorInv false false true false false false true true true false = true := rfl
theorem xorInv_G3 : xorInv true false true true false true false false false false = true := rfl
theorem xorInv_T0 : xorInv true false false false false true true true true true = true := rfl
theorem xorInv_T1 : xorInv false true true true true false true false false false = true := rfl

end VSet

#print axioms VSet.inV_G1
#print axioms VSet.inV_G2
#print axioms VSet.inV_G3
#print axioms VSet.inV_T0
#print axioms VSet.inV_T1
#print axioms VSet.xorInv_G1
#print axioms VSet.xorInv_G2
#print axioms VSet.xorInv_G3
#print axioms VSet.xorInv_T0
#print axioms VSet.xorInv_T1
