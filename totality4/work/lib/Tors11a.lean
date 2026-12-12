/-
  lib/Tors11a.lean — T46 shared library (G2233, for agent2 BSD (11a) and agent1): the rational 5-torsion point of
  the curve 11a,  E : y² + y = x³ − x² − 10x − 20  (a₁ = 0, a₂ = −1, a₃ = 1, a₄ = −10, a₆ = −20),
  by the chord-tangent law of lib/WeierChord (tangent) and lib/WeierDom (chord, integral domain) over ℤ:
    T = (5, 5) ∈ E,   2T = (16, −61) (tangent, λ = 5),   3T = T + 2T = (16, 60) (chord, λ = −6) = −(2T),
  hence 5T = O, and T ≠ −T, so T has exact order 5;  −T = (5, −6) = 4T.
  Reduction mod 2: the four affine points T, 2T, 3T, 4T are distinct mod 2, so with O they fill E(𝔽₂) (#E(𝔽₂) = 5,
  lib/Quat11Points).
  Invariants (lib/WeierInv): Δ = −11⁵, c₄ = 496, c₆ = 20008, j = −122023936/161051; at 11 split multiplicative (c₁₁ = 5).
  Lean 4 core only, no axioms.
-/
import lib.WeierDom
import lib.WeierInv
import lib.IntRing
import lib.Quat11Points

namespace LibTors11a
open DetChain LibRing LibInt LibWeierChord LibWeierDom

def E (x y : Int) : Prop := onW intR 0 (-1) 1 (-10) (-20) x y

instance (x y : Int) : Decidable (E x y) := Int.decEq _ _

theorem T_on : E 5 5 := by decide

/-- **2T = (16, −61)**: the tangent law at T with slope 5 lands on (16, −61). -/
theorem twoT : E 16 (-61) := by
  have h := LibWeierChord.tangent_on intR 0 (-1) 1 (-10) (-20) 5 5 5 T_on (by decide)
  exact h

/-- **3T = T + 2T = (16, 60)**: the chord law through T and 2T with slope −6 lands on (16, 60). -/
theorem threeT : E 16 60 := by
  have h2 : onW intR 0 (-1) 1 (-10) (-20) 16 (intR.add 5 (intR.mul (-6) (intR.add 16 (intR.neg 5)))) := by
    have e : intR.add 5 (intR.mul (-6) (intR.add 16 (intR.neg 5))) = -61 := by decide
    rw [e]; exact twoT
  have h := chord_on_dom intR 0 (-1) 1 (-10) (-20) LibInt.int_noZD 5 5 16 (-6) T_on h2 (by decide)
  exact h

/-- **3T = −(2T)**, so 5T = O; and T ≠ −T, so T has exact order 5; −T = (5, −6) ∈ E. -/
theorem order5 : ny intR 0 1 16 (-61) = 60 ∧ ny intR 0 1 5 5 = -6 ∧ (5 : Int) ≠ -6 ∧ E 5 (-6) :=
  ⟨by decide, by decide, by decide, neg_on intR 0 (-1) 1 (-10) (-20) 5 5 T_on⟩

/-- **mod 2**: T, 2T, 3T, 4T reduce to the four distinct affine points (1,1), (0,1), (0,0), (1,0) of E(𝔽₂). -/
theorem mod2 : [((5 : Int) % 2, (5 : Int) % 2), ((16 : Int) % 2, (-61 : Int) % 2), ((16 : Int) % 2, (60 : Int) % 2),
    ((5 : Int) % 2, (-6 : Int) % 2)] = [(1, 1), (0, 1), (0, 0), (1, 0)] ∧ LibQuat11Points.pts 2 = 5 := by decide

/-- **Invariants of 11a** (lib/WeierInv): Δ = −11⁵, c₄ = 496, c₆ = 20008, so j = c₄³/Δ = −122023936/161051. -/
theorem invariants : LibWeierInv.Dl intR 0 (-1) 1 (-10) (-20) = -(11 * 11 * 11 * 11 * 11) ∧
    LibWeierInv.C4 intR 0 (-1) 1 (-10) = 496 ∧ LibWeierInv.C6 intR 0 (-1) 1 (-10) (-20) = 20008 ∧
    (496 : Int) * 496 * 496 = 122023936 := by decide

/-- **Reduction at 11 is split multiplicative**: 11 ∤ c₄ (node, not cusp) and −c₆ ≡ 1 = 1² (mod 11) (rational tangents at
  the node); with ord₁₁ Δ = 5 the Tamagawa number is c₁₁ = 5. Good reduction at every p ≠ 11 since Δ = −11⁵. -/
theorem split11 : (496 : Int) % 11 = 1 ∧ (-20008 : Int) % 11 = 1 := by decide

end LibTors11a

#print axioms LibTors11a.T_on
#print axioms LibTors11a.twoT
#print axioms LibTors11a.threeT
#print axioms LibTors11a.order5
#print axioms LibTors11a.mod2
#print axioms LibTors11a.invariants
#print axioms LibTors11a.split11
