/-
  lang/H2Pair — T51 / G4 (b1) at all n, (sw3/sw4) tool for the class (2, θ, 2): **(α, β) ↦ (P, β) with P = 2α + θβ is
  injective, its image is {(P, β) : P ≡ θβ (mod 2)}, and 2 H(α, β) = N P + N β** (from lang/HermMin.aH), so
  r_(2,θ,2)(n) = #{(P, β) : N P + N β = 2n, P ≡ θβ (mod 2)}.
    pr, val, half_eq, inj, surj
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import lang.HermMin
import lang.HermTwoB
import lib.IntRing

namespace H2Pair

open Euc11 (en)
open HermRed (H ml)
open HermMin (add sc)

def pr (α β : Int × Int) : Int × Int := add (sc ((2 : Nat) : Int) α) (ml (0, 1) β)

theorem val (α β : Int × Int) : ((2 : Nat) : Int) * H 2 (0, 1) 2 α β = en (pr α β) + en β := by
  have a := HermMin.aH 2 2 (0, 1) α β
  have e : (((2 : Nat) : Int) * ((2 : Nat) : Int) - en (0, 1)) = 1 := rfl
  rw [e] at a
  rw [a]
  show en (pr α β) + 1 * en β = en (pr α β) + en β
  generalize en (pr α β) = X
  generalize en β = Y
  lib_int

theorem half_eq (x y K : Int) (h : 2 * x + K = 2 * y + K) : x = y := by
  have d : 2 * (x - y) = 0 :=
    calc 2 * (x - y) = (2 * x + K) - (2 * y + K) := by lib_int
      _ = (2 * y + K) - (2 * y + K) := by rw [h]
      _ = 0 := by lib_int
  have z := HermTwoB.two_mul_zero (x - y) d
  calc x = (x - y) + y := by lib_int
    _ = 0 + y := by rw [z]
    _ = y := by lib_int

theorem inj (α α' β : Int × Int) (h : pr α β = pr α' β) : α = α' := by
  have h1 : 2 * α.1 + ((0 : Int) * β.1 - 3 * (1 * β.2)) = 2 * α'.1 + ((0 : Int) * β.1 - 3 * (1 * β.2)) :=
    congrArg Prod.fst h
  have h2 : 2 * α.2 + ((0 : Int) * β.2 + 1 * β.1 + 1 * β.2) = 2 * α'.2 + ((0 : Int) * β.2 + 1 * β.1 + 1 * β.2) :=
    congrArg Prod.snd h
  exact Prod.ext (half_eq _ _ _ h1) (half_eq _ _ _ h2)

theorem surj (P β γ : Int × Int) (h1 : P.1 - ((0 : Int) * β.1 - 3 * (1 * β.2)) = 2 * γ.1)
    (h2 : P.2 - ((0 : Int) * β.2 + 1 * β.1 + 1 * β.2) = 2 * γ.2) : pr γ β = P := by
  refine Prod.ext ?_ ?_
  · show 2 * γ.1 + ((0 : Int) * β.1 - 3 * (1 * β.2)) = P.1
    rw [← h1]
    lib_int
  · show 2 * γ.2 + ((0 : Int) * β.2 + 1 * β.1 + 1 * β.2) = P.2
    rw [← h2]
    lib_int

end H2Pair

#print axioms H2Pair.val
#print axioms H2Pair.half_eq
#print axioms H2Pair.inj
#print axioms H2Pair.surj
