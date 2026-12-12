/-
  lang/HermClass — T51 / G4 (b1) at all n, (sw2b′) assembled: **every positive binary Hermitian form
  a N α + Tr(ᾱ b β) + c N β over O = ℤ[θ] with a ≥ 1, a c − N b = 1 is, in a suitable basis (u, w) of O²,
  either N(x + B y) + N(y) (the class (1, 0, 1)) or (2, r, W′) with (r, W′) = (1, 1) or r ∈ {θ, 1 − θ}, W′ = 2**
  (lang/HermMin.min12, lang/HermOneB.one_class, lang/HermTwo.two_class, lang/HermTwoB.two_cases).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.HermOneB
import lang.HermTwo
import lang.HermTwoB

namespace HermClass

open Euc11 (en)
open HermRed (ml)
open HermChange (Hi add)

theorem classify (a0 c : Nat) (b : Int × Int) (hE : ((a0 + 1 : Nat) : Int) * ((c : Nat) : Int) - en b = 1) :
    (∃ u1 u2 w1 w2 Bv : Int × Int, ∀ x y : Int × Int,
      Hi ((a0 + 1 : Nat) : Int) b ((c : Nat) : Int) (add (ml x u1) (ml y w1)) (add (ml x u2) (ml y w2))
        = en (add x (ml Bv y)) + en y) ∨
    (∃ u1 u2 w1 w2 r : Int × Int, ∃ W' : Int,
      ((r = (1, 0) ∧ W' = 1) ∨ ((r = (0, 1) ∨ r = (1, -1)) ∧ W' = 2)) ∧ ∀ x y : Int × Int,
      Hi ((a0 + 1 : Nat) : Int) b ((c : Nat) : Int) (add (ml x u1) (ml y w1)) (add (ml x u2) (ml y w2))
        = Hi 2 r W' x y) := by
  obtain ⟨α, β, _, v, hv, hv12⟩ := HermMin.min12 a0 c b hE
  rcases hv12 with e | e
  · subst e
    obtain ⟨w1, w2, Bv, h⟩ := HermOneB.one_class a0 c b α β hE hv.symm
    exact Or.inl ⟨α, β, w1, w2, Bv, h⟩
  · subst e
    obtain ⟨w1, w2, r, W', hW, hr, h⟩ := HermTwo.two_class a0 c b α β hE hv.symm
    exact Or.inr ⟨α, β, w1, w2, r, W', HermTwoB.two_cases W' r hW hr, h⟩

end HermClass

#print axioms HermClass.classify
