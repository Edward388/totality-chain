/-
  lang/HermFinal — T51 / G4 (b1) at all n, (sw2b′) final form: **every positive binary Hermitian form
  a N α + Tr(ᾱ b β) + c N β over O = ℤ[θ] with a ≥ 1, a c − N b = 1 is, in a suitable basis of O², either
  N(x + B y) + N(y) or (2, θ, 2)**: lang/HermClass leaves (2, 1, 1), which is N(y + x) + N(x) (swap the basis),
  and (2, 1 − θ, 2), which is (2, θ, 2) with the basis swapped (lang/HermSwap.two_conj).
    one11      (2, 1, 1)(x, y) = N(y + x) + N(x)
    add_comm'  add a b = add b a
    final
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import lang.HermClass
import lang.HermSwap
import lib.IntRing

namespace HermFinal

open Euc11 (en)
open HermRed (ml)
open HermChange (Hi add)

theorem one11 (x y : Int × Int) : Hi 2 (1, 0) 1 x y = en (add y (ml (1, 0) x)) + en x :=
  show 2 * ((x.1) * (x.1) + (x.1) * (x.2) + 3 * ((x.2) * (x.2))) + (2 * (((x.1) + (x.2)) * ((1) * (y.1) - 3 * ((0) * (y.2))) - 3 * ((-(x.2)) * ((1) * (y.2) + (0) * (y.1) + (0) * (y.2)))) + (((x.1) + (x.2)) * ((1) * (y.2) + (0) * (y.1) + (0) * (y.2)) + (-(x.2)) * ((1) * (y.1) - 3 * ((0) * (y.2))) + (-(x.2)) * ((1) * (y.2) + (0) * (y.1) + (0) * (y.2)))) + 1 * ((y.1) * (y.1) + (y.1) * (y.2) + 3 * ((y.2) * (y.2))) = (((y.1) + ((1) * (x.1) - 3 * ((0) * (x.2)))) * ((y.1) + ((1) * (x.1) - 3 * ((0) * (x.2)))) + ((y.1) + ((1) * (x.1) - 3 * ((0) * (x.2)))) * ((y.2) + ((1) * (x.2) + (0) * (x.1) + (0) * (x.2))) + 3 * (((y.2) + ((1) * (x.2) + (0) * (x.1) + (0) * (x.2))) * ((y.2) + ((1) * (x.2) + (0) * (x.1) + (0) * (x.2))))) + ((x.1) * (x.1) + (x.1) * (x.2) + 3 * ((x.2) * (x.2))) by lib_int

theorem add_comm' (a b : Int × Int) : add a b = add b a :=
  Prod.ext (show a.1 + b.1 = b.1 + a.1 by lib_int) (show a.2 + b.2 = b.2 + a.2 by lib_int)

theorem final (a0 c : Nat) (b : Int × Int) (hE : ((a0 + 1 : Nat) : Int) * ((c : Nat) : Int) - en b = 1) :
    (∃ u1 u2 w1 w2 Bv : Int × Int, ∀ x y : Int × Int,
      Hi ((a0 + 1 : Nat) : Int) b ((c : Nat) : Int) (add (ml x u1) (ml y w1)) (add (ml x u2) (ml y w2))
        = en (add x (ml Bv y)) + en y) ∨
    (∃ u1 u2 w1 w2 : Int × Int, ∀ x y : Int × Int,
      Hi ((a0 + 1 : Nat) : Int) b ((c : Nat) : Int) (add (ml x u1) (ml y w1)) (add (ml x u2) (ml y w2))
        = Hi 2 (0, 1) 2 x y) := by
  rcases HermClass.classify a0 c b hE with ⟨u1, u2, w1, w2, Bv, h⟩ | ⟨u1, u2, w1, w2, r, W', hc, h⟩
  · exact Or.inl ⟨u1, u2, w1, w2, Bv, h⟩
  · rcases hc with ⟨er, eW⟩ | ⟨er | er, eW⟩
    · subst er
      subst eW
      refine Or.inl ⟨w1, w2, u1, u2, (1, 0), fun x y => ?_⟩
      rw [add_comm' (ml x w1), add_comm' (ml x w2)]
      exact (h y x).trans (one11 y x)
    · subst er
      subst eW
      exact Or.inr ⟨u1, u2, w1, w2, h⟩
    · subst er
      subst eW
      refine Or.inr ⟨w1, w2, u1, u2, fun x y => ?_⟩
      rw [add_comm' (ml x w1), add_comm' (ml x w2)]
      exact (h y x).trans (HermSwap.two_conj x y)

end HermFinal

#print axioms HermFinal.one11
#print axioms HermFinal.add_comm'
#print axioms HermFinal.final
