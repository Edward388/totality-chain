/-
  lang/HermSwap — T51 / G4 (b1) at all n, (sw2b′) tool: **swapping the basis vectors conjugates the middle coefficient**:
    H_(a, b, c)(β, α) = H_(c, b̄, a)(α, β),
  so (2, 1 − θ, 2) = (2, θ̄, 2) is equivalent to (2, θ, 2) (lang/HermTwoB leaves r ∈ {θ, 1 − θ}).
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import lang.HermChange
import lib.IntRing

namespace HermSwap

open HermRed (cj)
open HermChange (Hi)

theorem swap (a c : Int) (b α β : Int × Int) : Hi a b c β α = Hi c (cj b) a α β :=
  show a * ((β.1) * (β.1) + (β.1) * (β.2) + 3 * ((β.2) * (β.2))) + (2 * (((β.1) + (β.2)) * ((b.1) * (α.1) - 3 * ((b.2) * (α.2))) - 3 * ((-(β.2)) * ((b.1) * (α.2) + (b.2) * (α.1) + (b.2) * (α.2)))) + (((β.1) + (β.2)) * ((b.1) * (α.2) + (b.2) * (α.1) + (b.2) * (α.2)) + (-(β.2)) * ((b.1) * (α.1) - 3 * ((b.2) * (α.2))) + (-(β.2)) * ((b.1) * (α.2) + (b.2) * (α.1) + (b.2) * (α.2)))) + c * ((α.1) * (α.1) + (α.1) * (α.2) + 3 * ((α.2) * (α.2))) = c * ((α.1) * (α.1) + (α.1) * (α.2) + 3 * ((α.2) * (α.2))) + (2 * (((α.1) + (α.2)) * (((b.1) + (b.2)) * (β.1) - 3 * ((-(b.2)) * (β.2))) - 3 * ((-(α.2)) * (((b.1) + (b.2)) * (β.2) + (-(b.2)) * (β.1) + (-(b.2)) * (β.2)))) + (((α.1) + (α.2)) * (((b.1) + (b.2)) * (β.2) + (-(b.2)) * (β.1) + (-(b.2)) * (β.2)) + (-(α.2)) * (((b.1) + (b.2)) * (β.1) - 3 * ((-(b.2)) * (β.2))) + (-(α.2)) * (((b.1) + (b.2)) * (β.2) + (-(b.2)) * (β.1) + (-(b.2)) * (β.2)))) + a * ((β.1) * (β.1) + (β.1) * (β.2) + 3 * ((β.2) * (β.2))) by lib_int

theorem two_conj (α β : Int × Int) : Hi 2 (1, -1) 2 β α = Hi 2 (0, 1) 2 α β :=
  (swap 2 2 (1, -1) α β).trans rfl

end HermSwap

#print axioms HermSwap.swap
#print axioms HermSwap.two_conj
