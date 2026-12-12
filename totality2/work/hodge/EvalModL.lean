/-
  hodge/EvalModL.lean — T41 goal G529b-d: a reduction certificate for S = Σ_a a·χ(a) ≠ 0 when χ has mixed order
  (parity fails there: modulo the prime over 2 every such S vanishes). Write S = Σ_j c_j ζ^j with c_j = Σ_{ind a = j} a.
  If r is a root of Φ_n in a commutative ring K (for K = Z/ℓ, ℓ ≡ 1 mod n) and c(r) ≠ 0, then c is not a multiple of Φ_n,
  so S ≠ 0 in Z[ζ_n]. Lean 4 core plus lib/Poly (ev_mulP) and lib/ModN (Z/(k+1)).
    not_multiple   ev c r ≠ 0, ev Φ r = 0 ⇒ c ≠ Φ·q for every q
    p7             p = 7, odd χ of order 6 (generator 3): c = [1, 3, 2, 6, 4, 5], Φ₆ = 1 − x + x², ℓ = 13, r = 4:
                   c(4) ≡ 8 (mod 13), Φ₆(4) ≡ 0
-/
import lib.Poly
import lib.ModN

namespace EvalModL
open DetChain LibRing LibPoly

theorem not_multiple {R : Type} (K : CRing R) (c phi : List R) (r : R)
    (hc : ev K c r ≠ K.zero) (hphi : ev K phi r = K.zero) : ∀ q, c ≠ mulP K phi q := fun q h => by
  apply hc
  rw [h, ev_mulP K r phi q, hphi]
  generalize ev K q r = y
  lib_ring

/-- Z/13 as `ZN 12`. -/
abbrev Z13 := LibMod.znR 12

def c7 : List (LibMod.ZN 12) := [LibMod.mk 12 1, LibMod.mk 12 3, LibMod.mk 12 2, LibMod.mk 12 6,
  LibMod.mk 12 4, LibMod.mk 12 5]
def phi6 : List (LibMod.ZN 12) := [LibMod.mk 12 1, LibMod.mk 12 12, LibMod.mk 12 1]

theorem c7_val : (ev Z13 c7 (LibMod.mk 12 4)).val = 8 := rfl
theorem phi6_root : ev Z13 phi6 (LibMod.mk 12 4) = Z13.zero := LibMod.ext 12 rfl

theorem p7 : ∀ q, c7 ≠ mulP Z13 phi6 q :=
  not_multiple Z13 c7 phi6 (LibMod.mk 12 4)
    (fun h => Nat.noConfusion (c7_val.symm.trans (congrArg Subtype.val h) : 8 = 0))
    phi6_root

end EvalModL

#print axioms EvalModL.not_multiple
#print axioms EvalModL.c7_val
#print axioms EvalModL.phi6_root
#print axioms EvalModL.p7
