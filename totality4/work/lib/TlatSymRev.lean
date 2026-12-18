/-
  lib/TlatSymRev.lean — T46 shared library: reversing the Sym^m root list swaps the two Satake parameters, so the
  coefficients of the Sym^m Euler factor are symmetric in al, be and the functional equation of lib/TlatSymFE
  becomes self-dual.
    rv_rts      rv (rts al be m 0) = rts be al m 0
    esym_swap   e_k(rts be al m 0) = e_k(rts al be m 0)
    sym_fe_self for k + r = m + 1:  e_k(rts al be m 0) · d^{tri m} = (d^m)^k · e_r(rts al be m 0)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymRevAux

namespace LibTlatSymRev
open DetChain LibRing LibNewton LibEsymRevL LibEsymRevAux LibTlatSymEsym

section
variable {V : Type} (K : CRing V)

/-- **Reversing the root list swaps the parameters.** -/
theorem rv_rts (al be : V) : ∀ i : Nat, rv (rts K al be i 0) = rts K be al i 0
  | 0 => rfl
  | i + 1 => by
    rw [rts_snoc K al be i 0, rv_append ((rts K al be i 0).map (K.mul al)) [LibTlatUpPow.pw K be (i + 1 + 0)],
      rv_map K al (rts K al be i 0), rv_rts al be i]
    show LibTlatUpPow.pw K be (i + 1 + 0) :: (rts K be al i 0).map (K.mul al)
      = K.mul (LibTlatUpPow.pw K be (i + 1)) (LibTlatUpPow.pw K al 0) :: rts K be al i 1
    rw [rts_shift K be al i 1, show i + 1 + 0 = i + 1 from rfl,
      show LibTlatUpPow.pw K al 1 = al from by show K.mul K.one al = al; lib_ring,
      show K.mul (LibTlatUpPow.pw K be (i + 1)) (LibTlatUpPow.pw K al 0)
        = LibTlatUpPow.pw K be (i + 1) from by
          show K.mul (LibTlatUpPow.pw K be (i + 1)) K.one = _; lib_ring]

/-- **The coefficients are symmetric in the two parameters.** -/
theorem esym_swap (al be : V) (m k : Nat) :
    esym K (rts K be al m 0) k = esym K (rts K al be m 0) k := by
  rw [← rv_rts K al be m, esym_rv K (rts K al be m 0) k]

/-- **The self-dual functional equation of the Sym^m factor.** -/
theorem sym_fe_self (al be : V) (m k r : Nat) (h : m + 1 = k + r) :
    K.mul (esym K (rts K al be m 0) k) (LibTlatUpPow.pw K (K.mul al be) (LibTlatSymDual.tri m))
      = K.mul (LibTlatUpPow.pw K (LibTlatUpPow.pw K (K.mul al be) m) k)
        (esym K (rts K al be m 0) r) := by
  rw [← esym_swap K al be m k]
  exact LibTlatSymFE.sym_fe K al be m k r h
end

end LibTlatSymRev

#print axioms LibTlatSymRev.rv_rts
#print axioms LibTlatSymRev.esym_swap
#print axioms LibTlatSymRev.sym_fe_self
