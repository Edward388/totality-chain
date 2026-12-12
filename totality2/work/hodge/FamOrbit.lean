/-
  hodge/FamOrbit.lean — T41 cycle 1195 (goal G770): the Galois orbit of the family F_p. With
  stabB m c t = (t·c ⊆ c) ∧ (c ⊆ t·c) as a Bool test (lists without repetitions), by rfl:
    stab3, stab5, stab17   the units t of 14p with t·F_p = F_p are exactly the units ≡ 1 (mod 14):
                           [1, 29] (p = 3), [1, 29, 43, 57] (p = 5), 16 units (p = 17)
  so the Galois orbit of F_p has φ(14) = 6 members (computed also for p = 19, 31). Reason: t ≡ 1 (mod 14) fixes the
  moved element (≡ 0 mod p) and permutes the coset; any other t changes the residue mod 14.

  Lean 4 core plus hodge/FamBal (fam), hodge/FermatPrime (units), hodge/TwistBal (tw).
-/
import hodge.FamBal
import hodge.TwistBal

namespace FamOrbit
open Indecomp FamBal

def stabB (m : Nat) (c : List Nat) (t : Nat) : Bool :=
  (TwistBal.tw m t c).all (fun x => c.contains x) && c.all (fun x => (TwistBal.tw m t c).contains x)

theorem stab3 : (FermatPrime.units 42).filter (stabB 42 (fam 3 1)) = [1, 29] := rfl
theorem stab5 : (FermatPrime.units 70).filter (stabB 70 (fam 5 1)) = [1, 29, 43, 57] := rfl
theorem stab17 : (FermatPrime.units 238).filter (stabB 238 (fam 17 6))
    = [1, 15, 29, 43, 57, 71, 99, 113, 127, 141, 155, 169, 183, 197, 211, 225] := rfl
theorem units_count : ((FermatPrime.units 42).length, (FermatPrime.units 70).length, (FermatPrime.units 238).length) = (12, 24, 96) := rfl

end FamOrbit

#print axioms FamOrbit.stab3
#print axioms FamOrbit.stab5
#print axioms FamOrbit.stab17
#print axioms FamOrbit.units_count
