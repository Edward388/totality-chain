/-
  lib/acc/AccModPe.lean — T46 shared library, ACC0 groundwork (P vs NP step 3, Beigel–Tarui): a MOD p^e gate on
  gate outputs l is the OR, over j < e, of MOD p on the elementary symmetric polynomials e_(p^j) of l
  (lib/acc/AccLucasC, lib/acc/AccEsymB).
    anyE p e l       OR over j < e of MOD p (e_(p^j)(l))
    modB_pp_esym     MOD p^e (number of true entries of l) = anyE p e l
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccEsymB

namespace LibAccModPe
open LibMod LibBinom LibZp LibAccLucasB LibAccLucasC LibAccFermatInd LibAccEsymB

/-- OR over j < e of MOD p on e_(p^j)(l). -/
def anyE (p : Nat) : Nat → List Bool → Bool
  | 0, _ => false
  | e + 1, l => anyE p e l || modB p (eB l (pp p e))

theorem anyE_anyC (p : Nat) (l : List Bool) : ∀ e, anyE p e l = anyC p e (cntB l)
  | 0 => rfl
  | e + 1 => by
    show (anyE p e l || modB p (eB l (pp p e))) = (anyC p e (cntB l) || modB p (C (cntB l) (pp p e)))
    rw [anyE_anyC p l e, eB_count]

/-- **MOD p^e of a gate count = OR over j < e of MOD p on e_(p^j) of the gate outputs.** -/
theorem modB_pp_esym {k : Nat} (hp : Prime1 k) (e : Nat) (l : List Bool) :
    modB (pp (k + 1) e) (cntB l) = anyE (k + 1) e l := by
  rw [anyE_anyC, modB_pp_any hp]

end LibAccModPe

#print axioms LibAccModPe.anyE
#print axioms LibAccModPe.anyE_anyC
#print axioms LibAccModPe.modB_pp_esym
