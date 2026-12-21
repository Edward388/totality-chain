/-
  T330 piece 2298. found/Pnp2298 -- the modulus bound of Pnp827 is the one of lib/acc (cell 3, bridge M1).

  Pnp827.modLe and LibAccModelTr.ModLe (window 4, lib/acc/AccModelTr) are the same definition on the same formulas
  (Pnp815.AF): every MOD gate has modulus at most M. They are equivalent (modLe_iff), so InAcc of Pnp827 feeds the
  closure theorems of lib/acc (mods_tr and acc_sym_closed_m) without change.
    * modLe_to, modLeL_to, modLe_of, modLeL_of, modLe_iff.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp827
import lib.acc.AccModelTr

namespace Found.Pnp2298

set_option autoImplicit false

open Found.Pnp815 (AF AFL)
open Found.Pnp827 (modLe modLeL)
open LibAccModelTr (ModLe ModLeL)

mutual
theorem modLe_to (M : Nat) : (f : AF) -> modLe M f -> ModLe M f
  | .var _, _ => True.intro
  | .neg f, h => modLe_to M f h
  | .andG l, h => modLeL_to M l h
  | .orG l, h => modLeL_to M l h
  | .modG _ l, h => And.intro h.1 (modLeL_to M l h.2)
theorem modLeL_to (M : Nat) : (l : AFL) -> modLeL M l -> ModLeL M l
  | .nil, _ => True.intro
  | .cons f l, h => And.intro (modLe_to M f h.1) (modLeL_to M l h.2)
end

mutual
theorem modLe_of (M : Nat) : (f : AF) -> ModLe M f -> modLe M f
  | .var _, _ => True.intro
  | .neg f, h => modLe_of M f h
  | .andG l, h => modLeL_of M l h
  | .orG l, h => modLeL_of M l h
  | .modG _ l, h => And.intro h.1 (modLeL_of M l h.2)
theorem modLeL_of (M : Nat) : (l : AFL) -> ModLeL M l -> modLeL M l
  | .nil, _ => True.intro
  | .cons f l, h => And.intro (modLe_of M f h.1) (modLeL_of M l h.2)
end

theorem modLe_iff (M : Nat) (f : AF) : Iff (modLe M f) (ModLe M f) :=
  Iff.intro (modLe_to M f) (modLe_of M f)

end Found.Pnp2298

#print axioms Found.Pnp2298.modLe_to
#print axioms Found.Pnp2298.modLeL_to
#print axioms Found.Pnp2298.modLe_of
#print axioms Found.Pnp2298.modLeL_of
#print axioms Found.Pnp2298.modLe_iff
