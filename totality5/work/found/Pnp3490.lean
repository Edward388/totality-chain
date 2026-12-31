/-
  T330 piece 3490. found/Pnp3490 -- S5 link lemmas for window 4 (cell S5-c, request of 2026-12-26 23:00).
  Window 4's circuit bound comp_of_formsM (lib/acc/AccFmSize) measures a formula by the node count cA and its moduli by
  modP (lib/acc/AccFmCirc). cA4/cL4 and modP4/modPL4 are those definitions, written with the same equations, so they
  agree with window 4's by structural recursion. ca_le: the node count plus the tail length is at most the code length,
  cA4 f + |r| <= |encA f r| (every constructor of encA writes at least one bit), so cA4 f <= |encA f []| (ca_le0).
  mod_le: modLe M f (Pnp827) gives modP4 (fun m => m <= M) f; mod_le_inv is the converse.
    * cA4, cL4, modP4, modPL4, ca_le, cl_le, ca_le0, mod_le, modL_le, mod_le_inv, modL_le_inv.
  CIC dependence: none.
-/
import found.Pnp827
import found.Pnp2321
import lib.Semi
namespace Found.Pnp3490
set_option autoImplicit false
open Found.Pnp815 (AF AFL)
open Found.Pnp821 (encA encAL)
open Found.Pnp760 (unA)
open Found.Pnp827 (modLe modLeL)

mutual
/-- the node count of window 4 (AccFmSize.cA). -/
def cA4 : AF -> Nat
  | .var _ => 1
  | .neg f => cA4 f + 1
  | .andG l => cL4 l + 1
  | .orG l => cL4 l + 1
  | .modG _ l => cL4 l + 1
def cL4 : AFL -> Nat
  | .nil => 1
  | .cons f l => cA4 f + cL4 l + 1
end

mutual
/-- the modulus condition of window 4 (AccFmCirc.modP). -/
def modP4 (P : Nat -> Prop) : AF -> Prop
  | .var _ => True
  | .neg f => modP4 P f
  | .andG l => modPL4 P l
  | .orG l => modPL4 P l
  | .modG m l => P m /\ modPL4 P l
def modPL4 (P : Nat -> Prop) : AFL -> Prop
  | .nil => True
  | .cons f l => modP4 P f /\ modPL4 P l
end

theorem e1 (a i : Nat) : a + i + 1 + 1 + 1 = (1 + a) + (i + 2) := by lib_nat
theorem e2 (c a : Nat) : c + 1 + a = (c + a) + 1 := by lib_nat
theorem e6 (E m : Nat) : E + m + 1 + 1 + 1 = (E + 1) + (m + 2) := by lib_nat
theorem e4 (x y a : Nat) : x + y + 1 + a = (x + (y + a)) + 1 := by lib_nat
theorem e5 (a : Nat) : 1 + a = a + 1 := by lib_nat

mutual
theorem ca_le : forall (f : AF) (r : List Bool), cA4 f + r.length <= (encA f r).length
  | .var i, r => by
    show 1 + r.length <= (unA i r).length + 1 + 1
    rw [Found.Pnp2321.len_unA_eq, e1]
    exact Nat.le_add_right _ _
  | .neg f, r => by
    show cA4 f + 1 + r.length <= (encA f r).length + 1 + 1
    rw [e2]
    exact Nat.le_succ_of_le (Nat.succ_le_succ (ca_le f r))
  | .andG l, r => by
    show cL4 l + 1 + r.length <= (encAL l r).length + 1 + 1 + 1
    rw [e2]
    exact Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.succ_le_succ (cl_le l r)))
  | .orG l, r => by
    show cL4 l + 1 + r.length <= (encAL l r).length + 1 + 1 + 1
    rw [e2]
    exact Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.succ_le_succ (cl_le l r)))
  | .modG m l, r => by
    show cL4 l + 1 + r.length <= (unA m (encAL l r)).length + 1 + 1
    rw [Found.Pnp2321.len_unA_eq, e2]
    rw [e6]
    exact Nat.le_trans (Nat.succ_le_succ (cl_le l r)) (Nat.le_add_right ((encAL l r).length + 1) (m + 2))
theorem cl_le : forall (l : AFL) (r : List Bool), cL4 l + r.length <= (encAL l r).length
  | .nil, r => by
    show 1 + r.length <= r.length + 1
    rw [e5]; exact Nat.le_refl _
  | .cons f l, r => by
    show cA4 f + cL4 l + 1 + r.length <= (encA f (encAL l r)).length + 1
    rw [e4]
    exact Nat.succ_le_succ (Nat.le_trans (Nat.add_le_add_left (cl_le l r) (cA4 f)) (ca_le f (encAL l r)))
end

/-- **the node count is at most the code length.** -/
theorem ca_le0 (f : AF) : cA4 f <= (encA f []).length := ca_le f []

mutual
theorem mod_le (M : Nat) : forall f : AF, modLe M f -> modP4 (fun m => m <= M) f
  | .var _, _ => True.intro
  | .neg f, h => mod_le M f h
  | .andG l, h => modL_le M l h
  | .orG l, h => modL_le M l h
  | .modG _ l, h => ⟨h.1, modL_le M l h.2⟩
theorem modL_le (M : Nat) : forall l : AFL, modLeL M l -> modPL4 (fun m => m <= M) l
  | .nil, _ => True.intro
  | .cons f l, h => ⟨mod_le M f h.1, modL_le M l h.2⟩
end

mutual
theorem mod_le_inv (M : Nat) : forall f : AF, modP4 (fun m => m <= M) f -> modLe M f
  | .var _, _ => True.intro
  | .neg f, h => mod_le_inv M f h
  | .andG l, h => modL_le_inv M l h
  | .orG l, h => modL_le_inv M l h
  | .modG _ l, h => ⟨h.1, modL_le_inv M l h.2⟩
theorem modL_le_inv (M : Nat) : forall l : AFL, modPL4 (fun m => m <= M) l -> modLeL M l
  | .nil, _ => True.intro
  | .cons f l, h => ⟨mod_le_inv M f h.1, modL_le_inv M l h.2⟩
end

end Found.Pnp3490

#print axioms Found.Pnp3490.e1
#print axioms Found.Pnp3490.e2
#print axioms Found.Pnp3490.e6
#print axioms Found.Pnp3490.e4
#print axioms Found.Pnp3490.e5
#print axioms Found.Pnp3490.ca_le
#print axioms Found.Pnp3490.cl_le
#print axioms Found.Pnp3490.ca_le0
#print axioms Found.Pnp3490.mod_le
#print axioms Found.Pnp3490.modL_le
#print axioms Found.Pnp3490.mod_le_inv
#print axioms Found.Pnp3490.modL_le_inv
