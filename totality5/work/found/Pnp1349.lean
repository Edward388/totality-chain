/-
  T330 piece 1349. found/Pnp1349 -- the slot of register r of node j (route (a)-2, step (viii),
  PNP_MAP note 91 progress 48, part (ii)): node values sit in slots of width 2^e, register r of node j
  in the slot at slotP e t r j = 2^e (r + 2^t j) for r < 2^t. The slot bits psR t e r are the t bits of
  r, most significant first (Pnp686.bin), then e false bits; pushed on the binary node number p they
  give the slot position (ptr_val: binV (rA (psR t e r) p) = slotP e t r (binV p)), so the pointer
  read of Pnp1343 with these bits reads the slot of register r of the node named in the record).

  zsL, psR, slotP; len_zsL, len_psR, rA_app, val_zsL, ptr_val.
    * psR, slotP; len_psR, ptr_val.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1343

namespace Found.Pnp1349

open Found.Pnp774 (binV)
open Found.Pnp1294 (rA)
open Found.Pnp676 (p2 val)
open Found.Pnp686 (bin len_bin val_bin)

/-- e false bits. -/
def zsL : Nat -> List Bool
  | 0 => []
  | e + 1 => false :: zsL e

/-- The slot bits of register r. -/
def psR (t e r : Nat) : List Bool := bin t r ++ zsL e

/-- The position of the slot of register r of node j. -/
def slotP (e t r j : Nat) : Nat := p2 e * (r + p2 t * j)

theorem len_zsL : forall e : Nat, (zsL e).length = e
  | 0 => rfl
  | e + 1 => congrArg Nat.succ (len_zsL e)

theorem len_app' : forall (a b : List Bool), (a ++ b).length = a.length + b.length
  | [], b => (Nat.zero_add _).symm
  | _ :: a, b => by
    show (a ++ b).length + 1 = a.length + 1 + b.length
    rw [len_app' a b, Nat.add_right_comm]

theorem len_psR (t e r : Nat) : (psR t e r).length = t + e := by
  show (bin t r ++ zsL e).length = t + e
  rw [len_app', len_bin, len_zsL]

theorem rA_app : forall (a b m : List Bool), rA (a ++ b) m = rA b (rA a m)
  | [], _, _ => rfl
  | c :: a, b, m => rA_app a b (c :: m)

theorem val_zsL : forall e : Nat, val (zsL e) = 0
  | 0 => rfl
  | e + 1 => val_zsL e

/-- The pointer made from node number p with the slot bits of register r. -/
theorem ptr_val (t e r : Nat) (hr : r < p2 t) (p : List Bool) :
    binV (rA (psR t e r) p) = slotP e t r (binV p) := by
  show binV (rA (bin t r ++ zsL e) p) = p2 e * (r + p2 t * binV p)
  rw [rA_app, Found.Pnp1343.binV_rA, Found.Pnp1343.binV_rA, val_zsL, len_zsL, len_bin, val_bin t r hr, Nat.zero_add]

end Found.Pnp1349

#print axioms Found.Pnp1349.len_zsL
#print axioms Found.Pnp1349.len_app'
#print axioms Found.Pnp1349.len_psR
#print axioms Found.Pnp1349.rA_app
#print axioms Found.Pnp1349.val_zsL
#print axioms Found.Pnp1349.ptr_val
