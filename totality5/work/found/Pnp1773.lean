/-
  T330 piece 1773. found/Pnp1773 -- the delayed run is the run one block later (route (a)-2, PNP_MAP
  note 91 progress 424, completeness step H7-e): the delayed program dlyP P b (Pnp1772) started at
  pc |P| + 1 with registers R spends block 0 in the delay and is at the start configuration (0, R)
  after it (blk0_dly); from then on it runs as the closed program P. So its block j + 1 configuration
  is the block j configuration of P from (0, R) (st_dly), for the block configurations St of Pnp1244.

  dly_at, blk0_dly, st_dly.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1772
import found.Pnp1238
import found.Pnp1244

namespace Found.Pnp1773

set_option autoImplicit false

open Found.Pnp20 (Cfg Ins)
open Found.Pnp774 (IIns inthI)
open Found.Pnp1237 (irunW)
open Found.Pnp1516 (ClosedP)
open Found.Pnp1772 (dlyL dlyP)

theorem dly_at (P : List IIns) (n : Nat) (i : Nat) :
    inthI (dlyP P n) (P.length + 1 + i) = inthI (dlyL (P.length + 1) n) i := by
  show inthI (P ++ (IIns.base (Ins.jmp P.length) :: dlyL (P.length + 1) n)) (P.length + 1 + i) = _
  rw [Nat.add_assoc, Found.Pnp1772.inthI_len P _ (1 + i), Nat.add_comm 1 i]
  rfl

theorem blk0_dly (mw : Nat) (xw : List (List Bool)) (P : List IIns) (b : Nat) (R : Nat -> List Bool) :
    irunW mw xw (dlyP P (b + 1)) (b + 1) (Cfg.mk (P.length + 1) R) = Cfg.mk 0 R :=
  Found.Pnp1772.dly_run mw xw (dlyP P (b + 1)) b (P.length + 1) R (fun i => dly_at P (b + 1) i)

theorem st_dly (mw : Nat) (xw : List (List Bool)) (P : List IIns) (hP : ClosedP P) (b : Nat)
    (R : Nat -> List Bool) (j : Nat) :
    Found.Pnp1244.St mw xw (dlyP P (b + 1)) (b + 1) (Cfg.mk (P.length + 1) R) (j + 1) =
      Found.Pnp1244.St mw xw P (b + 1) (Cfg.mk 0 R) j := by
  show irunW mw xw (dlyP P (b + 1)) ((b + 1) * j + (b + 1)) (Cfg.mk (P.length + 1) R) =
    irunW mw xw P ((b + 1) * j) (Cfg.mk 0 R)
  rw [Nat.add_comm ((b + 1) * j) (b + 1), Found.Pnp1238.irunW_add mw xw _ (b + 1) ((b + 1) * j),
    blk0_dly mw xw P b R]
  exact Found.Pnp1772.run_dly mw xw P hP (b + 1) ((b + 1) * j) (Cfg.mk 0 R) (Nat.zero_le _)

end Found.Pnp1773

#print axioms Found.Pnp1773.dly_at
#print axioms Found.Pnp1773.blk0_dly
#print axioms Found.Pnp1773.st_dly
