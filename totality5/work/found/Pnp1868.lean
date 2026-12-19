/-
  T330 piece 1868. found/Pnp1868 -- the pc facts of a node from the true run (route (a)-2, PNP_MAP note
  91 progress 527, completeness step H9d1e25-8h): three conjuncts of the node fact hF of honI_coneF
  (Pnp1867) are about the pc. For a closed program (ClosedP, Pnp1516) started at a pc within it, every
  block state has its pc within the program (st_pc_le), hence below 2^W when the program length is
  (st_pcW). The block run from the top part of block state v ends at the pc of block state v + 1
  (block_runS, Pnp1240), so the pc table cell of node v holding the pc of block state v + 1 is the pc
  conjunct of hF (pc_cellE).

  st_pc_le, st_pcW, pc_cellE.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1516
import found.Pnp1240
import found.Pnp1244
import found.Pnp1502
import found.Pnp1860

namespace Found.Pnp1868

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns binV)
open Found.Pnp1179 (pw)
open Found.Pnp1237 (irunW)
open Found.Pnp1516 (ClosedP)

theorem st_pc_le (m : Nat) (xs : List (List Bool)) (Pg : List IIns) (b : Nat) (cw : Cfg) (hP : ClosedP Pg)
    (hc : cw.pc <= Pg.length) (v : Nat) : (Found.Pnp1244.St m xs Pg b cw v).pc <= Pg.length :=
  Found.Pnp1516.run_le m xs Pg hP (b * v) cw hc

theorem st_pcW (m : Nat) (xs : List (List Bool)) (Pg : List IIns) (b : Nat) (cw : Cfg) (hP : ClosedP Pg)
    (hc : cw.pc <= Pg.length) (W : Nat) (hW : Pg.length < pw 2 W) (v : Nat) :
    (Found.Pnp1244.St m xs Pg b cw v).pc < pw 2 W :=
  Nat.lt_of_le_of_lt (st_pc_le m xs Pg b cw hP hc v) hW

theorem pc_cellE (m : Nat) (xs xs0 : List (List Bool)) (k W s : Nat) (ps : List Bool) (Pg : List IIns) (b : Nat)
    (cw : Cfg) (hP : ClosedP Pg) (hc : cw.pc <= Pg.length) (hsz : m + b <= pw 2 s) (v : Nat)
    (hrk : Found.Pnp1860.RdK Pg xs xs0)
    (ht : Found.Pnp1502.pcTab xs k W ps v = (Found.Pnp1244.St m xs0 Pg b cw (v + 1)).pc) :
    binV (Found.Pnp1289.rdL xs k (binV (Found.Pnp1294.rA ps (Found.Pnp1385.bitsW W v))) W []) =
      Found.Pnp1304.mnL (irunW m xs Pg b (Found.Pnp671.tops (pw 2 s) (Found.Pnp1244.St m xs0 Pg b cw v))).pc Pg.length := by
  have e1 : (irunW m xs Pg b (Found.Pnp671.tops (pw 2 s) (Found.Pnp1244.St m xs0 Pg b cw v))).pc =
      (Found.Pnp1244.St m xs0 Pg b cw (v + 1)).pc := by
    rw [Found.Pnp1860.run_congr m Pg xs xs0 hrk b, Found.Pnp1244.st_succ m xs0 Pg b cw v]
    exact ((Found.Pnp1240.block_runS m xs0 Pg b (pw 2 s) hsz (Found.Pnp1244.St m xs0 Pg b cw v)).1).symm
  rw [e1, Found.Pnp1516.mn_eq _ _ (st_pc_le m xs0 Pg b cw hP hc (v + 1))]
  exact ht

end Found.Pnp1868

#print axioms Found.Pnp1868.st_pc_le
#print axioms Found.Pnp1868.st_pcW
#print axioms Found.Pnp1868.pc_cellE
