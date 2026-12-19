/-
  T330 piece 1890. found/Pnp1890 -- the pc and claim-cell facts of a cone item from the table fact
  (route (a)-2, PNP_MAP note 91 progress 553, completeness step H9d1e25-9f): cfQ_eqvR (Pnp1888) asks,
  for the item at node j + 1, that the pc table at j is the capped true pc PCt j and that the true pc
  is within the program (hpcT, hin), and that both claim cells at the item's node field are fixed
  (hfix). The table fact TFH (Pnp1877) of node j says that its pc cell is the true pc, which a closed
  program started within it keeps within it (st_pc_le, Pnp1868), so the cap does nothing (mn_le,
  pc_tfh); the table fact of node v >= 1 says that both claim cells at its bits pass optB, which
  means they are fixed (optB_ex), and the item's node field holds these bits (fix_tfh).

  mn_le, optB_ex, pc_tfh, fix_tfh.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1877
import found.Pnp1718

namespace Found.Pnp1890

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns binV)
open Found.Pnp1179 (pw)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1385 (bitsW)
open Found.Pnp1357 (fixC)
open Found.Pnp1430 (fN)

theorem mn_le (a L : Nat) (h : a <= L) : Found.Pnp1304.mnL a L = a := by
  cases Nat.lt_or_eq_of_le h with
  | inl hl => exact Found.Pnp1304.mn_lt a L hl
  | inr he => rw [Found.Pnp1304.mn_ge a L (Nat.le_of_eq he.symm)]; exact he.symm

theorem optB_ex (o : Option (List Bool)) (h : Found.Pnp1359.optB o = true) : Exists fun f => o = some f := by
  cases o with
  | none => exact Bool.noConfusion h
  | some f => exact ⟨f, rfl⟩

theorem pc_tfh (xs xs0 : List (List Bool)) (h k s T K : Nat) (C0 C1 Ps psC : Nat -> List Bool) (cw : Cfg) (m b : Nat)
    (ps psPd : List Bool) (Pg : List IIns) (sk : Nat -> List (Prod Nat Nat)) (v : Nat)
    (hT : Found.Pnp1877.TFH xs xs0 h k s T K C0 C1 Ps psC cw m b ps psPd Pg sk v)
    (hP : Found.Pnp1516.ClosedP Pg) (hc : cw.pc <= Pg.length) :
    Found.Pnp1502.pcTab xs k (2 * (h + 1)) ps v = Found.Pnp1718.PCt m xs0 Pg b cw v /\
      (Found.Pnp1244.St m xs0 Pg b cw (v + 1)).pc <= Pg.length := by
  have hle := Found.Pnp1868.st_pc_le m xs0 Pg b cw hP hc (v + 1)
  have e : Found.Pnp1502.pcTab xs k (2 * (h + 1)) ps v = (Found.Pnp1244.St m xs0 Pg b cw (v + 1)).pc := hT.1.1
  refine ⟨?_, hle⟩
  show Found.Pnp1502.pcTab xs k (2 * (h + 1)) ps v = Found.Pnp1304.mnL (Found.Pnp1244.St m xs0 Pg b cw (v + 1)).pc Pg.length
  rw [mn_le _ _ hle]
  exact e

theorem fix_tfh (xs xs0 : List (List Bool)) (h k s T K : Nat) (C0 C1 Ps psC : Nat -> List Bool) (cw : Cfg) (m b : Nat)
    (ps psPd : List Bool) (Pg : List IIns) (sk : Nat -> List (Prod Nat Nat)) (v Q : Nat)
    (hT : Found.Pnp1877.TFH xs xs0 h k s T K C0 C1 Ps psC cw m b ps psPd Pg sk v) (h1 : 1 <= v)
    (hq : fN xs k Q (2 * (h + 1)) 0 = bitsW (2 * (h + 1)) v) :
    forall r, r < T -> forall dd, dd < 2 ->
      Exists fun f => fixC (rdL xs k (binV (rA (psC (2 * r + dd)) (fN xs k Q (2 * (h + 1)) 0))) (2 * (h + 1)) []) = some f := by
  intro r hr dd hd
  obtain ⟨_, a2, a3, _⟩ := hT.2 h1
  rw [hq]
  match dd, hd with
  | 0, _ => exact optB_ex _ (a2 r hr)
  | 1, _ => exact optB_ex _ (a3 r hr)
  | d + 2, hd => exact absurd hd (Nat.not_lt_of_le (Nat.le_add_left 2 d))

end Found.Pnp1890

#print axioms Found.Pnp1890.mn_le
#print axioms Found.Pnp1890.optB_ex
#print axioms Found.Pnp1890.pc_tfh
#print axioms Found.Pnp1890.fix_tfh
