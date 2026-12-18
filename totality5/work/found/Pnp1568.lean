/-
  T330 piece 1568. found/Pnp1568 -- the source hypothesis for an empty claim (route (a)-2,
  PNP_MAP note 91 progress 203, step (c3-b)): when the claim of (r, 0) of block j + 1 is checked and
  empty (flag false), the window cell is the cell of the first configuration (rdC_clm, Pnp1563). The
  readout reads the claim cell false :: zB m, whose fixed node field is empty (allF_zB), so lstC reads
  the slot at the empty node address; the record condition EntOk.off (Pnp1429) says its 2 h bits are
  0, so it decodes to none cells (rdL_zero, dec_zero of Pnp1352) and every cell read is none. So when
  the first configuration has no cell there either, the source hypothesis holds for every offset
  (hsrc_off).

  allF_zB, app_nil_zB, hsrc_off.
    * allF_zB, hsrc_off.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1567
import found.Pnp1352
import found.Pnp1357

namespace Found.Pnp1568

open Found.Pnp20 (Cfg)
open Found.Pnp672 (cellB)
open Found.Pnp707 (segI)
open Found.Pnp740 (nthP)
open Found.Pnp731 (nthC)
open Found.Pnp743 (Val rdC)
open Found.Pnp774 (binV)
open Found.Pnp1286 (LCk)
open Found.Pnp1287 (tp)
open Found.Pnp1289 (rb rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1338 (decC)
open Found.Pnp1352 (zB)
open Found.Pnp1354 (allF)
open Found.Pnp1359 (lstC)

theorem allF_zB : forall m : Nat, allF (zB m) = true
  | 0 => rfl
  | m + 1 => allF_zB m

theorem app_nil_zB : forall W : Nat, zB W ++ [] = zB W
  | 0 => rfl
  | W + 1 => congrArg (List.cons false) (app_nil_zB W)

/-- The source hypothesis for an empty claim. -/
theorem hsrc_off (c : Cfg) (b : Nat) (hb : 1 <= b) (H : Nat -> List (Prod Nat Nat)) (vals : List Val)
    (xs : List (List Bool)) (kx W : Nat) (psC ps jv : List Bool) (j r u e m h x : Nat) (he : e < b)
    (hck : forall w', LCk (tp b H r 0 (j + 1)) (j + 1) false u w')
    (hcell : rdL xs kx (binV (rA psC jv)) W [] = false :: zB m)
    (hW : W = 2 * h) (hz : forall i, i < 2 * h -> rb xs kx (binV (rA ps []) + i) = false)
    (hc0 : cellB (c.regs r) (segI b (nthP (H (j + 1)) r).1 * b + e) = none) :
    rdC c b H vals (j + 1) r (segI b (nthP (H (j + 1)) r).1 * b + e) =
      nthC (decC (lstC xs kx W psC ps jv)) x := by
  have hE := Found.Pnp1566.segE_low b hb (nthP (H (j + 1)) r).1 e he
  rw [Found.Pnp1563.rdC_clm c b H vals (j + 1) r _ false u (by rw [hE]; exact hck)]
  show cellB (c.regs r) _ = _
  rw [hc0]
  show _ = nthC (decC (rdL xs kx (binV (rA ps (Found.Pnp1357.fldC (Found.Pnp1357.fixC
    (rdL xs kx (binV (rA psC jv)) W []))))) W [])) x
  rw [hcell]
  show _ = nthC (decC (rdL xs kx (binV (rA ps (Found.Pnp1357.fldC (match allF (zB m) with
    | true => some [] | false => none)))) W [])) x
  rw [allF_zB m]
  show _ = nthC (decC (rdL xs kx (binV (rA ps [])) W [])) x
  rw [hW, Found.Pnp1352.rdL_zero xs kx (2 * h) _ [] hz, app_nil_zB, Found.Pnp1352.dec_zero h,
    Found.Pnp1567.nthC_nN]

end Found.Pnp1568

#print axioms Found.Pnp1568.allF_zB
#print axioms Found.Pnp1568.app_nil_zB
#print axioms Found.Pnp1568.hsrc_off
