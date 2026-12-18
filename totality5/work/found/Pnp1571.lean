/-
  T330 piece 1571. found/Pnp1571 -- the source hypothesis for one register with the first
  configuration of the chain (route (a)-2, PNP_MAP note 91 progress 206, step (c3-b)): in pad_allC
  (Pnp1529) the first configuration c has empty registers r < T (hypothesis hc), so it has no cell
  anywhere (cell_nil) and the empty-claim condition hc0 of hsrc_reg (Pnp1570) holds. With the count
  field compared equal to the s low bits of the skeleton cell (cnt_hlo, Pnp1562; cnt_le), hsrc of
  item_hW (Pnp1480) for register r follows from the claim check, the record facts and the offset
  equation (hsrc_regC).

  cell_nil, hsrc_regC.
    * cell_nil, hsrc_regC.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1570

namespace Found.Pnp1571

open Found.Pnp20 (Cfg)
open Found.Pnp672 (cellB)
open Found.Pnp707 (segI)
open Found.Pnp740 (nthP)
open Found.Pnp731 (nthC)
open Found.Pnp741 (nthA)
open Found.Pnp743 (Val v0 rdC gLL)
open Found.Pnp774 (binV)
open Found.Pnp1179 (pw)
open Found.Pnp1286 (LCk)
open Found.Pnp1287 (tp)
open Found.Pnp1289 (rb rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1338 (decC)
open Found.Pnp1346 (nN appO)
open Found.Pnp1350 (ownO)
open Found.Pnp1352 (zB)
open Found.Pnp1359 (lstC)

/-- An empty register has no cell. -/
theorem cell_nil (i : Nat) : cellB [] i = none := rfl

/-- The source hypothesis for one register, first configuration with empty registers. -/
theorem hsrc_regC (c : Cfg) (s : Nat) (H : Nat -> List (Prod Nat Nat)) (vals : List Val)
    (xs : List (List Bool)) (kx W nk : Nat) (psC ps jv L lo : List Bool) (f : Nat -> List (Option Bool))
    (pc j r u o cnt : Nat) (fl : Bool) (hrn : r < nk) (hcr : c.regs r = [])
    (hl : lo.length = s) (hcnt : cnt = binV lo)
    (hck : forall w', LCk (tp (pw 2 s) H r 0 (j + 1)) (j + 1) fl u w')
    (hcell : rdL xs kx (binV (rA psC jv)) W [] = fl :: L)
    (hon : fl = true -> nthA v0 vals (r + r + 0 + 1) = (pc, gLL f nk) /\
      Exists fun k' => decC (ownO xs kx W ps L) = appO (f r) (nN k'))
    (hoffz : fl = false -> Exists fun h => Exists fun m => W = 2 * h /\ L = zB m /\
      forall i, i < 2 * h -> rb xs kx (binV (rA ps []) + i) = false)
    (hoff : segI (pw 2 s) (nthP (H (j + 1)) r).1 * pw 2 s = segI (pw 2 s) (nthP (H u) r).1 * pw 2 s + o) :
    forall e, e < cnt -> rdC c (pw 2 s) H vals (j + 1) r (segI (pw 2 s) (nthP (H (j + 1)) r).1 * pw 2 s + e) =
      nthC (decC (lstC xs kx W psC ps jv)) (o + e) :=
  Found.Pnp1570.hsrc_reg c (pw 2 s) (Found.Pnp1537.pw_pos s) H vals xs kx W nk psC ps jv L f pc j r u o cnt fl hrn
    (Found.Pnp1570.cnt_le lo s cnt hl hcnt) hck hcell hon hoffz
    (fun _ e _ => by rw [hcr]; exact cell_nil _) hoff

end Found.Pnp1571

#print axioms Found.Pnp1571.cell_nil
#print axioms Found.Pnp1571.hsrc_regC
