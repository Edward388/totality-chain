/-
  T330 piece 1570. found/Pnp1570 -- the source hypothesis for one register, both claim cases
  (route (a)-2, PNP_MAP note 91 progress 205, step (c3-b)): with the claim of (r, 0) of block j + 1
  checked with flag fl and node u, the claim cell fl :: L read by the readout, the record facts of
  EntOk (on: the predecessor value and the padded own slot; off: zero claim tail and zero slot), the
  first configuration empty at the bottom segment when the claim is empty, the offset equation, and
  a count c <= b, every covered offset e < c satisfies the source equation of item_hW (Pnp1480)
  (hsrc_reg: hsrc_ent of Pnp1567 for fl = true, hsrc_off of Pnp1568 for fl = false). The count bound
  c <= b holds for the count field of cnt_hlo (Pnp1562), which has s bits (cnt_le).

  hsrc_reg, cnt_le.
    * hsrc_reg, cnt_le.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1568
import found.Pnp1569

namespace Found.Pnp1570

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

/-- The source hypothesis for one register in both claim cases. -/
theorem hsrc_reg (c : Cfg) (b : Nat) (hb : 1 <= b) (H : Nat -> List (Prod Nat Nat)) (vals : List Val)
    (xs : List (List Bool)) (kx W nk : Nat) (psC ps jv L : List Bool) (f : Nat -> List (Option Bool))
    (pc j r u o cnt : Nat) (fl : Bool) (hrn : r < nk) (hcb : cnt <= b)
    (hck : forall w', LCk (tp b H r 0 (j + 1)) (j + 1) fl u w')
    (hcell : rdL xs kx (binV (rA psC jv)) W [] = fl :: L)
    (hon : fl = true -> nthA v0 vals (r + r + 0 + 1) = (pc, gLL f nk) /\
      Exists fun k' => decC (ownO xs kx W ps L) = appO (f r) (nN k'))
    (hoffz : fl = false -> Exists fun h => Exists fun m => W = 2 * h /\ L = zB m /\
      forall i, i < 2 * h -> rb xs kx (binV (rA ps []) + i) = false)
    (hc0 : fl = false -> forall e, e < b -> cellB (c.regs r) (segI b (nthP (H (j + 1)) r).1 * b + e) = none)
    (hoff : segI b (nthP (H (j + 1)) r).1 * b = segI b (nthP (H u) r).1 * b + o) :
    forall e, e < cnt -> rdC c b H vals (j + 1) r (segI b (nthP (H (j + 1)) r).1 * b + e) =
      nthC (decC (lstC xs kx W psC ps jv)) (o + e) := by
  intro e he
  have heb : e < b := Nat.lt_of_lt_of_le he hcb
  cases fl with
  | true =>
    obtain ⟨hv, k', hk⟩ := hon rfl
    exact Found.Pnp1567.hsrc_ent c b hb H vals xs kx W nk psC ps jv L f pc j r u o e k' hrn heb hck hv hcell hk hoff
  | false =>
    obtain ⟨h, m, hW, hL, hz⟩ := hoffz rfl
    rw [hL] at hcell
    exact Found.Pnp1568.hsrc_off c b hb H vals xs kx W psC ps jv j r u e m h (o + e) heb hck hcell hW hz (hc0 rfl e heb)

/-- A count field compared equal to s low bits is at most 2^s. -/
theorem cnt_le (lo : List Bool) (s cnt : Nat) (hl : lo.length = s) (h : cnt = binV lo) : cnt <= pw 2 s := by
  have t := Found.Pnp1373.binV_lt lo
  rw [hl] at t
  rw [h]
  exact Nat.le_of_lt t

end Found.Pnp1570

#print axioms Found.Pnp1570.hsrc_reg
#print axioms Found.Pnp1570.cnt_le
