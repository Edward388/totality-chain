/-
  T330 piece 1572. found/Pnp1572 -- the source hypothesis for one register from the record condition
  EntOk (route (a)-2, PNP_MAP note 91 progress 207, step (c3-b)): the record condition EntOk of the
  segment d = 0 of register r (Pnp1429, as rec_sound gives it) carries the claim cell (cell), the
  predecessor value with the padded own slot when the flag is set (on), and the zero claim tail and
  zero slot when it is clear (off). With the universal claim check LCk for the claim (fl, u), the
  first configuration with empty register r, the count field equal to the s low bits and the offset
  equation, every covered offset satisfies the source equation of item_hW (Pnp1480) (hsrc_entOk, by
  hsrc_ent of Pnp1567 and hsrc_off of Pnp1568).

  hsrc_entOk.
    * hsrc_entOk.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1571
import found.Pnp1429

namespace Found.Pnp1572

open Found.Pnp20 (Cfg)
open Found.Pnp707 (segI)
open Found.Pnp740 (nthP)
open Found.Pnp731 (nthC)
open Found.Pnp743 (Val rdC)
open Found.Pnp774 (binV)
open Found.Pnp1179 (pw)
open Found.Pnp1286 (LCk)
open Found.Pnp1287 (tp)
open Found.Pnp1338 (decC)
open Found.Pnp1359 (lstC)
open Found.Pnp1429 (EntOk)

/-- The source hypothesis for one register from the record condition of segment 0. -/
theorem hsrc_entOk (c : Cfg) (H : Nat -> List (Prod Nat Nat)) (xs : List (List Bool)) (kx W s K : Nat)
    (psK : Nat -> List Bool) (vals : List Val) (nk : Nat) (psC ps jv L lo : List Bool) (j r u o cnt : Nat)
    (fl : Bool) (hcr : c.regs r = []) (hl : lo.length = s) (hcnt : cnt = binV lo)
    (E : EntOk xs kx W s K psK vals nk psC ps jv r 0 fl L u)
    (hck : forall w', LCk (tp (pw 2 s) H r 0 (j + 1)) (j + 1) fl u w')
    (hoff : segI (pw 2 s) (nthP (H (j + 1)) r).1 * pw 2 s = segI (pw 2 s) (nthP (H u) r).1 * pw 2 s + o) :
    forall e, e < cnt -> rdC c (pw 2 s) H vals (j + 1) r (segI (pw 2 s) (nthP (H (j + 1)) r).1 * pw 2 s + e) =
      nthC (decC (lstC xs kx W psC ps jv)) (o + e) := by
  intro e he
  have heb : e < pw 2 s := Nat.lt_of_lt_of_le he (Found.Pnp1570.cnt_le lo s cnt hl hcnt)
  have hb := Found.Pnp1537.pw_pos s
  cases fl with
  | true =>
    obtain ⟨pc, f, hrn, hv, k', hk⟩ := E.on rfl
    exact Found.Pnp1567.hsrc_ent c (pw 2 s) hb H vals xs kx W nk psC ps jv L f pc j r u o e k' hrn heb hck hv
      E.cell hk hoff
  | false =>
    obtain ⟨h, m, hW, hL, hz⟩ := E.off rfl
    have hcell := E.cell
    rw [hL] at hcell
    exact Found.Pnp1568.hsrc_off c (pw 2 s) hb H vals xs kx W psC ps jv j r u e m h (o + e) heb hck hcell hW hz
      (by rw [hcr]; exact Found.Pnp1571.cell_nil _)

end Found.Pnp1572

#print axioms Found.Pnp1572.hsrc_entOk
