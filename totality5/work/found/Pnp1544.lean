/-
  T330 piece 1544. found/Pnp1544 -- one skeleton entry from the check (route (a)-2, PNP_MAP note 91
  progress 177, step (c2-c)): the cells of the table tbT (Pnp1415) lie at cPos psK w r, and the slot bits
  psK r, ps1, ps2 of register r reach the three chunks from the node number (slot_cell, Pnp1419). With
  binV p = w, the entry equations SkEq of register r at node p (Pnp1543), and the length of the decoded
  own slot equal to bot1 + U - segI(bot1) 2^s (bot1 the bottom of the cell (w, r)), sk_entry gives the
  two hypotheses of skH_skN (Pnp1494) for the cell (w + 1, r): bottom + 2^s = bot1 + U and height 2^s.

  inc_bin, sk_entry.
    * sk_entry.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1543
import found.Pnp1537
import found.Pnp1419

namespace Found.Pnp1544

open Found.Pnp774 (binV)
open Found.Pnp1179 (pw)
open Found.Pnp707 (segI)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1302 (addL binV_addL)
open Found.Pnp1338 (decC)
open Found.Pnp1415 (cPos tbT)
open Found.Pnp1543 (SkEq)

theorem inc_bin (p : List Bool) : binV (addL false p (true :: [])) = binV p + 1 := by
  rw [binV_addL]; rfl

/-- One skeleton entry from the check. -/
theorem sk_entry (xs : List (List Bool)) (k : Nat) (psK : Nat -> List Bool) (s W r w U : Nat) (ps1 ps2 ps3 p : List Bool)
    (hl1 : ps1.length = (psK r).length) (hl2 : ps2.length = (psK r).length)
    (hv1 : Found.Pnp676.val ps1 = Found.Pnp676.val (psK r) + s)
    (hv2 : Found.Pnp676.val ps2 = Found.Pnp676.val (psK r) + s + W) (hp : binV p = w)
    (E : SkEq xs k s W (psK r) ps1 ps2 ps3 p)
    (hown : (decC (rdL xs k (binV (rA ps3 p)) W [])).length =
      (binV (tbT xs k psK s W W w r).1 + pw 2 s * binV (tbT xs k psK s W W w r).2.1) + U -
        segI (pw 2 s) (binV (tbT xs k psK s W W w r).1 + pw 2 s * binV (tbT xs k psK s W W w r).2.1) * pw 2 s) :
    binV (tbT xs k psK s W W (w + 1) r).1 + pw 2 s * binV (tbT xs k psK s W W (w + 1) r).2.1 + pw 2 s =
      binV (tbT xs k psK s W W w r).1 + pw 2 s * binV (tbT xs k psK s W W w r).2.1 + U /\
    binV (tbT xs k psK s W W (w + 1) r).2.2 = pw 2 s := by
  obtain ⟨_, c1, _⟩ := Found.Pnp1419.slot_cell psK r s W ps1 ps2 p hl1 hl2 hv1 hv2
  obtain ⟨d0, d1, d2⟩ := Found.Pnp1419.slot_cell psK r s W ps1 ps2 (addL false p (true :: [])) hl1 hl2 hv1 hv2
  rw [inc_bin, hp] at d0 d1 d2
  rw [hp] at c1
  obtain ⟨E1, E2⟩ := E
  rw [c1, d0, d1] at E1
  rw [d2] at E2
  refine ⟨?_, E2⟩
  exact Found.Pnp1537.sk_one s U _ _ _ _ _ (Found.Pnp1339.len_rdL xs k _ s) (Found.Pnp1339.len_rdL xs k _ s) hown E1

end Found.Pnp1544

#print axioms Found.Pnp1544.inc_bin
#print axioms Found.Pnp1544.sk_entry
