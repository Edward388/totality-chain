/-
  T330 piece 1369. found/Pnp1369 -- the list condition of win_claim from a claim entry (route (a)-2,
  step (viii), PNP_MAP note 91 progress 62, part (v)): a claim entry is a flag bit followed by bits L.
  When the claim (flag, u) is the last toucher srcV of the segment (clm, Pnp1286; this is what the
  universal last-toucher checks of Pnp1288 give), then: with the flag on, the entry names the node of
  block u by its bits L, and if the readout of register r of that node passed with the value f r and
  the predecessor value at r + r + d + 1 has the cell lists gLL f k, the list read through the claim
  table is srcL padded (Pnp1367.hl_claim); with the flag off, L is 0 bits, the entry names node 0,
  and if its value slot of width W = 2 h is all 0 bits the list is the empty source list padded
  (Pnp1368.hl_zero). hl_entry joins both cases. allF_zB: 0 bits pass allF).

  allF_zB, hl_entry.
    * hl_entry.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1368
import found.Pnp1286

namespace Found.Pnp1369

open Found.Pnp774 (binV)
open Found.Pnp1289 (rdL rb)
open Found.Pnp1294 (rA)
open Found.Pnp1338 (decC)
open Found.Pnp1346 (nN appO)
open Found.Pnp1350 (ownO)
open Found.Pnp1354 (allF)
open Found.Pnp1357 (fixC)
open Found.Pnp1359 (lstC)
open Found.Pnp743 (Val v0 gLL)
open Found.Pnp741 (nthA)
open Found.Pnp1320 (srcV srcL)
open Found.Pnp1352 (zB)
open Found.Pnp1286 (clm)

theorem allF_zB : forall m, allF (zB m) = true
  | 0 => rfl
  | m + 1 => allF_zB m

/-- The list condition of win_claim from a claim entry naming the last toucher. -/
theorem hl_entry (xs : List (List Bool)) (kk W : Nat) (psC ps jv : List Bool)
    (b : Nat) (H : Nat -> List (Prod Nat Nat)) (vals : List Val) (w r d k : Nat)
    (fl : Bool) (L : List Bool) (u : Nat)
    (hcell : rdL xs kk (binV (rA psC jv)) W [] = fl :: L)
    (hcl : clm fl u = srcV b H w r d)
    (hon : fl = true -> Exists fun pc => Exists fun f : Nat -> List (Option Bool) => r < k /\
      nthA v0 vals (r + r + d + 1) = (pc, gLL f k) /\
      Exists fun k' => decC (ownO xs kk W ps L) = appO (f r) (nN k'))
    (hoff : fl = false -> Exists fun h => Exists fun m => W = 2 * h /\ L = zB m /\
      forall i, i < 2 * h -> rb xs kk (binV (rA ps []) + i) = false) :
    Exists fun j => decC (lstC xs kk W psC ps jv) = appO (srcL b H vals w r d) (nN j) := by
  cases fl with
  | true =>
    obtain ⟨pc, f, hr, hv, ho⟩ := hon rfl
    have hc : fixC (rdL xs kk (binV (rA psC jv)) W []) = some L := by rw [hcell]; rfl
    exact Found.Pnp1367.hl_claim xs kk W psC ps jv L b H vals w r d k pc u f hr hv hcl.symm hc ho
  | false =>
    obtain ⟨h, m, hW, hL, hz⟩ := hoff rfl
    subst hW
    have hc : fixC (rdL xs kk (binV (rA psC jv)) (2 * h) []) = some [] := by
      rw [hcell, hL]
      show (match allF (zB m) with | true => some [] | false => none) = some []
      rw [allF_zB]
    exact Found.Pnp1368.hl_zero xs kk h psC ps jv [] b H vals w r d hcl.symm hc hz

end Found.Pnp1369

#print axioms Found.Pnp1369.allF_zB
#print axioms Found.Pnp1369.hl_entry
