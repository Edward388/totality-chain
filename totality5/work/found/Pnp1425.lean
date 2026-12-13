/-
  T330 piece 1425. found/Pnp1425 -- soundness of the window record check (route (a)-2, step (viii),
  PNP_MAP note 91 progress 83): with the skeleton decoded from the tape table H = skH s K (tbT xs k psK
  s W W) (Pnp1415), the slot bits ps1, ps2 of the high and length chunks related to psK r (Pnp1419),
  and the claim entries L0, L1 meaning the last touchers (clm fl u = srcV, the universal checks of
  Pnp1288, with the field of an entry on naming u), an accepted window record check (both entries give
  fields and winZ of the read values holds; the end Y of winrec_run, Pnp1424) makes the loaded window of
  register r the register of the window configuration (winrec_sound, from fldZ_win of Pnp1410 with
  tbT_H, slot_cell and hst_tb); the claim entries enter as fl0 :: r0, fl1 :: r1 and the fields f0, f1
  the claim reader computed from them).

  winrec_sound.
    * winrec_sound.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1424
import found.Pnp1286

namespace Found.Pnp1425

open Found.Pnp20 (Cfg)
open Found.Pnp774 (binV)
open Found.Pnp1179 (pw)
open Found.Pnp743 (Val)
open Found.Pnp740 (nthP)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1318 (dropC decL)
open Found.Pnp1346 (nN appO)
open Found.Pnp1320 (srcV srcL srcK)
open Found.Pnp1286 (clm)
open Found.Pnp1387 (skH)
open Found.Pnp1415 (cPos tbT tbT_H)
open Found.Pnp1410 (winZ fldZ_win)
open Found.Pnp1424 (fW)

theorem len_s (xs : List (List Bool)) (k pos s : Nat) : (rdL xs k pos s []).length = s := Found.Pnp1339.len_rdL xs k pos s

theorem cons_of_len (W : Nat) (hW : 1 <= W) : forall (l : List Bool), l.length = W -> Exists fun d => Exists fun t => l = d :: t
  | [], h => by rw [<- h] at hW; exact absurd hW (Nat.not_succ_le_zero 0)
  | d :: t, _ => ⟨d, t, rfl⟩

/-- Soundness of the window record check. -/
theorem winrec_sound (xs : List (List Bool)) (k : Nat) (psK : Nat -> List Bool) (s W K r : Nat) (hr : r < K) (hW : 1 <= W)
    (ps1 ps2 : List Bool) (hl1 : ps1.length = (psK r).length) (hl2 : ps2.length = (psK r).length)
    (hv1 : Found.Pnp676.val ps1 = Found.Pnp676.val (psK r) + s)
    (hv2 : Found.Pnp676.val ps2 = Found.Pnp676.val (psK r) + s + W)
    (p l : List Bool) (c : Cfg) (vals : List Val) (hc : c.regs r = [])
    (fl0 fl1 : Bool) (r0 r1 f0 f1 : List Bool) (u0 u1 : Nat)
    (hu0 : fl0 = true -> binV f0 = u0) (hu1 : fl1 = true -> binV f1 = u1)
    (hcl0 : clm fl0 u0 = srcV (pw 2 s) (skH s K (tbT xs k psK s W W)) (binV p) r 0)
    (hcl1 : clm fl1 u1 = srcV (pw 2 s) (skH s K (tbT xs k psK s W W)) (binV p) r 1)
    (hok : winZ (fl0 :: r0) (fW xs k l W 4) (fl1 :: r1) (fW xs k l W 5)
      (rdL xs k (binV (rA (psK r) p)) s []) (rdL xs k (binV (rA ps1 p)) W [])
      (rdL xs k (binV (rA ps1 f0)) W []) (rdL xs k (binV (rA ps1 f1)) W [])
      (fW xs k l W 0) (fW xs k l W 2) (fW xs k l W 1) (fW xs k l W 3) (fW xs k l W 6) (fW xs k l W 7)
      (rdL xs k (binV (rA ps2 p)) W []) = true)
    (l0 l1 : List (Option Bool)) (j0 j1 : Nat)
    (hl0 : l0 = appO (srcL (pw 2 s) (skH s K (tbT xs k psK s W W)) vals (binV p) r 0) (nN j0))
    (hl1' : l1 = appO (srcL (pw 2 s) (skH s K (tbT xs k psK s W W)) vals (binV p) r 1) (nN j1)) :
    rA (decL (binV (fW xs k l W 3)) (dropC (binV (fW xs k l W 2)) l1))
        (rA (decL (binV (fW xs k l W 1)) (dropC (binV (fW xs k l W 0)) l0)) []) =
      (Found.Pnp746.winCfg c (pw 2 s) (skH s K (tbT xs k psK s W W)) vals (binV p)).regs r := by
  obtain ⟨d0, q0, hd0⟩ := cons_of_len W hW (fW xs k l W 4) (len_s xs k _ W)
  obtain ⟨d1, q1, hd1⟩ := cons_of_len W hW (fW xs k l W 5) (len_s xs k _ W)
  rw [hd0, hd1] at hok
  have sc0 := Found.Pnp1419.slot_cell psK r s W ps1 ps2 p hl1 hl2 hv1 hv2
  have tb := tbT_H xs k psK s W W K (binV p) r hr
  have lw : (rdL xs k (binV (rA (psK r) p)) s []).length = s := len_s xs k _ s
  -- the source cell of a claimed node
  have src : forall (d : Nat) (fl : Bool) (f : List Bool) (u : Nat), (fl = true -> binV f = u) ->
      clm fl u = srcV (pw 2 s) (skH s K (tbT xs k psK s W W)) (binV p) r d ->
      (fl = false -> srcV (pw 2 (rdL xs k (binV (rA (psK r) p)) s []).length) (skH s K (tbT xs k psK s W W)) (binV p) r d = none) /\
      (fl = true -> srcK (pw 2 (rdL xs k (binV (rA (psK r) p)) s []).length) (skH s K (tbT xs k psK s W W)) (binV p) r d =
        Found.Pnp707.segI (pw 2 (rdL xs k (binV (rA (psK r) p)) s []).length)
          (binV (rdL xs k (cPos psK (binV f) r) s []) +
            pw 2 (rdL xs k (binV (rA (psK r) p)) s []).length * binV (rdL xs k (binV (rA ps1 f)) W [])) *
          pw 2 (rdL xs k (binV (rA (psK r) p)) s []).length) := by
    intro d fl f u hu hcl
    rw [lw]
    refine ⟨fun h0 => ?_, fun h1 => ?_⟩
    · rw [<- hcl, h0]; rfl
    · have hs : srcV (pw 2 s) (skH s K (tbT xs k psK s W W)) (binV p) r d = some (binV f) := by
        rw [<- hcl, h1, hu h1]; rfl
      have sc := Found.Pnp1419.slot_cell psK r s W ps1 ps2 f hl1 hl2 hv1 hv2
      have ht := Found.Pnp1416.hst_tb xs k psK s W W K (pw 2 s) (binV p) r d (binV f) hr hs
      rw [len_s] at ht
      rw [ht, sc.2.1]
  have e0 := src 0 fl0 f0 u0 hu0 hcl0
  have e1 := src 1 fl1 f1 u1 hu1 hcl1
  have hlo : (nthP (skH s K (tbT xs k psK s W W) (binV p)) r).1 =
      binV (rdL xs k (binV (rA (psK r) p)) s []) +
        pw 2 (rdL xs k (binV (rA (psK r) p)) s []).length * binV (rdL xs k (binV (rA ps1 p)) W []) := by
    rw [tb.1, sc0.1, sc0.2.1]
  have hlb : binV (rdL xs k (binV (rA ps2 p)) W []) = (nthP (skH s K (tbT xs k psK s W W) (binV p)) r).2 := by
    rw [tb.2.1, sc0.2.2]
  have res := fldZ_win c (skH s K (tbT xs k psK s W W)) vals (binV p) r hc fl0 d0 fl1 d1 r0 q0 r1 q1
    (rdL xs k (binV (rA (psK r) p)) s []) (rdL xs k (binV (rA ps1 p)) W [])
    (rdL xs k (cPos psK (binV f0) r) s []) (rdL xs k (binV (rA ps1 f0)) W [])
    (rdL xs k (cPos psK (binV f1) r) s []) (rdL xs k (binV (rA ps1 f1)) W [])
    (fW xs k l W 0) (fW xs k l W 2) (fW xs k l W 1) (fW xs k l W 3) (fW xs k l W 6) (fW xs k l W 7)
    (rdL xs k (binV (rA ps2 p)) W []) l0 l1 j0 j1 hok e0.1 e1.1 e0.2 e1.2
    ((len_s xs k _ s).trans lw.symm) ((len_s xs k _ s).trans lw.symm) hlb hlo
    (by rw [lw]; exact hl0) (by rw [lw]; exact hl1')
  rw [lw] at res
  exact res

end Found.Pnp1425

#print axioms Found.Pnp1425.len_s
#print axioms Found.Pnp1425.cons_of_len
#print axioms Found.Pnp1425.winrec_sound
