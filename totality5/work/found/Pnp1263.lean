/-
  T330 piece 1263. found/Pnp1263 -- (Pnp753 for the short-read machine of Pnp1237) the block check of the guessed skeleton and values is sound
  (route (a)-2, step (v'): what the existential guess of the PPST simulation must pass).

  The local rule F2 (Pnp752) depends on the skeleton only up to its block (F2_loc, pointwise in the
  predecessor values, so no function extensionality): rdC reads H at the block and at earlier
  touchers (rdC_loc); the rebuilt start configurations are register-wise equal, so the runs agree
  (Pnp20.run_eqv). skel_sound2 is Pnp737.skel_sound with this pointwise locality. Hence a guessed
  skeleton H with H 0 the true first entry and values u that pass every local rule F2 under H and
  every skeleton check H (j + 1) = (u j).2 are the true skeleton and the true run (check_sound).
    * fL_congr, rdC_loc, win_eqv, outL_loc, skN_congr, F2_loc, skel_sound2, check_sound.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1261
import found.Pnp753
import found.Pnp1262

namespace Found.Pnp1263

open Found.Pnp774 (IIns)
open Found.Pnp1237 (istepW irunW)
open Found.Pnp1238 (irunW_add)
open Found.Pnp1239 (cells_stayW cells_fromW)
open Found.Pnp1240 (blkS block_runS)
open Found.Pnp1238 (blocks_runW)
open Found.Pnp753 (fL_congr rdC_loc win_eqv skN_congr skel_sound2)

open Found.Pnp20 (Cfg Eqv)
open Found.Pnp1262 (run_eqv)
open Found.Pnp1256 (ProgOK)
open Found.Pnp692 (lastB lastB_some)
open Found.Pnp707 (segI)
open Found.Pnp690 (look look_congr)
open Found.Pnp731 (nthC)
open Found.Pnp738 (mkL)
open Found.Pnp740 (nthP)
open Found.Pnp740 (skL)
open Found.Pnp1254 (skT)
open Found.Pnp740 (touchH)
open Found.Pnp740 (lastH_loc)
open Found.Pnp741 (prH prH_lt prH_loc nthA)
open Found.Pnp743 (Val)
open Found.Pnp1255 (valT)
open Found.Pnp743 (gLL)
open Found.Pnp743 (nthLL)
open Found.Pnp743 (v0)
open Found.Pnp743 (rdC)
open Found.Pnp746 (winCfg)
open Found.Pnp746 (mkL_congr)
open Found.Pnp749 (fL)
open Found.Pnp1259 (outC)
open Found.Pnp1259 (outL)
open Found.Pnp750 (skN)
open Found.Pnp750 (skL_congr)
open Found.Pnp752 (V2)
open Found.Pnp1261 (F2)
open Found.Pnp1261 (v2)
open Found.Pnp752 (mapFst)
open Found.Pnp752 (gLL_congr)
open Found.Pnp1261 (F2_true)

theorem outL_loc (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (c : Cfg) (H H' : Nat -> List (Prod Nat Nat)) (vals : List Val) (w : Nat)
    (h : forall m, m <= w -> H m = H' m) (r : Nat) : outL mw xw p b sz c H vals w r = outL mw xw p b sz c H' vals w r := by
  have hE := run_eqv mw xw p b _ _ (win_eqv c sz H H' vals w h)
  unfold outL
  rw [h w (Nat.le_refl w), hE.2 r]
  refine fL_congr _ _ _ _ (fun i => ?_)
  unfold outC
  rw [h w (Nat.le_refl w), rdC_loc c sz H H' vals w h r i, hE.2 r]

theorem F2_loc (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (c : Cfg) (k : Nat) (H H' : Nat -> List (Prod Nat Nat)) :
    forall w, (forall m, m <= w -> H m = H' m) -> forall vals, F2 mw xw p b sz c k H w vals = F2 mw xw p b sz c k H' w vals
  | 0, _, _ => rfl
  | j + 1, h, vals => by
    have hE := run_eqv mw xw p b _ _ (win_eqv c sz H H' (mapFst vals) (j + 1) h)
    show (((irunW mw xw p b (winCfg c sz H (mapFst vals) (j + 1))).pc, gLL (fun r => outL mw xw p b sz c H (mapFst vals) (j + 1) r) k),
      skN sz (fun r => (nthP (H (j + 1)) r).1 + ((irunW mw xw p b (winCfg c sz H (mapFst vals) (j + 1))).regs r).length) k) =
      (((irunW mw xw p b (winCfg c sz H' (mapFst vals) (j + 1))).pc, gLL (fun r => outL mw xw p b sz c H' (mapFst vals) (j + 1) r) k),
      skN sz (fun r => (nthP (H' (j + 1)) r).1 + ((irunW mw xw p b (winCfg c sz H' (mapFst vals) (j + 1))).regs r).length) k)
    rw [hE.1, gLL_congr _ _ k (fun r _ => outL_loc mw xw p b sz c H H' (mapFst vals) (j + 1) h r)]
    have hs : skN sz (fun r => (nthP (H (j + 1)) r).1 + ((irunW mw xw p b (winCfg c sz H (mapFst vals) (j + 1))).regs r).length) k =
        skN sz (fun r => (nthP (H' (j + 1)) r).1 + ((irunW mw xw p b (winCfg c sz H' (mapFst vals) (j + 1))).regs r).length) k :=
      skN_congr sz _ _ k (fun r _ => by rw [h (j + 1) (Nat.le_refl _), hE.2 r])
    rw [hs]

/-- Guessed skeleton and values that pass every block check are the true ones. -/
theorem check_sound (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (hsz : mw + b <= sz) (hb : 1 <= sz) (c : Cfg) (k : Nat) (hok : ProgOK mw xw p k)
    (u : Nat -> V2) (H : Nat -> List (Prod Nat Nat))
    (hu : forall j, u j = F2 mw xw p b sz c k H j (look u (prH sz k H j)))
    (h0 : H 0 = skT mw xw p b sz c k 0) (hs : forall j, H (j + 1) = (u j).2) :
    forall n, (forall j, j <= n -> H j = skT mw xw p b sz c k j) /\ (forall j, j < n -> u j = v2 mw xw p b sz c k j) :=
  skel_sound2 (prH sz k) (F2 mw xw p b sz c k) (fun x => x.2) (skT mw xw p b sz c k 0)
    (fun H j i hi => prH_lt sz k H j i hi) (fun H H' j h => prH_loc sz k H H' j h)
    (fun H H' j h vs => F2_loc mw xw p b sz c k H H' j h vs)
    (v2 mw xw p b sz c k) (skT mw xw p b sz c k) (F2_true mw xw p b sz hsz hb c k hok) rfl (fun _ => rfl) u H hu h0 hs

end Found.Pnp1263

#print axioms Found.Pnp1263.outL_loc
#print axioms Found.Pnp1263.F2_loc
#print axioms Found.Pnp1263.check_sound
