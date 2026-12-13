/-
  T330 piece 1261. found/Pnp1261 -- (Pnp752 for the short-read machine of Pnp1237) the whole local rule and the true run satisfies it (route (a)-2,
  steps (iv)-(v')).

  A checked node carries its value (pc and cell lists, Pnp743.Val) and the skeleton entry of the
  next block. F2 H w vals is the local rule under a skeleton H: block 0 runs from the start
  configuration; block j + 1 runs the block on the start rebuilt from the predecessor values
  (Pnp746.winCfg), outputs the pc, the cell lists outL (Pnp749) and the next skeleton entry skN of
  the new heights beta + |out_r| (Pnp750). The true run v2 j = (valT j, skT (j + 1)) satisfies
  every local rule of the true skeleton (F2_true), the hypothesis hv of Pnp737.skel_sound.
    * V2, F2, v2, mapFst; mapFst_look, gLL_congr, F2_true.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1260
import found.Pnp737
import found.Pnp752

namespace Found.Pnp1261

open Found.Pnp774 (IIns)
open Found.Pnp1237 (istepW irunW)
open Found.Pnp1238 (irunW_add)
open Found.Pnp1239 (cells_stayW cells_fromW)
open Found.Pnp1240 (blkS block_runS)
open Found.Pnp1238 (blocks_runW)
open Found.Pnp752 (V2 mapFst gLL_congr)

open Found.Pnp20 (Cfg)
open Found.Pnp1256 (ProgOK)
open Found.Pnp671 (top bot tops)
open Found.Pnp1244 (St)
open Found.Pnp1244 (st_succ)
open Found.Pnp1249 (beta)
open Found.Pnp690 (look)
open Found.Pnp1251 (nodeV)
open Found.Pnp740 (nthP)
open Found.Pnp1254 (skT)
open Found.Pnp740 (nthP_skL)
open Found.Pnp741 (prH)
open Found.Pnp743 (Val)
open Found.Pnp1255 (valT)
open Found.Pnp743 (gLL)
open Found.Pnp746 (winCfg)
open Found.Pnp1257 (blk_ok)
open Found.Pnp1259 (outL)
open Found.Pnp1259 (outL_ok)
open Found.Pnp750 (skN)
open Found.Pnp1260 (skN_ok)

/-- The local rule of block w under the skeleton H. -/
def F2 (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (c : Cfg) (k : Nat) (H : Nat -> List (Prod Nat Nat)) : Nat -> List V2 -> V2
  | 0, _ => (valT mw xw p b sz c k 0, skT mw xw p b sz c k 1)
  | j + 1, vals =>
    (((irunW mw xw p b (winCfg c sz H (mapFst vals) (j + 1))).pc, gLL (fun r => outL mw xw p b sz c H (mapFst vals) (j + 1) r) k),
      skN sz (fun r => (nthP (H (j + 1)) r).1 + ((irunW mw xw p b (winCfg c sz H (mapFst vals) (j + 1))).regs r).length) k)

/-- The true run with the next skeleton entries. -/
def v2 (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (c : Cfg) (k j : Nat) : V2 := (valT mw xw p b sz c k j, skT mw xw p b sz c k (j + 1))

theorem mapFst_look (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (c : Cfg) (k : Nat) : forall l : List Nat,
    mapFst (look (v2 mw xw p b sz c k) l) = look (valT mw xw p b sz c k) l
  | [] => rfl
  | i :: l => congrArg (List.cons (valT mw xw p b sz c k i)) (mapFst_look mw xw p b sz c k l)

/-- The true run satisfies every local rule of the true skeleton. -/
theorem F2_true (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (hsz : mw + b <= sz) (hb : 1 <= sz) (c : Cfg) (k : Nat) (hok : ProgOK mw xw p k) :
    forall j, v2 mw xw p b sz c k j = F2 mw xw p b sz c k (skT mw xw p b sz c k) j (look (v2 mw xw p b sz c k) (prH sz k (skT mw xw p b sz c k) j))
  | 0 => rfl
  | j + 1 => by
    show (valT mw xw p b sz c k (j + 1), skT mw xw p b sz c k (j + 1 + 1)) =
      (((irunW mw xw p b (winCfg c sz (skT mw xw p b sz c k) (mapFst (look (v2 mw xw p b sz c k) (prH sz k (skT mw xw p b sz c k) (j + 1)))) (j + 1))).pc,
        gLL (fun r => outL mw xw p b sz c (skT mw xw p b sz c k) (mapFst (look (v2 mw xw p b sz c k) (prH sz k (skT mw xw p b sz c k) (j + 1)))) (j + 1) r) k),
        skN sz (fun r => (nthP (skT mw xw p b sz c k (j + 1)) r).1 +
          ((irunW mw xw p b (winCfg c sz (skT mw xw p b sz c k) (mapFst (look (v2 mw xw p b sz c k) (prH sz k (skT mw xw p b sz c k) (j + 1)))) (j + 1))).regs r).length) k)
    rw [mapFst_look]
    have hB := blk_ok mw xw p b sz hsz hb c k j hok
    have hR := block_runS mw xw p b sz hsz (St mw xw p b c (j + 1))
    have hpc : (irunW mw xw p b (winCfg c sz (skT mw xw p b sz c k) (look (valT mw xw p b sz c k) (prH sz k (skT mw xw p b sz c k) (j + 1))) (j + 1))).pc =
        (St mw xw p b c (j + 1 + 1)).pc := by
      rw [hB.1, st_succ mw xw p b c (j + 1)]; exact hR.1.symm
    have hls : gLL (fun r => outL mw xw p b sz c (skT mw xw p b sz c k) (look (valT mw xw p b sz c k) (prH sz k (skT mw xw p b sz c k) (j + 1))) (j + 1) r) k =
        gLL (fun r => nodeV mw xw p b sz c r (j + 1)) k :=
      gLL_congr _ _ k (fun r hr => outL_ok mw xw p b sz hsz hb c k j r hr hok)
    have hsk : skN sz (fun r => (nthP (skT mw xw p b sz c k (j + 1)) r).1 +
        ((irunW mw xw p b (winCfg c sz (skT mw xw p b sz c k) (look (valT mw xw p b sz c k) (prH sz k (skT mw xw p b sz c k) (j + 1))) (j + 1))).regs r).length) k =
        skT mw xw p b sz c k (j + 1 + 1) := by
      refine skN_ok mw xw p b sz c k (j + 1 + 1) _ (fun r hr => ?_)
      have hn : nthP (skT mw xw p b sz c k (j + 1)) r = (beta mw xw p b sz c r (j + 1), (top sz ((St mw xw p b c (j + 1)).regs r)).length) :=
        nthP_skL _ k r hr
      rw [hn, hB.2 r hr, st_succ mw xw p b c (j + 1), hR.2 r, Found.Pnp668.len_app, Nat.add_comm]
      rfl
    rw [hpc, hls, hsk]
    rfl

end Found.Pnp1261

#print axioms Found.Pnp1261.mapFst_look
#print axioms Found.Pnp1261.F2_true
