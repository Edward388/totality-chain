/-
  T330 piece 752. found/Pnp752 -- the whole local rule and the true run satisfies it (route (a)-2,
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
import found.Pnp750
import found.Pnp737

namespace Found.Pnp752

open Found.Pnp20 (Ins Cfg run)
open Found.Pnp57 (ProgOK)
open Found.Pnp671 (top bot tops blk block_run)
open Found.Pnp701 (St st_succ)
open Found.Pnp714 (beta)
open Found.Pnp690 (look)
open Found.Pnp732 (nodeV)
open Found.Pnp740 (nthP skT nthP_skL)
open Found.Pnp741 (prH)
open Found.Pnp743 (Val valT gLL)
open Found.Pnp746 (winCfg blk_ok)
open Found.Pnp749 (outL outL_ok)
open Found.Pnp750 (skN skN_ok)

abbrev V2 := Prod Val (List (Prod Nat Nat))

def mapFst : List V2 -> List Val
  | [] => []
  | x :: l => x.1 :: mapFst l

/-- The local rule of block w under the skeleton H. -/
def F2 (p : List Ins) (b : Nat) (c : Cfg) (k : Nat) (H : Nat -> List (Prod Nat Nat)) : Nat -> List V2 -> V2
  | 0, _ => (valT p b c k 0, skT p b c k 1)
  | j + 1, vals =>
    (((run p b (winCfg c b H (mapFst vals) (j + 1))).pc, gLL (fun r => outL p b c H (mapFst vals) (j + 1) r) k),
      skN b (fun r => (nthP (H (j + 1)) r).1 + ((run p b (winCfg c b H (mapFst vals) (j + 1))).regs r).length) k)

/-- The true run with the next skeleton entries. -/
def v2 (p : List Ins) (b : Nat) (c : Cfg) (k j : Nat) : V2 := (valT p b c k j, skT p b c k (j + 1))

theorem mapFst_look (p : List Ins) (b : Nat) (c : Cfg) (k : Nat) : forall l : List Nat,
    mapFst (look (v2 p b c k) l) = look (valT p b c k) l
  | [] => rfl
  | i :: l => congrArg (List.cons (valT p b c k i)) (mapFst_look p b c k l)

theorem gLL_congr (f g : Nat -> List (Option Bool)) : forall k, (forall r, r < k -> f r = g r) -> gLL f k = gLL g k
  | 0, _ => rfl
  | k + 1, h => by
    show gLL f k ++ [f k] = gLL g k ++ [g k]
    rw [gLL_congr f g k (fun r hr => h r (Nat.lt_succ_of_lt hr)), h k (Nat.lt_succ_self k)]

/-- The true run satisfies every local rule of the true skeleton. -/
theorem F2_true (p : List Ins) (b : Nat) (hb : 1 <= b) (c : Cfg) (k : Nat) (hok : ProgOK p k) :
    forall j, v2 p b c k j = F2 p b c k (skT p b c k) j (look (v2 p b c k) (prH b k (skT p b c k) j))
  | 0 => rfl
  | j + 1 => by
    show (valT p b c k (j + 1), skT p b c k (j + 1 + 1)) =
      (((run p b (winCfg c b (skT p b c k) (mapFst (look (v2 p b c k) (prH b k (skT p b c k) (j + 1)))) (j + 1))).pc,
        gLL (fun r => outL p b c (skT p b c k) (mapFst (look (v2 p b c k) (prH b k (skT p b c k) (j + 1)))) (j + 1) r) k),
        skN b (fun r => (nthP (skT p b c k (j + 1)) r).1 +
          ((run p b (winCfg c b (skT p b c k) (mapFst (look (v2 p b c k) (prH b k (skT p b c k) (j + 1)))) (j + 1))).regs r).length) k)
    rw [mapFst_look]
    have hB := blk_ok p b hb c k j hok
    have hR := block_run p b (St p b c (j + 1))
    have hpc : (run p b (winCfg c b (skT p b c k) (look (valT p b c k) (prH b k (skT p b c k) (j + 1))) (j + 1))).pc =
        (St p b c (j + 1 + 1)).pc := by
      rw [hB.1, st_succ p b c (j + 1)]; exact hR.1.symm
    have hls : gLL (fun r => outL p b c (skT p b c k) (look (valT p b c k) (prH b k (skT p b c k) (j + 1))) (j + 1) r) k =
        gLL (fun r => nodeV p b c r (j + 1)) k :=
      gLL_congr _ _ k (fun r hr => outL_ok p b hb c k j r hr hok)
    have hsk : skN b (fun r => (nthP (skT p b c k (j + 1)) r).1 +
        ((run p b (winCfg c b (skT p b c k) (look (valT p b c k) (prH b k (skT p b c k) (j + 1))) (j + 1))).regs r).length) k =
        skT p b c k (j + 1 + 1) := by
      refine skN_ok p b c k (j + 1 + 1) _ (fun r hr => ?_)
      have hn : nthP (skT p b c k (j + 1)) r = (beta p b c r (j + 1), (top b ((St p b c (j + 1)).regs r)).length) :=
        nthP_skL _ k r hr
      rw [hn, hB.2 r hr, st_succ p b c (j + 1), hR.2 r, Found.Pnp668.len_app, Nat.add_comm]
      rfl
    rw [hpc, hls, hsk]
    rfl

end Found.Pnp752

#print axioms Found.Pnp752.mapFst_look
#print axioms Found.Pnp752.gLL_congr
#print axioms Found.Pnp752.F2_true
