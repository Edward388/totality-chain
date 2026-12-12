/-
  T330 piece 746. found/Pnp746 -- the block map fed with the rebuilt windows (route (a)-2,
  step (iv): the computing part of the local rule).

  winCfg builds the start configuration of block w from the skeleton H and the predecessor values:
  the pc after the previous block, and for each register r the window of length tl rebuilt
  (Pnp738.mkL) from the cells beta + e read by rdC (Pnp743). On the true skeleton and true values it
  agrees with tops b of the true start configuration on the pc and the registers r < k (win_ok), so
  under ProgOK p k running the block on it agrees with the block map of the true run (blk_ok,
  Pnp744).
    * winCfg; top_le, len_tb, mkL_congr, win_ok, blk_ok.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp743
import found.Pnp738
import found.Pnp744

namespace Found.Pnp746

open Found.Pnp20 (Ins Cfg run)
open Found.Pnp57 (ProgOK)
open Found.Pnp671 (top bot top_bot tops blk)
open Found.Pnp672 (cellB)
open Found.Pnp701 (St)
open Found.Pnp714 (beta)
open Found.Pnp690 (look)
open Found.Pnp738 (mkL top_mkL)
open Found.Pnp740 (nthP skT nthP_skL)
open Found.Pnp741 (prH nthA)
open Found.Pnp743 (Val valT v0 rdC rdC_ok)
open Found.Pnp744 (EqvK run_eqvK)

/-- The start configuration of block w rebuilt from a skeleton and predecessor values. -/
def winCfg (c : Cfg) (b : Nat) (H : Nat -> List (Prod Nat Nat)) (vals : List Val) (w : Nat) : Cfg :=
  Cfg.mk (nthA v0 vals 0).1 (fun r => mkL (fun e => rdC c b H vals w r ((nthP (H w) r).1 + e)) (nthP (H w) r).2)

theorem top_le : forall (b : Nat) (u : List Bool), (top b u).length <= b
  | 0, _ => Nat.le_refl 0
  | _ + 1, [] => Nat.zero_le _
  | b + 1, _ :: u => Nat.succ_le_succ (top_le b u)

theorem len_tb (b : Nat) (u : List Bool) : u.length = (top b u).length + (bot b u).length := by
  have e := congrArg List.length (top_bot b u)
  rw [Found.Pnp668.len_app] at e
  exact e.symm

theorem mkL_congr (f g : Nat -> Option Bool) : forall n, (forall e, e < n -> f e = g e) -> mkL f n = mkL g n
  | 0, _ => rfl
  | n + 1, h => by
    show Found.Pnp738.oB (f n) :: mkL f n = Found.Pnp738.oB (g n) :: mkL g n
    rw [h n (Nat.lt_succ_self n), mkL_congr f g n (fun e he => h e (Nat.lt_succ_of_lt he))]

/-- On the true skeleton and values the rebuilt start agrees with the true windows. -/
theorem win_ok (p : List Ins) (b : Nat) (hb : 1 <= b) (c : Cfg) (k j : Nat) :
    EqvK k (winCfg c b (skT p b c k) (look (valT p b c k) (prH b k (skT p b c k) (j + 1))) (j + 1))
      (tops b (St p b c (j + 1))) := by
  refine And.intro rfl (fun r hr => ?_)
  show mkL (fun e => rdC c b (skT p b c k) (look (valT p b c k) (prH b k (skT p b c k) (j + 1))) (j + 1) r
      ((nthP (skT p b c k (j + 1)) r).1 + e)) (nthP (skT p b c k (j + 1)) r).2 = top b ((St p b c (j + 1)).regs r)
  have hn : nthP (skT p b c k (j + 1)) r =
      (beta p b c r (j + 1), (top b ((St p b c (j + 1)).regs r)).length) := nthP_skL _ k r hr
  rw [hn]
  refine Eq.trans ?_ (top_mkL b ((St p b c (j + 1)).regs r)).symm
  refine mkL_congr _ _ _ (fun e he => ?_)
  have hle := top_le b ((St p b c (j + 1)).regs r)
  refine rdC_ok p b hb c k j r _ hr (Nat.le_add_right _ e)
    (Nat.add_lt_add_left (Nat.lt_of_lt_of_le he hle) _) ?_
  rw [len_tb b ((St p b c (j + 1)).regs r), Nat.add_comm (top b _).length]
  exact Nat.add_lt_add_left he _

/-- Under ProgOK p k the block run on the rebuilt start agrees with the block map. -/
theorem blk_ok (p : List Ins) (b : Nat) (hb : 1 <= b) (c : Cfg) (k j : Nat) (hok : ProgOK p k) :
    EqvK k (run p b (winCfg c b (skT p b c k) (look (valT p b c k) (prH b k (skT p b c k) (j + 1))) (j + 1)))
      (blk p b (St p b c (j + 1))) :=
  run_eqvK p k hok b _ _ (win_ok p b hb c k j)

end Found.Pnp746

#print axioms Found.Pnp746.top_le
#print axioms Found.Pnp746.len_tb
#print axioms Found.Pnp746.mkL_congr
#print axioms Found.Pnp746.win_ok
#print axioms Found.Pnp746.blk_ok
