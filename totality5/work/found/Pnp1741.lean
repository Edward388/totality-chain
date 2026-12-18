/-
  T330 piece 1741. found/Pnp1741 -- the rebuilt window depends on the values only through their cell
  reads (route (a)-2, PNP_MAP note 91 progress 390, completeness step H6z-3b-5): the start configuration
  winCfg (Pnp746) takes its pc from the first predecessor value and reads every other cell of register r
  as cell i of list r of some predecessor value (rdC, Pnp743). So two value lists whose first pcs agree
  and whose lists r < k give the same cell reads (ReadEq) rebuild starts that agree on the pc and the
  registers below k (win_vals). The honest value table stores each list padded with unknown cells
  (padV, tvF_hon of Pnp1740), which reads like the true list (nthC_padV, Pnp1701).

  ReadEq, rdC_vals, win_vals.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp746
import found.Pnp1701

namespace Found.Pnp1741

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp731 (nthC)
open Found.Pnp740 (nthP)
open Found.Pnp741 (nthA)
open Found.Pnp743 (Val v0 nthLL rdC)
open Found.Pnp744 (EqvK)
open Found.Pnp746 (winCfg)

/-- Two value lists read alike on the lists below k. -/
def ReadEq (k : Nat) (vals vals' : List Val) : Prop :=
  (nthA v0 vals 0).1 = (nthA v0 vals' 0).1 /\
  forall t r i, r < k -> nthC (nthLL (nthA v0 vals t).2 r) i = nthC (nthLL (nthA v0 vals' t).2 r) i

theorem rdC_vals (c : Cfg) (b : Nat) (H : Nat -> List (Prod Nat Nat)) (vals vals' : List Val) (k w r i : Nat)
    (hr : r < k) (h : ReadEq k vals vals') : rdC c b H vals w r i = rdC c b H vals' w r i := by
  unfold rdC
  cases Found.Pnp692.lastB _ w with
  | none => rfl
  | some w' => exact h.2 _ r _ hr

theorem win_vals (c : Cfg) (b : Nat) (H : Nat -> List (Prod Nat Nat)) (vals vals' : List Val) (k w : Nat)
    (h : ReadEq k vals vals') : EqvK k (winCfg c b H vals w) (winCfg c b H vals' w) := by
  refine ⟨h.1, fun r hr => ?_⟩
  show Found.Pnp738.mkL (fun e => rdC c b H vals w r ((nthP (H w) r).1 + e)) (nthP (H w) r).2 =
    Found.Pnp738.mkL (fun e => rdC c b H vals' w r ((nthP (H w) r).1 + e)) (nthP (H w) r).2
  exact Found.Pnp746.mkL_congr _ _ _ (fun e _ => rdC_vals c b H vals vals' k w r _ hr h)

end Found.Pnp1741

#print axioms Found.Pnp1741.rdC_vals
#print axioms Found.Pnp1741.win_vals
