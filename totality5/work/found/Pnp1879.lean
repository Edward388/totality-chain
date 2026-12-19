/-
  T330 piece 1879. found/Pnp1879 -- the table-fact quantities depend on the input list only through the
  run (route (a)-2, PNP_MAP note 91 progress 542, completeness step H9d1e25-8u): continuing Pnp1878,
  when the block states agree on two input lists at every block, so do the true node values nodeV, the
  true skeletons skT, the true values valT and v2, and the table facts TabS and TabH (Pnp1807, Pnp1812)
  hold on one list exactly when on the other; the last-contact check LCk of a predicate depends only on
  its values (lck_congr), so LCk of the touch predicate moves too (nodeV_eq ... lck_touch).

  skL_congr, gLL_congr, nodeV_eq, skT_eq, valT_eq, v2_eq, tabS_move, tabH_move, lck_congr, lck_touch.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1878
import found.Pnp1812
import found.Pnp1261

namespace Found.Pnp1879

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns)
open Found.Pnp1244 (St)
open Found.Pnp1286 (LCk)

theorem skL_congr (f g : Nat -> Prod Nat Nat) (h : forall r, f r = g r) : forall k, Found.Pnp740.skL f k = Found.Pnp740.skL g k
  | 0 => rfl
  | k + 1 => by
    show Found.Pnp740.skL f k ++ [f k] = Found.Pnp740.skL g k ++ [g k]
    rw [skL_congr f g h k, h k]

theorem gLL_congr (f g : Nat -> List (Option Bool)) (h : forall r, f r = g r) : forall k, Found.Pnp743.gLL f k = Found.Pnp743.gLL g k
  | 0 => rfl
  | k + 1 => by
    show Found.Pnp743.gLL f k ++ [f k] = Found.Pnp743.gLL g k ++ [g k]
    rw [gLL_congr f g h k, h k]

theorem lck_congr (f g : Nat -> Bool) (h : forall m, f m = g m) (n : Nat) (fl : Bool) (u w' : Nat)
    (hl : LCk f n fl u w') : LCk g n fl u w' := by
  cases fl with
  | true =>
    obtain ⟨a, bb, cc⟩ := hl
    exact ⟨a, (h u).symm.trans bb, fun x y => (h w').symm.trans (cc x y)⟩
  | false => exact fun x => (h w').symm.trans (hl x)

section
variable (mw : Nat) (xw xw' : List (List Bool)) (p : List IIns) (b : Nat) (c : Cfg)
  (hS : forall j, St mw xw p b c j = St mw xw' p b c j)
include hS

theorem nodeV_eq (sz r w : Nat) : Found.Pnp1251.nodeV mw xw p b sz c r w = Found.Pnp1251.nodeV mw xw' p b sz c r w := by
  show Found.Pnp731.cellsL ((St mw xw p b c (w + 1)).regs r) (Found.Pnp1251.lowS mw xw p b sz c r w)
      (Found.Pnp1251.endH mw xw p b sz c r w - Found.Pnp1251.lowS mw xw p b sz c r w) =
    Found.Pnp731.cellsL ((St mw xw' p b c (w + 1)).regs r) (Found.Pnp1251.lowS mw xw' p b sz c r w)
      (Found.Pnp1251.endH mw xw' p b sz c r w - Found.Pnp1251.lowS mw xw' p b sz c r w)
  rw [hS (w + 1), Found.Pnp1878.lowS_eq mw xw xw' p b c hS, Found.Pnp1878.endH_eq mw xw xw' p b c hS]

theorem skT_eq (sz k w : Nat) : Found.Pnp1254.skT mw xw p b sz c k w = Found.Pnp1254.skT mw xw' p b sz c k w :=
  skL_congr _ _ (fun r => by
    show (Found.Pnp1249.beta mw xw p b sz c r w, (Found.Pnp671.top sz ((St mw xw p b c w).regs r)).length) =
      (Found.Pnp1249.beta mw xw' p b sz c r w, (Found.Pnp671.top sz ((St mw xw' p b c w).regs r)).length)
    rw [Found.Pnp1878.beta_eq mw xw xw' p b c hS, hS w]) k

theorem valT_eq (sz k w : Nat) : Found.Pnp1255.valT mw xw p b sz c k w = Found.Pnp1255.valT mw xw' p b sz c k w := by
  show ((St mw xw p b c (w + 1)).pc, Found.Pnp743.gLL (fun r => Found.Pnp1251.nodeV mw xw p b sz c r w) k) =
    ((St mw xw' p b c (w + 1)).pc, Found.Pnp743.gLL (fun r => Found.Pnp1251.nodeV mw xw' p b sz c r w) k)
  rw [hS (w + 1), gLL_congr _ _ (fun r => nodeV_eq mw xw xw' p b c hS sz r w) k]

theorem v2_eq (sz k j : Nat) : Found.Pnp1261.v2 mw xw p b sz c k j = Found.Pnp1261.v2 mw xw' p b sz c k j := by
  show (Found.Pnp1255.valT mw xw p b sz c k j, Found.Pnp1254.skT mw xw p b sz c k (j + 1)) =
    (Found.Pnp1255.valT mw xw' p b sz c k j, Found.Pnp1254.skT mw xw' p b sz c k (j + 1))
  rw [valT_eq mw xw xw' p b c hS, skT_eq mw xw xw' p b c hS]

theorem tabS_move (xs : List (List Bool)) (k W : Nat) (psC ps jv : List Bool) (sz r w n kv : Nat)
    (h : Found.Pnp1807.TabS xs k W psC ps jv mw xw p b sz c r w n kv) :
    Found.Pnp1807.TabS xs k W psC ps jv mw xw' p b sz c r w n kv := by
  unfold Found.Pnp1807.TabS at h ⊢
  rw [<- nodeV_eq mw xw xw' p b c hS, <- Found.Pnp1878.lowS_eq mw xw xw' p b c hS,
    <- Found.Pnp1878.beta_eq mw xw xw' p b c hS, <- hS (w + 1)]
  exact h

theorem tabH_move (xs : List (List Bool)) (k W K : Nat) (psC Ps : Nat -> List Bool) (jv : List Bool) (s w : Nat)
    (h : Found.Pnp1812.TabH xs k W K psC Ps jv mw xw p b s c w) :
    Found.Pnp1812.TabH xs k W K psC Ps jv mw xw' p b s c w := by
  intro r hr
  obtain ⟨n, hn⟩ := h r hr
  refine ⟨n, ?_⟩
  rw [<- Found.Pnp1878.kk_eq mw xw xw' p b c hS]
  exact tabS_move mw xw xw' p b c hS xs k W (psC r) (Ps r) jv _ r w n _ hn

theorem lck_touch (sz r s n : Nat) (fl : Bool) (u w' : Nat)
    (h : LCk (Found.Pnp1245.touchS mw xw p b sz c r s) n fl u w') :
    LCk (Found.Pnp1245.touchS mw xw' p b sz c r s) n fl u w' :=
  lck_congr _ _ (fun m => Found.Pnp1878.touchS_eq mw xw xw' p b c hS sz r s m) n fl u w' h

end

end Found.Pnp1879

#print axioms Found.Pnp1879.skL_congr
#print axioms Found.Pnp1879.gLL_congr
#print axioms Found.Pnp1879.lck_congr
#print axioms Found.Pnp1879.nodeV_eq
#print axioms Found.Pnp1879.skT_eq
#print axioms Found.Pnp1879.valT_eq
#print axioms Found.Pnp1879.v2_eq
#print axioms Found.Pnp1879.tabS_move
#print axioms Found.Pnp1879.tabH_move
#print axioms Found.Pnp1879.lck_touch
