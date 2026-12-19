/-
  T330 piece 1878. found/Pnp1878 -- the run quantities depend on the input list only through the run
  (route (a)-2, PNP_MAP note 91 progress 541, completeness step H9d1e25-8t): the goal check of a block
  speaks about the simulated run on its own input list, which holds that block's witness, while the
  table fact TFH (Pnp1877) speaks about the run on the witness-free list xs0. When the block states St
  agree on two input lists at every block (st_congr, Pnp1860), so do the window bottoms beta, the low
  starts lowS, the register ends endH, the touch predicates touchS, the last touching blocks lastB
  (lastB_congr), the claims cl0 and cl1 and the honest offsets kk (beta_eq ... kk_eq).

  lastB_congr, beta_eq, lowS_eq, endH_eq, touchS_eq, cl0_eq, cl1_eq, kk_eq.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1713
import found.Pnp1860

namespace Found.Pnp1878

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns)
open Found.Pnp692 (lastB)
open Found.Pnp1244 (St)

theorem lastB_congr (f g : Nat -> Bool) (h : forall m, f m = g m) : forall w, lastB f w = lastB g w
  | 0 => rfl
  | w + 1 => by
    show (match f w with | true => some w | false => lastB f w) = (match g w with | true => some w | false => lastB g w)
    rw [h w, lastB_congr f g h w]

section
variable (mw : Nat) (xw xw' : List (List Bool)) (p : List IIns) (b : Nat) (c : Cfg)
  (hS : forall j, St mw xw p b c j = St mw xw' p b c j)
include hS

theorem beta_eq (sz r j : Nat) : Found.Pnp1249.beta mw xw p b sz c r j = Found.Pnp1249.beta mw xw' p b sz c r j := by
  show (Found.Pnp671.bot sz ((St mw xw p b c j).regs r)).length = (Found.Pnp671.bot sz ((St mw xw' p b c j).regs r)).length
  rw [hS j]

theorem lowS_eq (sz r w : Nat) : Found.Pnp1251.lowS mw xw p b sz c r w = Found.Pnp1251.lowS mw xw' p b sz c r w := by
  show Found.Pnp707.segI sz (Found.Pnp1249.beta mw xw p b sz c r w) * sz = Found.Pnp707.segI sz (Found.Pnp1249.beta mw xw' p b sz c r w) * sz
  rw [beta_eq mw xw xw' p b c hS]

theorem endH_eq (sz r w : Nat) : Found.Pnp1251.endH mw xw p b sz c r w = Found.Pnp1251.endH mw xw' p b sz c r w := by
  show ((St mw xw p b c (w + 1)).regs r).length = ((St mw xw' p b c (w + 1)).regs r).length
  rw [hS (w + 1)]

theorem touchS_eq (sz r s m : Nat) : Found.Pnp1245.touchS mw xw p b sz c r s m = Found.Pnp1245.touchS mw xw' p b sz c r s m := by
  show (!(Nat.ble (s * sz + sz) (Found.Pnp671.bot sz ((St mw xw p b c m).regs r)).length)) =
    (!(Nat.ble (s * sz + sz) (Found.Pnp671.bot sz ((St mw xw' p b c m).regs r)).length))
  rw [hS m]

theorem cl0_eq (sz w i : Nat) : Found.Pnp1705.cl0 mw xw p b sz c w i = Found.Pnp1705.cl0 mw xw' p b sz c w i := by
  show lastB (Found.Pnp1245.touchS mw xw p b sz c i (Found.Pnp707.segI sz (Found.Pnp1249.beta mw xw p b sz c i w))) w =
    lastB (Found.Pnp1245.touchS mw xw' p b sz c i (Found.Pnp707.segI sz (Found.Pnp1249.beta mw xw' p b sz c i w))) w
  rw [beta_eq mw xw xw' p b c hS]
  exact lastB_congr _ _ (fun m => touchS_eq mw xw xw' p b c hS sz i _ m) w

theorem cl1_eq (sz w i : Nat) : Found.Pnp1705.cl1 mw xw p b sz c w i = Found.Pnp1705.cl1 mw xw' p b sz c w i := by
  show lastB (Found.Pnp1245.touchS mw xw p b sz c i (Found.Pnp707.segI sz (Found.Pnp1249.beta mw xw p b sz c i w) + 1)) w =
    lastB (Found.Pnp1245.touchS mw xw' p b sz c i (Found.Pnp707.segI sz (Found.Pnp1249.beta mw xw' p b sz c i w) + 1)) w
  rw [beta_eq mw xw xw' p b c hS]
  exact lastB_congr _ _ (fun m => touchS_eq mw xw xw' p b c hS sz i _ m) w

theorem kk_eq (s r v : Nat) : Found.Pnp1713.kk mw xw p b s c r v = Found.Pnp1713.kk mw xw' p b s c r v := by
  show Found.Pnp1179.pw 2 s * (Found.Pnp707.segI (Found.Pnp1179.pw 2 s) (Found.Pnp1249.beta mw xw p b (Found.Pnp1179.pw 2 s) c r v) -
      Found.Pnp707.segI (Found.Pnp1179.pw 2 s) (Found.Pnp1249.beta mw xw p b (Found.Pnp1179.pw 2 s) c r
        (Found.Pnp1709.cn (Found.Pnp1705.cl0 mw xw p b (Found.Pnp1179.pw 2 s) c v r)))) =
    Found.Pnp1179.pw 2 s * (Found.Pnp707.segI (Found.Pnp1179.pw 2 s) (Found.Pnp1249.beta mw xw' p b (Found.Pnp1179.pw 2 s) c r v) -
      Found.Pnp707.segI (Found.Pnp1179.pw 2 s) (Found.Pnp1249.beta mw xw' p b (Found.Pnp1179.pw 2 s) c r
        (Found.Pnp1709.cn (Found.Pnp1705.cl0 mw xw' p b (Found.Pnp1179.pw 2 s) c v r))))
  rw [cl0_eq mw xw xw' p b c hS, beta_eq mw xw xw' p b c hS, beta_eq mw xw xw' p b c hS]

end

end Found.Pnp1878

#print axioms Found.Pnp1878.lastB_congr
#print axioms Found.Pnp1878.beta_eq
#print axioms Found.Pnp1878.lowS_eq
#print axioms Found.Pnp1878.endH_eq
#print axioms Found.Pnp1878.touchS_eq
#print axioms Found.Pnp1878.cl0_eq
#print axioms Found.Pnp1878.cl1_eq
#print axioms Found.Pnp1878.kk_eq
