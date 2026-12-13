/-
  T330 piece 1370. found/Pnp1370 -- the last-toucher checks give the claim condition of hl_entry
  (route (a)-2, step (viii), PNP_MAP note 91 progress 63, part (v)): the touch predicate tp of the
  universal checks (Pnp1287) is the one srcV uses, so when every last-toucher check
  LCk (tp sz H r e (j + 1)) (j + 1) fl u w' passes (the universal part of ppst_cert, Pnp1288), the
  claim (fl, u) is the last toucher of segment e of register r for block j + 1 (clm_src), which is
  the hypothesis hcl of Pnp1369.hl_entry).

  srcV_tp, clm_src.
    * clm_src.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1369
import found.Pnp1287

namespace Found.Pnp1370

open Found.Pnp1320 (srcV)
open Found.Pnp1286 (clm LCk lck_iff)
open Found.Pnp1287 (tp)

theorem srcV_tp (sz : Nat) (H : Nat -> List (Prod Nat Nat)) (w r e : Nat) :
    srcV sz H w r e = Found.Pnp692.lastB (tp sz H r e w) w := rfl

/-- Passed last-toucher checks give the claim condition of hl_entry. -/
theorem clm_src (sz : Nat) (H : Nat -> List (Prod Nat Nat)) (j r e : Nat) (fl : Bool) (u : Nat)
    (h : forall w', LCk (tp sz H r e (j + 1)) (j + 1) fl u w') : clm fl u = srcV sz H (j + 1) r e :=
  ((lck_iff (tp sz H r e (j + 1)) (j + 1) fl u).mp h).symm

end Found.Pnp1370

#print axioms Found.Pnp1370.srcV_tp
#print axioms Found.Pnp1370.clm_src
