/-
  T330 piece 1146. found/Pnp1146 -- the co-levels are closed under selection by P_RM tests through a
  computed shrinking map (route (a)-3: Pnp1086 sigK_sel for PiK; the complement of
  (a u || L (g u)) && b u is (!b u || (!L) (g u)) && (!b u || !a u), again of the selected form, so
  sigK_sel applied to the complement of L gives the statement; and as a special case the co-levels
  are closed under the decoding map fET).

  sel_not: the Boolean identity. piK_sel, piK_fET.
    * sel_not, piK_sel, piK_fET.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1086
import found.Pnp1117

namespace Found.Pnp1146

open Found.Pnp3 (PE pe)
open Found.Owf219 (CompF)
open Found.Pnp261 (fET cf_fET)
open Found.Pnp914 (SigK)
open Found.Pnp1010 (BF bf_and bf_or bf_not)
open Found.Pnp267 (T)
open Found.Pnp1117 (PiK)

theorem sel_not (a l b : Bool) : (!((a || l) && b)) = ((!b || !l) && (!b || !a)) := by
  cases a <;> cases l <;> cases b <;> rfl

theorem piK_sel (k : Nat) (L : List Bool -> Bool) (hL : PiK k L) (g : List Bool -> List Bool) (cg : PE)
    (a b : List Bool -> Bool) (hg : CompF T g) (lg : forall u, (g u).length <= pe cg u.length)
    (ca : BF T a) (cb : BF T b) : PiK k (fun u => (a u || L (g u)) && b u) :=
  Found.Pnp1086.sigK_congr k _ _
    (Found.Pnp1086.sigK_sel k (fun u => !(L u)) hL g cg (fun u => !(b u)) (fun u => !(b u) || !(a u)) hg lg
      (bf_not T b cb) (bf_or T _ _ (bf_not T b cb) (bf_not T a ca)))
    (fun u => (sel_not (a u) (L (g u)) (b u)).symm)

theorem piK_fET (k : Nat) (L : List Bool -> Bool) (h : PiK k L) : PiK k (fun u => L (fET u)) :=
  Found.Pnp1086.sigK_fET k (fun u => !(L u)) h

end Found.Pnp1146

#print axioms Found.Pnp1146.sel_not
#print axioms Found.Pnp1146.piK_sel
#print axioms Found.Pnp1146.piK_fET
