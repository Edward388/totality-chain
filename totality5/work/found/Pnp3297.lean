/-
  T330 piece 3297. found/Pnp3297 -- H67 route (i), MagU piece U3c-5d-2: the last round's query input of the loop's
  final state. By loop_val2 (Pnp3105) the state after j rounds is st X cR Tl (cV (vc (CT TP) v)) for the round value v,
  and the decoded chosen list is revL v.2. So when the chosen list is ps ++ [y] and the context is enc T c', lastQ of
  the final state is the round query input enc (tr 0) (stQ y T c' ps) (lastQ_loop), and the state is in LS (ls_loop).
    * lastQ_loop, ls_loop.
  CIC dependence: none.
-/
import found.Pnp3294
import found.Pnp3105
import found.Pnp3109
namespace Found.Pnp3297
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Pnp614 (cList)
open Found.Pnp2965 (cV)
open Found.Pnp2968 (vc Ty)
open Found.Pnp3028 (CT)
open Found.Pnp3192 (TP)
open Found.Pnp3069 (st)
open Found.Pnp3067 (ptOf stepR ptOf_val)
open Found.Pnp3108 (revL)
open Found.Pnp3105 (Fr2 loop_val2)
open Found.Pnp3139 (stQ)
open Found.Owf215 (iterL)

/-- **lastQ of the loop's final state is the last round's query input.** -/
theorem lastQ_loop (qf : List Bool -> List Bool) (pt : List Bool -> Ty.D TP) (xs ys : List (List Bool)) (T c' : List Bool)
    (j : Nat) (y0 : Ty.D (CT TP)) (ps : List (List Bool)) (y : List Bool)
    (h : revL (Found.Pnp3076.decC (CT TP) (ptOf (iterL (stepR (Fr2 qf pt)) j
      (st (cList (fun x => x) xs) (enc T c') (enc (cList (fun x => x) ys) []) (cV (vc (CT TP) y0)))))).2 = ps ++ [y]) :
    Found.Pnp3294.lastQ (iterL (stepR (Fr2 qf pt)) j
      (st (cList (fun x => x) xs) (enc T c') (enc (cList (fun x => x) ys) []) (cV (vc (CT TP) y0)))) =
      enc (tr 0) (stQ y T c' ps) := by
  rw [Found.Pnp3105.loop_dec2] at h
  rw [loop_val2]
  generalize (Found.Pnp3097.itR (Found.Pnp3105.outR2 qf pt xs ys (enc T c')) j y0 : Ty.D (CT TP)) = v at h ⊢
  obtain ⟨c, l⟩ := v
  have e : l = revL (ps ++ [y]) := by rw [← Found.Pnp3109.revL_revL l]; exact congrArg revL h
  subst e
  exact Found.Pnp3294.lastQ_val _ T c' _ c ps y

/-- the final state is in LS when the chosen list is not empty. -/
theorem ls_loop (qf : List Bool -> List Bool) (pt : List Bool -> Ty.D TP) (xs ys : List (List Bool)) (cR : List Bool)
    (j : Nat) (y0 : Ty.D (CT TP)) (ps : List (List Bool)) (y : List Bool)
    (h : revL (Found.Pnp3076.decC (CT TP) (ptOf (iterL (stepR (Fr2 qf pt)) j
      (st (cList (fun x => x) xs) cR (enc (cList (fun x => x) ys) []) (cV (vc (CT TP) y0)))))).2 = ps ++ [y]) :
    Found.Pnp3294.LS (iterL (stepR (Fr2 qf pt)) j
      (st (cList (fun x => x) xs) cR (enc (cList (fun x => x) ys) []) (cV (vc (CT TP) y0)))) := by
  rw [Found.Pnp3105.loop_dec2] at h
  rw [loop_val2]
  generalize (Found.Pnp3097.itR (Found.Pnp3105.outR2 qf pt xs ys cR) j y0 : Ty.D (CT TP)) = v at h ⊢
  obtain ⟨c, l⟩ := v
  have e : l = y :: revL ps := by
    rw [← Found.Pnp3109.revL_revL l, ← Found.Pnp3137.revL_app1]; exact congrArg revL h
  subst e
  exact ⟨_, _, _, c, y, revL ps, rfl⟩

end Found.Pnp3297

#print axioms Found.Pnp3297.lastQ_loop
#print axioms Found.Pnp3297.ls_loop
