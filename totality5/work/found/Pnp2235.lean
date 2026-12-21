/-
  T330 piece 2235. found/Pnp2235 -- the multilinear extension composed with per-variable affine
  functions has per-variable degree at most the number of variables (gap reduction, window 5 side).

  If every g in gs has degree at most 1 in every coordinate (PerVar 1 m), then
  x |-> mleR L T (the values g x) has degree at most L in every coordinate (per_comp): for the first
  coordinate by mle_comp with the other coordinates fixed, and again after fixing the first point (the
  shifted functions). Here the g are the position bits of the tableau neighbour maps and T is the proof
  table.
    * map_map', allP_imp, allP_map, per_comp.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2234

namespace Found.Pnp2235

set_option autoImplicit false

open DetChain
open Found.Pnp2226 (mleR)
open Found.Pnp2233 (PolyIn polyIn_congr PerVar)
open Found.Pnp2234 (AllP mle_comp per_congr)

theorem map_map' {α β γ : Type} (f : α -> β) (g : β -> γ) : forall l : List α, (l.map f).map g = l.map (fun x => g (f x))
  | [] => rfl
  | x :: l => congrArg (List.cons (g (f x))) (map_map' f g l)

theorem allP_imp {β : Type} (P Q : β -> Prop) (h : forall x, P x -> Q x) : forall l : List β, AllP P l -> AllP Q l
  | [], _ => True.intro
  | x :: l, hl => And.intro (h x hl.1) (allP_imp P Q h l hl.2)

theorem allP_map {α β : Type} (f : α -> β) (Q : β -> Prop) : forall l : List α, AllP (fun x => Q (f x)) l -> AllP Q (l.map f)
  | [], _ => True.intro
  | _ :: l, hl => And.intro hl.1 (allP_map f Q l hl.2)

variable {R : Type} (K : CRing R)

theorem per_comp (L : Nat) (T : List Bool -> R) : forall (m : Nat) (gs : List (List R -> R)),
    AllP (PerVar K 1 m) gs -> PerVar K L m (fun x => mleR K L T (gs.map (fun g => g x)))
  | 0, _, _ => True.intro
  | m + 1, gs, h => And.intro
      (fun xs => polyIn_congr K L _ _
        (fun X => by rw [map_map' (fun g X => g (X :: xs)) (fun g => g X) gs])
        (mle_comp K L T (gs.map (fun g X => g (X :: xs)))
          (allP_map (fun g X => g (X :: xs)) (PolyIn K 1) gs
            (allP_imp _ _ (fun g hg => hg.1 xs) gs h))))
      (fun r => per_congr K L m _ _
        (fun xs => by rw [map_map' (fun g xs => g (r :: xs)) (fun g => g xs) gs])
        (per_comp L T m (gs.map (fun g xs => g (r :: xs)))
          (allP_map (fun g xs => g (r :: xs)) (PerVar K 1 m) gs
            (allP_imp _ _ (fun g hg => hg.2 r) gs h))))

end Found.Pnp2235

#print axioms Found.Pnp2235.map_map'
#print axioms Found.Pnp2235.allP_imp
#print axioms Found.Pnp2235.allP_map
#print axioms Found.Pnp2235.per_comp
