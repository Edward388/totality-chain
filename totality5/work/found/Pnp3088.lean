/-
  T330 piece 3088. found/Pnp3088 -- H67 route (i), MagU piece MU3c-20a: the candidate sizes on an invariant state.
  On a state with the invariant InvL Bd xs ys cR the decoders read xs and ys back (dec_invL), so the candidate list
  there has |ys| entries (usOf_len), each answer list has |xs| bits and each point is pt y for some y in ys (usOf_mem).
  So the size hypotheses hK and hp of the round loop follow from bounds on |xs|, |ys| and the point codes (hK_inv,
  hp_inv).
    * map_len, dec_invL, usOf_len, usOf_mem, hK_inv, hp_inv.
  CIC dependence: none.
-/
import found.Pnp3087
namespace Found.Pnp3088
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp3028 (CT)
open Found.Pnp3061 (ansOf)
open Found.Pnp3065 (usOf)
open Found.Pnp3078 (xsS c0S ysS xsS_val ysS_val)
open Found.Pnp3080 (InvL)
open Found.Pnp3082 (ansOf_len mem_map_inv)

variable {T : Ty}

theorem map_len {A B : Type} (f : A -> B) : forall l : List A, (l.map f).length = l.length
  | [] => rfl
  | _ :: l => congrArg Nat.succ (map_len f l)

/-- **the decoders on an invariant state.** -/
theorem dec_invL (Bd : Ty.D (CT T) -> Prop) (xs ys : List (List Bool)) (cR s : List Bool) (h : InvL Bd xs ys cR s) :
    xsS s = xs /\ ysS s = ys :=
  match h with
  | Exists.intro y hy => by
    rw [hy.1]
    exact And.intro (xsS_val xs ys (enc (cV (vc (CT T) y)) cR)) (ysS_val xs ys (enc (cV (vc (CT T) y)) cR))

theorem usOf_len (qf : List Bool -> List Bool) (pt : List Bool -> Ty.D T) (c0 : List Bool) (xs ys : List (List Bool)) :
    (usOf qf pt c0 xs ys).length = ys.length := map_len _ ys

theorem usOf_mem (qf : List Bool -> List Bool) (pt : List Bool -> Ty.D T) (c0 : List Bool) (xs ys : List (List Bool))
    (p : List Bool × Ty.D T) (h : List.Mem p (usOf qf pt c0 xs ys)) :
    p.1.length = xs.length /\ Exists (fun y => List.Mem y ys /\ pt y = p.2) :=
  Exists.elim (mem_map_inv (fun y => (ansOf qf c0 xs y, pt y)) p ys h) (fun y hy =>
    And.intro (by rw [← hy.2]; exact ansOf_len qf c0 xs y) (Exists.intro y (And.intro hy.1 (congrArg Prod.snd hy.2))))

/-- **the hypothesis hK on an invariant state.** -/
theorem hK_inv (qf : List Bool -> List Bool) (pt : List Bool -> Ty.D T) (Bd : Ty.D (CT T) -> Prop)
    (xs ys : List (List Bool)) (cR s : List Bool) (h : InvL Bd xs ys cR s) (K : Nat) (hy : ys.length <= K) :
    (usOf qf pt (c0S s) (xsS s) (ysS s)).length <= K := by
  rw [usOf_len, (dec_invL Bd xs ys cR s h).2]
  exact hy

/-- **the hypothesis hp on an invariant state.** -/
theorem hp_inv (qf : List Bool -> List Bool) (pt : List Bool -> Ty.D T) (Bd : Ty.D (CT T) -> Prop)
    (xs ys : List (List Bool)) (cR s : List Bool) (h : InvL Bd xs ys cR s) (M P : Nat) (hx : xs.length <= M)
    (hP : forall y, List.Mem y ys -> (cV (vc T (pt y))).length <= P) :
    forall p, List.Mem p (usOf qf pt (c0S s) (xsS s) (ysS s)) -> p.1.length <= M /\ (cV (vc T p.2)).length <= P := by
  intro p hp
  have hm := usOf_mem qf pt (c0S s) (xsS s) (ysS s) p hp
  have hd := dec_invL Bd xs ys cR s h
  refine And.intro ?_ ?_
  · rw [hm.1, hd.1]; exact hx
  · match hm.2 with
    | Exists.intro y hy =>
      rw [← hy.2]
      exact hP y (hd.2 ▸ hy.1)

end Found.Pnp3088

#print axioms Found.Pnp3088.map_len
#print axioms Found.Pnp3088.dec_invL
#print axioms Found.Pnp3088.usOf_len
#print axioms Found.Pnp3088.usOf_mem
#print axioms Found.Pnp3088.hK_inv
#print axioms Found.Pnp3088.hp_inv
