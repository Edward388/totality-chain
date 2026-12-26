/-
  T330 piece 2883. found/Pnp2883 -- cell 3, step C2b-3e-8: tools for laying pieces one after another.
  FragAt R o k P says that P, with jump targets shifted by k, sits at position o of R. A shifted piece at the head
  of a list sits at 0 (fragAt_head), a prefix moves it by its length (fragAt_skip), and FragAt R o o P is Pnp21.Frag
  (fragAt_frag), so a program written as p0 ++ (shiftL k1 p1 ++ (shiftL k2 p2 ++ ...)) holds each piece at its
  offset with no list reassociation. A run that stays inside a fragment stays inside the whole program
  (runsI_fragI), so composite programs can be placed again. wcp_blk: at an end-of-block mark the word copier of
  Pnp2877 takes its second exit (10) after 2 steps. revApp_twice and len_revApp are the list facts the word step uses.
    * FragAt, fragAt_head, fragAt_skip, fragAt_frag, runsI_fragI, wcp_blk, revApp_app, revApp_twice, len_revApp.
  CIC dependence: none.
-/
import found.Pnp2882
import found.Pnp2877
namespace Found.Pnp2883
set_option autoImplicit false
open Found.Pnp20 (Ins Cfg nthI run upd revApp upd_same)
open Found.Pnp21 (shift Frag Runs)
open Found.Pnp68 (Inside frag_run)
open Found.Pnp2879 (RunsI runsI_frag run1I_pop0 run1I_pop1 runsI_seq)
open Found.Pnp2882 (shiftL nthI_map nthI_app_l nthI_app_r)
open Found.Pnp2876 (endB)
open Found.Pnp2877 (wcpP)

def FragAt (R : List Ins) (o k : Nat) (P : List Ins) : Prop :=
  forall i ins, nthI P i = some ins -> nthI R (o + i) = some (shift k ins)

theorem fragAt_head (k : Nat) (P C : List Ins) : FragAt (shiftL k P ++ C) 0 k P := fun i ins h => by
  rw [Nat.zero_add]
  exact nthI_app_l _ C i _ (nthI_map k P i ins h)

theorem fragAt_skip (A R : List Ins) (o k : Nat) (P : List Ins) (h : FragAt R o k P) :
    FragAt (A ++ R) (A.length + o) k P := fun i ins hi => by
  rw [Nat.add_assoc, nthI_app_r]
  exact h i ins hi

theorem fragAt_frag (R : List Ins) (o : Nat) (P : List Ins) (h : FragAt R o o P) : Frag R o P := h

/-- **A run inside a fragment stays inside the whole program.** -/
theorem runsI_fragI (prog : List Ins) (o : Nat) (P : List Ins) (hf : Frag prog o P) (n pc e : Nat)
    (x y : Nat -> List Bool) (h : RunsI P n pc x e y) : RunsI prog n (o + pc) x (o + e) y := by
  refine And.intro (runsI_frag prog o P hf n pc e x y h) ?_
  intro m hm
  have r := frag_run prog o P hf m pc x (fun j hj => h.2 j (Nat.lt_trans hj hm))
  have ⟨ins, hi⟩ := h.2 m hm
  refine ⟨shift o ins, ?_⟩
  have e1 : run prog m (Cfg.mk (o + pc) x) = Cfg.mk (o + (run P m (Cfg.mk pc x)).pc) (run P m (Cfg.mk pc x)).regs := by
    rw [← r.1, ← r.2]
  rw [e1]
  exact hf _ ins hi

theorem wcp_blk (r s t : Nat) (rest : List Bool) (x : Nat -> List Bool) (hr : x r = endB ++ rest) :
    RunsI (wcpP r s t) 2 0 x 10 (upd (upd x r (true :: rest)) r rest) := by
  have s1 := run1I_pop0 (wcpP r s t) 0 r 11 1 2 rfl x (true :: rest) hr
  have h1 : upd x r (true :: rest) r = true :: rest := upd_same x r _
  have s2 := run1I_pop1 (wcpP r s t) 1 r 11 9 10 rfl _ rest h1
  exact runsI_seq _ 1 1 0 1 10 x _ _ s1 s2

theorem revApp_app : forall (l m k : List Bool), revApp l (m ++ k) = revApp l m ++ k
  | [], _, _ => rfl
  | b :: l, m, k => revApp_app l (b :: m) k

theorem revApp_twice : forall (l : List Bool), revApp (revApp l []) [] = l
  | [] => rfl
  | b :: l => by
    show revApp (revApp l [b]) [] = b :: l
    have e : revApp l [b] = revApp l [] ++ [b] := revApp_app l [] [b]
    rw [e]
    exact go (revApp l []) b l (revApp_twice l)
where
  go : forall (q : List Bool) (b : Bool) (l : List Bool), revApp q [] = l -> revApp (q ++ [b]) [] = b :: l
    | [], _, _, h => by rw [← h]; rfl
    | c :: q, b, l, h => by
      show revApp (q ++ [b]) [c] = b :: l
      have e1 : revApp (q ++ [b]) [c] = revApp (q ++ [b]) [] ++ [c] := revApp_app _ [] [c]
      have e2 : revApp (c :: q) [] = revApp q [] ++ [c] := revApp_app q [] [c]
      rw [e1]
      rw [e2] at h
      have ⟨l', hl'⟩ := split_last l (revApp q []) c h
      rw [hl'] at h
      have h' : revApp q [] = l' := app_cancel _ _ c h
      rw [go q b l' h', hl']
      rfl
  split_last : forall (l q : List Bool) (c : Bool), q ++ [c] = l -> Exists fun l' => l = l' ++ [c]
    | _, q, _, h => ⟨q, h.symm⟩
  app_cancel : forall (q l : List Bool) (c : Bool), q ++ [c] = l ++ [c] -> q = l
    | [], [], _, _ => rfl
    | [], _ :: l, _, h => by
      cases l with
      | nil => exact nomatch (List.cons.inj h).2
      | cons _ _ => exact nomatch (List.cons.inj h).2
    | _ :: q, [], _, h => by
      cases q with
      | nil => exact nomatch (List.cons.inj h).2
      | cons _ _ => exact nomatch (List.cons.inj h).2
    | a :: q, b :: l, c, h => by
      have ⟨h1, h2⟩ := List.cons.inj h
      rw [h1, app_cancel q l c h2]

theorem len_revApp : forall (l m : List Bool), (revApp l m).length = l.length + m.length
  | [], m => (Nat.zero_add m.length).symm
  | b :: l, m => by
    show (revApp l (b :: m)).length = (l.length + 1) + m.length
    rw [len_revApp l (b :: m)]
    show l.length + (m.length + 1) = _
    rw [Nat.add_right_comm, Nat.add_assoc]

end Found.Pnp2883

#print axioms Found.Pnp2883.fragAt_head
#print axioms Found.Pnp2883.fragAt_skip
#print axioms Found.Pnp2883.fragAt_frag
#print axioms Found.Pnp2883.runsI_fragI
#print axioms Found.Pnp2883.wcp_blk
#print axioms Found.Pnp2883.revApp_app
#print axioms Found.Pnp2883.revApp_twice
#print axioms Found.Pnp2883.len_revApp
