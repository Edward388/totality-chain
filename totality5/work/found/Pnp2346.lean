/-
  T330 piece 2346. found/Pnp2346 -- agreement of register functions on a list of registers, and COPY in closed
  form (cell 3, step (S0'): tools for composing the fragments of the replay verifier).

  memN i L tests whether i is one of the registers in L; AllAt F G L says F and G agree at every register of L.
  agree: if F and G agree on L and at every register outside L, they agree everywhere; memN_false splits a false
  membership into a false comparison and the rest. rt, rr: revApp (tr n) [] = tr n and its double. copy_cl: the
  COPY fragment of Pnp78 in closed form.
    * memN, AllAt, memN_false, agree, app_nil', rt, len_rt, copy_cl.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2345

namespace Found.Pnp2346

set_option autoImplicit false

open Found.Pnp20 (Ins upd upd_same upd_other revApp)
open Found.Pnp21 (Frag Runs)
open Found.Pnp23 (tr tr_len revApp_tr)
open Found.Pnp650 (len_app)
open Found.Pnp78 (copyP copy_run)
open Found.Pnp2344 (runs_pt pt3)

def memN (i : Nat) : List Nat -> Bool
  | [] => false
  | r :: L => Nat.beq i r || memN i L

def AllAt (F G : Nat -> List Bool) : List Nat -> Prop
  | [] => True
  | r :: L => F r = G r /\ AllAt F G L

theorem memN_false (i r : Nat) (L : List Nat) (h : memN i (r :: L) = false) : Nat.beq i r = false /\ memN i L = false := by
  cases h1 : Nat.beq i r with
  | true =>
    have h2 : memN i (r :: L) = true := by
      show (Nat.beq i r || memN i L) = true
      rw [h1]
      rfl
    rw [h2] at h
    cases h
  | false =>
    refine And.intro rfl ?_
    have h2 : memN i (r :: L) = memN i L := by
      show (Nat.beq i r || memN i L) = memN i L
      rw [h1]
      rfl
    rw [<- h2]
    exact h

theorem agree (F G : Nat -> List Bool) : forall (L : List Nat), AllAt F G L ->
    (forall i, memN i L = false -> F i = G i) -> forall i, F i = G i
  | [], _, ho, i => ho i rfl
  | r :: L, hA, ho, i => by
    cases h : Nat.beq i r with
    | true =>
      have q := Found.Pnp2.beq_eq i r h
      subst q
      exact hA.1
    | false =>
      refine agree F G L hA.2 (fun j hj => ?_) i
      cases hj2 : Nat.beq j r with
      | true =>
        have q := Found.Pnp2.beq_eq j r hj2
        subst q
        exact hA.1
      | false =>
        refine ho j ?_
        show (Nat.beq j r || memN j L) = false
        rw [hj2, hj]
        rfl

theorem app_nil' : forall l : List Bool, l ++ [] = l
  | [] => rfl
  | b :: l => congrArg (List.cons b) (app_nil' l)

theorem rt (n : Nat) : revApp (tr n) [] = tr n := by
  rw [revApp_tr, app_nil']

theorem len_rt (n : Nat) : (revApp (tr n) []).length = n := by
  rw [rt, tr_len]

theorem copy_cl (prog : List Ins) (o A Q T : Nat) (hf : Frag prog o (copyP A Q T)) (hAQ : Nat.beq A Q = false)
    (hAT : Nat.beq A T = false) (hQT : Nat.beq Q T = false) (x : Nat -> List Bool) :
    Runs prog (4 * (x A).length + 1) o x (o + 7) (upd (upd (upd x A []) Q (revApp (x A) (x Q))) T (revApp (x A) (x T))) :=
  match copy_run prog o A Q T hf hAQ hAT hQT (x A) (x Q) (x T) x rfl rfl rfl with
  | Exists.intro y hy => runs_pt prog _ o x _ y _ hy.1 (pt3 y x A Q T _ _ _ hy.2.1 hy.2.2.1 hy.2.2.2.1 hy.2.2.2.2)

end Found.Pnp2346
#print axioms Found.Pnp2346.memN
#print axioms Found.Pnp2346.AllAt
#print axioms Found.Pnp2346.memN_false
#print axioms Found.Pnp2346.agree
#print axioms Found.Pnp2346.app_nil'
#print axioms Found.Pnp2346.rt
#print axioms Found.Pnp2346.len_rt
#print axioms Found.Pnp2346.copy_cl
