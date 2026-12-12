/-
  T330 piece 393. found/Pnp393 -- the free variables of a restriction, renamed 0..l-1, and the
  assignments that go with them (route W: fifty-second piece, the depth induction for
  bounded-depth circuits).

  A restriction is a vector v of options (Pnp365.get v; none = star). freesK 0 v lists the stars
  in increasing order (as many as stars v, distinct); posL F u is the place of u in F, so the
  stars are renamed 0..stars v - 1. For b on the renamed variables, extV v b is the assignment
  that follows v where it is set and b (posL F u) at a star u; it is consistent with v (cons_ext).
  If every leaf variable of a circuit g is a star of v, then the renamed circuit at b has the value
  of g at extV v b (eval_ren).
    * selN, freesK, posL, optD, extV;
    * beq_self', freesK_len, freesK_ge, mem_freesK, freesK_mem, freesK_dist, posL_lt, posL_inj, cons_ext,
      ext_free, eval_ren.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp391
import found.Pnp366

namespace Found.Pnp393

open Found.Pnp329 (Cons beq_eq)
open Found.Pnp339 (vs)
open Found.Pnp365 (get)
open Found.Pnp366 (stars)
open Found.Pnp123 (Dist)
open Found.Pnp115 (mem_cons_cases)
open Found.Pnp383 (LC evC)
open Found.Pnp387 (AllT)
open Found.Pnp389 (renC ev_ren evC_congr Agr)

def selN : Bool -> Nat -> Nat -> Nat
  | true, a, _ => a
  | false, _, b => b

theorem beq_self' : forall n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => beq_self' n

/-- The stars of v, numbered from k. -/
def freesK : Nat -> List (Option Bool) -> List Nat
  | _, [] => []
  | k, none :: v => k :: freesK (k + 1) v
  | k, some _ :: v => freesK (k + 1) v

/-- The place of u in F (|F| when absent). -/
def posL : List Nat -> Nat -> Nat
  | [], _ => 0
  | x :: F, u => selN (Nat.beq x u) 0 (posL F u + 1)

def optD : Option Bool -> Bool -> Bool
  | some x, _ => x
  | none, y => y

/-- Follow v where it is set, b at the renamed stars. -/
def extV (v : List (Option Bool)) (b : Nat -> Bool) (u : Nat) : Bool :=
  optD (get v u) (b (posL (freesK 0 v) u))

theorem freesK_len : forall (k : Nat) (v : List (Option Bool)), (freesK k v).length = stars v
  | _, [] => rfl
  | k, none :: v => congrArg Nat.succ (freesK_len (k + 1) v)
  | k, some _ :: v => freesK_len (k + 1) v

theorem freesK_ge : forall (k : Nat) (v : List (Option Bool)) (u : Nat), u ∈ freesK k v -> k <= u
  | _, [], _, h => nomatch h
  | k, none :: v, u, h => by
    cases mem_cons_cases h with
    | inl e => rw [e]; exact Nat.le_refl k
    | inr h' => exact Nat.le_of_succ_le (freesK_ge (k + 1) v u h')
  | k, some _ :: v, u, h => Nat.le_of_succ_le (freesK_ge (k + 1) v u h)

/-- A star of v at place i is k + i in the list. -/
theorem freesK_mem : forall (k : Nat) (v : List (Option Bool)) (i : Nat), get v i = none -> i < v.length ->
    k + i ∈ freesK k v
  | _, [], _, _, h => False.elim (Nat.not_lt_zero _ h)
  | k, none :: _, 0, _, _ => List.Mem.head _
  | k, none :: v, i + 1, h, hl => by
    have e : k + (i + 1) = (k + 1) + i := by rw [Nat.add_assoc, Nat.add_comm 1 i]
    rw [e]
    exact List.Mem.tail _ (freesK_mem (k + 1) v i h (Nat.lt_of_succ_lt_succ hl))
  | _, some _ :: _, 0, h, _ => nomatch h
  | k, some _ :: v, i + 1, h, hl => by
    have e : k + (i + 1) = (k + 1) + i := by rw [Nat.add_assoc, Nat.add_comm 1 i]
    rw [e]
    exact freesK_mem (k + 1) v i h (Nat.lt_of_succ_lt_succ hl)

/-- Every member of the list is a star. -/
theorem mem_freesK : forall (k : Nat) (v : List (Option Bool)) (u : Nat), u ∈ freesK k v ->
    Exists fun i => u = k + i /\ get v i = none
  | _, [], _, h => nomatch h
  | k, none :: v, u, h => by
    cases mem_cons_cases h with
    | inl e => exact Exists.intro 0 (And.intro e rfl)
    | inr h' =>
      have ⟨i, ei, gi⟩ := mem_freesK (k + 1) v u h'
      refine Exists.intro (i + 1) (And.intro ?_ gi)
      rw [ei, Nat.add_assoc, Nat.add_comm 1 i]
  | k, some _ :: v, u, h => by
    have ⟨i, ei, gi⟩ := mem_freesK (k + 1) v u h
    refine Exists.intro (i + 1) (And.intro ?_ gi)
    rw [ei, Nat.add_assoc, Nat.add_comm 1 i]

theorem freesK_dist : forall (k : Nat) (v : List (Option Bool)), Dist (freesK k v)
  | _, [] => True.intro
  | k, none :: v => And.intro
      (fun b hb e => Nat.not_succ_le_self k (e ▸ freesK_ge (k + 1) v b hb))
      (freesK_dist (k + 1) v)
  | k, some _ :: v => freesK_dist (k + 1) v

theorem posL_lt : forall (F : List Nat) (u : Nat), u ∈ F -> posL F u < F.length
  | [], _, h => nomatch h
  | x :: F, u, h => by
    show selN (Nat.beq x u) 0 (posL F u + 1) < F.length + 1
    cases e : Nat.beq x u with
    | true => exact Nat.succ_pos _
    | false =>
      cases mem_cons_cases h with
      | inl eu =>
        rw [eu] at e
        rw [beq_self'] at e
        cases e
      | inr h' => exact Nat.succ_lt_succ (posL_lt F u h')

theorem posL_inj : forall (F : List Nat) (u u' : Nat), u ∈ F -> u' ∈ F -> posL F u = posL F u' -> u = u'
  | [], _, _, h, _, _ => nomatch h
  | x :: F, u, u', h, h', e => by
    have e' : selN (Nat.beq x u) 0 (posL F u + 1) =
        selN (Nat.beq x u') 0 (posL F u' + 1) := e
    cases e1 : Nat.beq x u with
    | true =>
      cases e2 : Nat.beq x u' with
      | true => exact (beq_eq x u e1).symm.trans (beq_eq x u' e2)
      | false =>
        rw [e1, e2] at e'
        exact nomatch e'
    | false =>
      cases e2 : Nat.beq x u' with
      | true =>
        rw [e1, e2] at e'
        exact nomatch e'
      | false =>
        rw [e1, e2] at e'
        have m1 : u ∈ F := by
          cases mem_cons_cases h with
          | inl eu => rw [eu, beq_self'] at e1; cases e1
          | inr hu => exact hu
        have m2 : u' ∈ F := by
          cases mem_cons_cases h' with
          | inl eu => rw [eu, beq_self'] at e2; cases e2
          | inr hu => exact hu
        exact posL_inj F u u' m1 m2 (Nat.succ.inj e')

theorem cons_ext (v : List (Option Bool)) (b : Nat -> Bool) : Cons (extV v b) (get v) := by
  intro w x h
  show optD (get v w) _ = x
  rw [h]
  rfl

theorem ext_free (v : List (Option Bool)) (b : Nat -> Bool) (u : Nat) (h : get v u = none) :
    extV v b u = b (posL (freesK 0 v) u) := by
  show optD (get v u) _ = _
  rw [h]
  rfl

/-- The renamed circuit at b has the value of g at extV v b. -/
theorem eval_ren (v : List (Option Bool)) (b : Nat -> Bool) (g : LC)
    (hg : AllT (fun t => forall u, u ∈ vs t -> get v u = none) g) :
    evC b (renC (posL (freesK 0 v)) g) = evC (extV v b) g := by
  rw [ev_ren]
  exact evC_congr _ _ g (fun D hD t ht u hu => (ext_free v b u (hg D hD t ht u hu)).symm)

end Found.Pnp393

#print axioms Found.Pnp393.beq_self'
#print axioms Found.Pnp393.freesK_len
#print axioms Found.Pnp393.freesK_ge
#print axioms Found.Pnp393.freesK_mem
#print axioms Found.Pnp393.mem_freesK
#print axioms Found.Pnp393.freesK_dist
#print axioms Found.Pnp393.posL_lt
#print axioms Found.Pnp393.posL_inj
#print axioms Found.Pnp393.cons_ext
#print axioms Found.Pnp393.ext_free
#print axioms Found.Pnp393.eval_ren
