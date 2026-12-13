/-
  T330 piece 1279. found/Pnp1279 -- consistent value lists for the recomputation (route (a)-2, step
  (viii), part (b), PNP_MAP note 91 progress 33: the recursion compJ of Pnp716 unfolds the predecessor
  tree and is exponential, so the checker instead receives a list w of (node, value) pairs and checks
  that it is consistent (Cons: every entry is off J, its predecessors off J have an entry, and its
  value is F of the values of its predecessors, read from g on J and from w off J). Every entry of a
  consistent list has the recomputed value (cons_sound), so the values a check reads through w are
  the recomputed ones (cons_look); conversely the list of recomputed values on any list of nodes off J
  closed under predecessors off J is consistent (cons_closed)).

  lk, vw, Cons, CovW, mkW, Closed; beq_self, eq_of_beq, lk_mem, cons_sound, cons_look,
  lk_map, mem_mkW, cons_closed.
    * lk, vw, Cons; cons_sound, cons_look, cons_closed.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp755

namespace Found.Pnp1279

open Found.Pnp690 (look look_congr)
open Found.Pnp716 (compJ)
open Found.Pnp755 (compJ_eq)

/-- The first value listed for node i. -/
def lk {α : Type} : List (Prod Nat α) -> Nat -> Option α
  | [], _ => none
  | e :: w, i => match Nat.beq e.1 i with
    | true => some e.2
    | false => lk w i

/-- The value used for node u: g on J, the listed value off J. -/
def vw {α : Type} (d : α) (J : Nat -> Bool) (g : Nat -> α) (w : List (Prod Nat α)) (u : Nat) : α :=
  match J u with
  | true => g u
  | false => match lk w u with
    | some a => a
    | none => d

/-- Every predecessor of i off J has an entry in w. -/
def CovW {α : Type} (pr : Nat -> List Nat) (J : Nat -> Bool) (w : List (Prod Nat α)) (i : Nat) : Prop :=
  forall u, u ∈ pr i -> J u = false -> Exists fun a => lk w u = some a

/-- A consistent list. -/
def Cons {α : Type} (d : α) (pr : Nat -> List Nat) (F : Nat -> List α -> α) (J : Nat -> Bool) (g : Nat -> α)
    (w : List (Prod Nat α)) : Prop :=
  forall e, e ∈ w -> J e.1 = false /\ CovW pr J w e.1 /\ e.2 = F e.1 (look (vw d J g w) (pr e.1))

theorem beq_self : forall n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => beq_self n

theorem eq_of_beq : forall m n : Nat, Nat.beq m n = true -> m = n
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | m + 1, n + 1, h => congrArg Nat.succ (eq_of_beq m n h)

theorem lk_mem {α : Type} : forall (w : List (Prod Nat α)) (i : Nat) (a : α), lk w i = some a -> Prod.mk i a ∈ w
  | [], _, _, h => by cases h
  | e :: w, i, a, h => by
    cases hb : Nat.beq e.1 i with
    | true =>
      have h' : some e.2 = some a := by
        have k : lk (e :: w) i = some e.2 := by show (match Nat.beq e.1 i with | true => some e.2 | false => lk w i) = _; rw [hb]
        rw [<- k]; exact h
      have e1 : e.1 = i := eq_of_beq _ _ hb
      have e2 : e.2 = a := Option.some.inj h'
      have ee : e = Prod.mk i a := by
        cases e with
        | mk x y => rw [<- e1, <- e2]
      rw [ee]; exact List.Mem.head _
    | false =>
      have k : lk (e :: w) i = lk w i := by show (match Nat.beq e.1 i with | true => some e.2 | false => lk w i) = _; rw [hb]
      rw [k] at h
      exact List.Mem.tail _ (lk_mem w i a h)

theorem cons_sound {α : Type} (d : α) (pr : Nat -> List Nat) (F : Nat -> List α -> α) (J : Nat -> Bool) (g : Nat -> α)
    (hpr : forall j i, i ∈ pr j -> i < j) (w : List (Prod Nat α)) (hc : Cons d pr F J g w) :
    forall n i a, i < n -> lk w i = some a -> a = compJ d pr F J g n i
  | 0, i, _, h, _ => absurd h (Nat.not_lt_zero i)
  | n + 1, i, a, hi, hl => by
    have hm := hc (Prod.mk i a) (lk_mem w i a hl)
    have hJ : J i = false := hm.1
    show a = (match J i with | true => g i | false => F i (look (compJ d pr F J g n) (pr i)))
    rw [hJ]
    refine Eq.trans hm.2.2 (congrArg (F i) (look_congr _ _ (pr i) (fun u hu => ?_)))
    have hun : u < n := Nat.lt_of_lt_of_le (hpr i u hu) (Nat.le_of_lt_succ hi)
    cases hn : n with
    | zero => rw [hn] at hun; exact absurd hun (Nat.not_lt_zero u)
    | succ n' =>
      cases hJu : J u with
      | true =>
        show (match J u with | true => g u | false => match lk w u with | some a => a | none => d) =
          (match J u with | true => g u | false => F u (look (compJ d pr F J g n') (pr u)))
        rw [hJu]
      | false =>
        obtain ⟨a', ha'⟩ := hm.2.1 u hu hJu
        have ih := cons_sound d pr F J g hpr w hc n u a' hun ha'
        rw [hn] at ih
        show (match J u with | true => g u | false => match lk w u with | some a => a | none => d) = _
        rw [hJu, ha']
        exact ih

/-- The values a check of node j reads through a consistent list covering j are the recomputed ones. -/
theorem cons_look {α : Type} (d : α) (pr : Nat -> List Nat) (F : Nat -> List α -> α) (J : Nat -> Bool) (g : Nat -> α)
    (hpr : forall j i, i ∈ pr j -> i < j) (w : List (Prod Nat α)) (hc : Cons d pr F J g w) (j : Nat)
    (hcov : CovW pr J w j) (n : Nat) (hn : j <= n) :
    look (vw d J g w) (pr j) = look (compJ d pr F J g n) (pr j) := by
  refine look_congr _ _ (pr j) (fun u hu => ?_)
  have hun : u < n := Nat.lt_of_lt_of_le (hpr j u hu) hn
  cases hn' : n with
  | zero => rw [hn'] at hun; exact absurd hun (Nat.not_lt_zero u)
  | succ n' =>
    cases hJu : J u with
    | true =>
      show (match J u with | true => g u | false => match lk w u with | some a => a | none => d) =
        (match J u with | true => g u | false => F u (look (compJ d pr F J g n') (pr u)))
      rw [hJu]
    | false =>
      obtain ⟨a', ha'⟩ := hcov u hu hJu
      have ih := cons_sound d pr F J g hpr w hc n u a' hun ha'
      rw [hn'] at ih
      show (match J u with | true => g u | false => match lk w u with | some a => a | none => d) = _
      rw [hJu, ha']
      exact ih

/-- The listed recomputed values on a node list. -/
def mkW {α : Type} (d : α) (pr : Nat -> List Nat) (F : Nat -> List α -> α) (J : Nat -> Bool) (g : Nat -> α) :
    List Nat -> List (Prod Nat α)
  | [] => []
  | u :: L => Prod.mk u (compJ d pr F J g (u + 1) u) :: mkW d pr F J g L

/-- Closed under predecessors off J, and off J itself. -/
def Closed (pr : Nat -> List Nat) (J : Nat -> Bool) (L : List Nat) : Prop :=
  forall u, u ∈ L -> J u = false /\ forall x, x ∈ pr u -> J x = false -> x ∈ L

theorem lk_map {α : Type} (d : α) (pr : Nat -> List Nat) (F : Nat -> List α -> α) (J : Nat -> Bool) (g : Nat -> α) :
    forall (L : List Nat) (u : Nat), u ∈ L -> lk (mkW d pr F J g L) u = some (compJ d pr F J g (u + 1) u)
  | [], _, h => nomatch h
  | x :: L, u, h => by
    show (match Nat.beq x u with | true => some (compJ d pr F J g (x + 1) x) | false => lk (mkW d pr F J g L) u) = _
    cases hb : Nat.beq x u with
    | true => rw [eq_of_beq x u hb]
    | false =>
      cases h with
      | head => rw [beq_self] at hb; exact Bool.noConfusion hb
      | tail _ h' => exact lk_map d pr F J g L u h'

theorem mem_mkW {α : Type} (d : α) (pr : Nat -> List Nat) (F : Nat -> List α -> α) (J : Nat -> Bool) (g : Nat -> α) :
    forall (L : List Nat) (e : Prod Nat α), e ∈ mkW d pr F J g L -> e.1 ∈ L /\ e.2 = compJ d pr F J g (e.1 + 1) e.1
  | [], _, h => nomatch h
  | x :: L, e, h => by
    cases h with
    | head => exact And.intro (List.Mem.head _) rfl
    | tail _ h' =>
      have k := mem_mkW d pr F J g L e h'
      exact And.intro (List.Mem.tail _ k.1) k.2

theorem cons_closed {α : Type} (d : α) (pr : Nat -> List Nat) (F : Nat -> List α -> α) (J : Nat -> Bool) (g : Nat -> α)
    (hpr : forall j i, i ∈ pr j -> i < j) (L : List Nat) (hL : Closed pr J L) : Cons d pr F J g (mkW d pr F J g L) := by
  intro e he
  have k := mem_mkW d pr F J g L e he
  have hcl := hL e.1 k.1
  refine ⟨hcl.1, fun u hu hJu => ⟨_, lk_map d pr F J g L u (hcl.2 u hu hJu)⟩, ?_⟩
  rw [k.2]
  show (match J e.1 with | true => g e.1 | false => F e.1 (look (compJ d pr F J g e.1) (pr e.1))) = _
  rw [hcl.1]
  refine congrArg (F e.1) (look_congr _ _ (pr e.1) (fun u hu => ?_))
  have hu' : u < e.1 := hpr e.1 u hu
  cases hJu : J u with
  | true =>
    cases he1 : e.1 with
    | zero => rw [he1] at hu'; exact absurd hu' (Nat.not_lt_zero u)
    | succ n' =>
      show (match J u with | true => g u | false => F u (look (compJ d pr F J g n') (pr u))) =
        (match J u with | true => g u | false => match lk (mkW d pr F J g L) u with | some a => a | none => d)
      rw [hJu]
  | false =>
    show compJ d pr F J g e.1 u = (match J u with | true => g u | false => match lk (mkW d pr F J g L) u with | some a => a | none => d)
    rw [hJu, lk_map d pr F J g L u (hcl.2 u hu hJu)]
    exact compJ_eq d pr F J g hpr e.1 (u + 1) u hu' (Nat.lt_succ_self u)

end Found.Pnp1279

#print axioms Found.Pnp1279.beq_self
#print axioms Found.Pnp1279.eq_of_beq
#print axioms Found.Pnp1279.lk_mem
#print axioms Found.Pnp1279.cons_sound
#print axioms Found.Pnp1279.cons_look
#print axioms Found.Pnp1279.lk_map
#print axioms Found.Pnp1279.mem_mkW
#print axioms Found.Pnp1279.cons_closed
