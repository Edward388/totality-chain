/-
  T330 piece 338. found/Pnp338 -- restrictions of unbounded fan-in formulas (route W, algorithmic
  side: first piece toward satisfiability of bounded-depth circuits beyond CNF).

  The formulas are those of Pnp132 (literals, unbounded fan-in disjunctions and conjunctions).
  A restriction rho sends each variable to a value or to none. Restricting a formula replaces a
  literal on a fixed variable by the constant it takes (true = the empty conjunction, false = the
  empty disjunction) and keeps the rest (restr). Proved:
    * ev_restr: the restricted formula under a evaluates as the formula under rho filled in by a;
    * lv_restr: restriction does not increase the number of literal leaves;
    * ev_congr: the value depends only on the variables that occur (vars);
    * restr_none: the empty restriction changes nothing in value.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp132

namespace Found.Pnp338

open Found.Pnp132 (Fm ev evOr evAnd litv)

/-- The constants as formulas. -/
def fT : Fm := .andL []
def fF : Fm := .orL []

/-- The constant formula of a Boolean value. -/
def cst : Bool -> Fm
  | true => fT
  | false => fF

/-- The literal (v, b) under the value c of v. -/
def litAt (c : Bool) : Bool -> Bool
  | true => c
  | false => !c

/-- Fill a restriction with a total assignment. -/
def fill (rho : Nat -> Option Bool) (a : Nat -> Bool) : Nat -> Bool :=
  fun v => match rho v with
    | some c => c
    | none => a v

/-- Restrict a literal. -/
def restrLit (rho : Nat -> Option Bool) (v : Nat) (b : Bool) : Fm :=
  match rho v with
  | some c => cst (litAt c b)
  | none => .lit v b

mutual
/-- Restrict a formula. -/
def restr (rho : Nat -> Option Bool) : Fm -> Fm
  | .lit v b => restrLit rho v b
  | .orL l => .orL (restrL rho l)
  | .andL l => .andL (restrL rho l)
def restrL (rho : Nat -> Option Bool) : List Fm -> List Fm
  | [] => []
  | f :: l => restr rho f :: restrL rho l
end

mutual
/-- The number of literal leaves. -/
def lv : Fm -> Nat
  | .lit _ _ => 1
  | .orL l => lvL l
  | .andL l => lvL l
def lvL : List Fm -> Nat
  | [] => 0
  | f :: l => lv f + lvL l
end

mutual
/-- The variables that occur. -/
def vars : Fm -> List Nat
  | .lit v _ => [v]
  | .orL l => varsL l
  | .andL l => varsL l
def varsL : List Fm -> List Nat
  | [] => []
  | f :: l => vars f ++ varsL l
end

theorem ev_cst (a : Nat -> Bool) : forall c : Bool, ev a (cst c) = c
  | true => rfl
  | false => rfl

theorem litv_litAt (a : Nat -> Bool) (v : Nat) (c : Bool) (h : a v = c) :
    forall b : Bool, litv a v b = litAt c b
  | true => h
  | false => congrArg (fun x => !x) h

theorem ev_restrLit (rho : Nat -> Option Bool) (a : Nat -> Bool) (v : Nat) (b : Bool) :
    ev a (restrLit rho v b) = litv (fill rho a) v b := by
  unfold restrLit
  cases e : rho v with
  | some c =>
    show ev a (cst (litAt c b)) = litv (fill rho a) v b
    rw [ev_cst]
    exact (litv_litAt (fill rho a) v c (by show (match rho v with | some c => c | none => a v) = c; rw [e]) b).symm
  | none =>
    show litv a v b = litv (fill rho a) v b
    have h : fill rho a v = a v := by show (match rho v with | some c => c | none => a v) = a v; rw [e]
    cases b with
    | true => exact h.symm
    | false => exact (congrArg (fun x => !x) h).symm

mutual
theorem ev_restr (rho : Nat -> Option Bool) (a : Nat -> Bool) :
    forall f : Fm, ev a (restr rho f) = ev (fill rho a) f
  | .lit v b => ev_restrLit rho a v b
  | .orL l => evOr_restr rho a l
  | .andL l => evAnd_restr rho a l
theorem evOr_restr (rho : Nat -> Option Bool) (a : Nat -> Bool) :
    forall l : List Fm, evOr a (restrL rho l) = evOr (fill rho a) l
  | [] => rfl
  | f :: l => by
    show (ev a (restr rho f) || evOr a (restrL rho l)) = (ev (fill rho a) f || evOr (fill rho a) l)
    rw [ev_restr rho a f, evOr_restr rho a l]
theorem evAnd_restr (rho : Nat -> Option Bool) (a : Nat -> Bool) :
    forall l : List Fm, evAnd a (restrL rho l) = evAnd (fill rho a) l
  | [] => rfl
  | f :: l => by
    show (ev a (restr rho f) && evAnd a (restrL rho l)) = (ev (fill rho a) f && evAnd (fill rho a) l)
    rw [ev_restr rho a f, evAnd_restr rho a l]
end

theorem lv_cst : forall c : Bool, lv (cst c) = 0
  | true => rfl
  | false => rfl

theorem lv_restrLit (rho : Nat -> Option Bool) (v : Nat) (b : Bool) : lv (restrLit rho v b) <= 1 := by
  unfold restrLit
  cases rho v with
  | some c => show lv (cst (litAt c b)) <= 1; rw [lv_cst]; exact Nat.zero_le 1
  | none => exact Nat.le_refl 1

mutual
theorem lv_restr (rho : Nat -> Option Bool) : forall f : Fm, lv (restr rho f) <= lv f
  | .lit v b => lv_restrLit rho v b
  | .orL l => lvL_restr rho l
  | .andL l => lvL_restr rho l
theorem lvL_restr (rho : Nat -> Option Bool) : forall l : List Fm, lvL (restrL rho l) <= lvL l
  | [] => Nat.le_refl 0
  | f :: l => Nat.add_le_add (lv_restr rho f) (lvL_restr rho l)
end

theorem mem_app_l {A : Type} (x : A) : forall (l m : List A), x ∈ l -> x ∈ l ++ m
  | [], _, h => nomatch h
  | _ :: _, _, .head _ => .head _
  | _ :: l, m, .tail _ h => .tail _ (mem_app_l x l m h)

theorem mem_app_r {A : Type} (x : A) : forall (l m : List A), x ∈ m -> x ∈ l ++ m
  | [], _, h => h
  | _ :: l, m, h => .tail _ (mem_app_r x l m h)

mutual
theorem ev_congr (a b : Nat -> Bool) : forall f : Fm, (forall v, v ∈ vars f -> a v = b v) -> ev a f = ev b f
  | .lit v s, h =>
    (litv_litAt a v (a v) rfl s).trans ((congrArg (fun c => litAt c s) (h v (.head _))).trans
      (litv_litAt b v (b v) rfl s).symm)
  | .orL l, h => evOr_congr a b l h
  | .andL l, h => evAnd_congr a b l h
theorem evOr_congr (a b : Nat -> Bool) : forall l : List Fm, (forall v, v ∈ varsL l -> a v = b v) -> evOr a l = evOr b l
  | [], _ => rfl
  | f :: l, h => by
    show (ev a f || evOr a l) = (ev b f || evOr b l)
    rw [ev_congr a b f (fun v hv => h v (mem_app_l v (vars f) (varsL l) hv)),
      evOr_congr a b l (fun v hv => h v (mem_app_r v (vars f) (varsL l) hv))]
theorem evAnd_congr (a b : Nat -> Bool) : forall l : List Fm, (forall v, v ∈ varsL l -> a v = b v) -> evAnd a l = evAnd b l
  | [], _ => rfl
  | f :: l, h => by
    show (ev a f && evAnd a l) = (ev b f && evAnd b l)
    rw [ev_congr a b f (fun v hv => h v (mem_app_l v (vars f) (varsL l) hv)),
      evAnd_congr a b l (fun v hv => h v (mem_app_r v (vars f) (varsL l) hv))]
end

/-- The empty restriction. -/
def noneR : Nat -> Option Bool := fun _ => none

theorem restr_none (a : Nat -> Bool) (f : Fm) : ev a (restr noneR f) = ev a f :=
  (ev_restr noneR a f).trans (ev_congr (fill noneR a) a f (fun _ _ => rfl))

end Found.Pnp338

#print axioms Found.Pnp338.ev_cst
#print axioms Found.Pnp338.litv_litAt
#print axioms Found.Pnp338.ev_restrLit
#print axioms Found.Pnp338.ev_restr
#print axioms Found.Pnp338.lv_cst
#print axioms Found.Pnp338.lv_restrLit
#print axioms Found.Pnp338.lv_restr
#print axioms Found.Pnp338.mem_app_l
#print axioms Found.Pnp338.mem_app_r
#print axioms Found.Pnp338.ev_congr
#print axioms Found.Pnp338.restr_none
#print axioms Found.Pnp338.evOr_restr
#print axioms Found.Pnp338.evAnd_restr
#print axioms Found.Pnp338.lvL_restr
#print axioms Found.Pnp338.evOr_congr
#print axioms Found.Pnp338.evAnd_congr
