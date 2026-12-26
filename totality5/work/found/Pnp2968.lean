/-
  T330 piece 2968. found/Pnp2968 -- cell 3, step C3-7 (s3, TL1): a small typed language TL for the front program.
  Types are nat, bool, lists and pairs; a context is a list of types, variables are de Bruijn indices (Var) and an
  environment is a list of values of the context types (Env). Terms (Tm) are variables, zero and successor, true and
  false, a test (ite), nil and cons, pairs and projections, let, a case on nat (natcase) and on lists (listcase), and
  structural recursion on nat (natrec: the step gets the result of the smaller argument and that argument) and on lists
  (listrec: the step gets the result on the tail, the head and the tail). The meaning den t rho is a Lean value of the
  type. Values and environments get VL codes (vc, envCode): nat in unary, bool as nil or cons nil nil, lists and pairs by
  cons.
    * Ty, Ty.D, Var, Env, Env.get, Tm, nrec, lrec, den, vc, envCode.
  CIC dependence: none.
-/
import found.Pnp2963
namespace Found.Pnp2968
set_option autoImplicit false
open Found.Pnp2963 (V)

inductive Ty where
  | nat : Ty
  | bool : Ty
  | list : Ty -> Ty
  | prod : Ty -> Ty -> Ty

def Ty.D : Ty -> Type
  | .nat => Nat
  | .bool => Bool
  | .list t => List (Ty.D t)
  | .prod a b => Ty.D a × Ty.D b

inductive Var : List Ty -> Ty -> Type where
  | z {G : List Ty} {t : Ty} : Var (t :: G) t
  | s {G : List Ty} {t u : Ty} : Var G t -> Var (u :: G) t

inductive Env : List Ty -> Type where
  | nil : Env []
  | cons {G : List Ty} {t : Ty} : Ty.D t -> Env G -> Env (t :: G)

def Env.get : {G : List Ty} -> {t : Ty} -> Env G -> Var G t -> Ty.D t
  | _, _, .cons a _, .z => a
  | _, _, .cons _ r, .s v => Env.get r v

inductive Tm : List Ty -> Ty -> Type where
  | var {G : List Ty} {t : Ty} : Var G t -> Tm G t
  | zero {G : List Ty} : Tm G .nat
  | succ {G : List Ty} : Tm G .nat -> Tm G .nat
  | tt {G : List Ty} : Tm G .bool
  | ff {G : List Ty} : Tm G .bool
  | ite {G : List Ty} {t : Ty} : Tm G .bool -> Tm G t -> Tm G t -> Tm G t
  | nil {G : List Ty} {t : Ty} : Tm G (.list t)
  | cons {G : List Ty} {t : Ty} : Tm G t -> Tm G (.list t) -> Tm G (.list t)
  | pair {G : List Ty} {a b : Ty} : Tm G a -> Tm G b -> Tm G (.prod a b)
  | fst {G : List Ty} {a b : Ty} : Tm G (.prod a b) -> Tm G a
  | snd {G : List Ty} {a b : Ty} : Tm G (.prod a b) -> Tm G b
  | lett {G : List Ty} {a t : Ty} : Tm G a -> Tm (a :: G) t -> Tm G t
  | natcase {G : List Ty} {t : Ty} : Tm G .nat -> Tm G t -> Tm (.nat :: G) t -> Tm G t
  | listcase {G : List Ty} {a t : Ty} : Tm G (.list a) -> Tm G t -> Tm (a :: .list a :: G) t -> Tm G t
  | natrec {G : List Ty} {t : Ty} : Tm G .nat -> Tm G t -> Tm (t :: .nat :: G) t -> Tm G t
  | listrec {G : List Ty} {a t : Ty} : Tm G (.list a) -> Tm G t -> Tm (t :: a :: .list a :: G) t -> Tm G t

/-- recursion on nat: the step gets the smaller argument and its result. -/
def nrec {A : Type} (z : A) (f : Nat -> A -> A) : Nat -> A
  | 0 => z
  | i + 1 => f i (nrec z f i)

/-- recursion on lists: the step gets the head, the tail and the result on the tail. -/
def lrec {A B : Type} (z : A) (f : B -> List B -> A -> A) : List B -> A
  | [] => z
  | b :: l => f b l (lrec z f l)

def ncase {A : Type} (z : A) (f : Nat -> A) : Nat -> A
  | 0 => z
  | i + 1 => f i

def lcase {A B : Type} (z : A) (f : B -> List B -> A) : List B -> A
  | [] => z
  | b :: l => f b l

def bite {A : Type} (x y : A) : Bool -> A
  | true => x
  | false => y

/-- the meaning of a term in an environment. -/
def den : {G : List Ty} -> {t : Ty} -> Tm G t -> Env G -> Ty.D t
  | _, _, .var v, r => r.get v
  | _, _, .zero, _ => (0 : Nat)
  | _, _, .succ n, r => Nat.succ (den n r)
  | _, _, .tt, _ => true
  | _, _, .ff, _ => false
  | _, _, .ite c x y, r => bite (den x r) (den y r) (den c r)
  | _, _, .nil, _ => ([] : List _)
  | _, _, .cons a l, r => (den a r) :: (den l r)
  | _, _, .pair a b, r => (den a r, den b r)
  | _, _, .fst p, r => (den p r).1
  | _, _, .snd p, r => (den p r).2
  | _, _, .lett a b, r => den b (.cons (den a r) r)
  | _, _, .natcase n z s, r => ncase (den z r) (fun i => den s (.cons i r)) (den n r)
  | _, _, .listcase l z s, r => lcase (den z r) (fun a tl => den s (.cons a (.cons tl r))) (den l r)
  | _, _, .natrec n z s, r => nrec (den z r) (fun i acc => den s (.cons acc (.cons i r))) (den n r)
  | _, _, .listrec l z s, r => lrec (den z r) (fun a tl acc => den s (.cons acc (.cons a (.cons tl r)))) (den l r)

def vcN : Nat -> V
  | 0 => .nil
  | i + 1 => .cons .nil (vcN i)

def vcB : Bool -> V
  | false => .nil
  | true => .cons .nil .nil

def vcL {A : Type} (f : A -> V) : List A -> V
  | [] => .nil
  | a :: l => .cons (f a) (vcL f l)

/-- the VL code of a value. -/
def vc : (t : Ty) -> Ty.D t -> V
  | .nat, i => vcN i
  | .bool, b => vcB b
  | .list t, l => vcL (vc t) l
  | .prod a b, p => .cons (vc a p.1) (vc b p.2)

def envCode : {G : List Ty} -> Env G -> V
  | _, .nil => .nil
  | _, .cons (t := t) a r => .cons (vc t a) (envCode r)



theorem den_nat_test : den (G := []) (.natrec (.succ (.succ .zero)) (.succ .zero) (.succ (.var .z))) .nil = (3 : Nat) := rfl

theorem vc_test : vc (.list .nat) [(1 : Nat)] = .cons (.cons .nil .nil) .nil := rfl

end Found.Pnp2968

#print axioms Found.Pnp2968.den_nat_test
#print axioms Found.Pnp2968.vc_test
