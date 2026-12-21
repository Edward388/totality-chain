/-
  T330 piece 2225. found/Pnp2225 -- arithmetization of clauses over a commutative ring (gap reduction,
  window 5 side: the tableau CNF as polynomial conditions, to meet window 4's low-degree tests).

  embB K b is one or zero. litR K b x is the falseness term of a literal of sign b at the value x:
  one - x for a positive literal, x for a negative one; at a Boolean value it is embB of the literal
  being false (lit_emb). clR K a c is the product of the falseness terms of the literals of c (one for
  the empty clause); at a Boolean assignment it is embB of the clause being false (clR_emb). So a
  satisfied clause has value zero and a falsified one has value one (clR_sat, clR_unsat): each clause is
  a polynomial of degree at most its length in its variables, zero on exactly the satisfying Boolean
  points. cnfR lists the clause values; a satisfying assignment makes them all zero (cnfR_sat).
    * embB, litR, neg_zero, lit_emb, emb_mul, clR, clR_emb, clR_sat, clR_unsat, AllZ, cnfR_sat.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2224
import DetChain

namespace Found.Pnp2225

set_option autoImplicit false

open DetChain
open Found.Pnp8 (pol clv cnfv)

variable {R : Type} (K : CRing R)

def embB : Bool -> R
  | true => K.one
  | false => K.zero

/-- The falseness term of a literal of sign b at the value x. -/
def litR : Bool -> R -> R
  | true, x => K.add K.one (K.neg x)
  | false, x => x

theorem neg_zero : K.neg K.zero = K.zero :=
  (K.zero_add (K.neg K.zero)).symm.trans (K.add_neg K.zero)

theorem lit_emb : forall b v : Bool, litR K b (embB K v) = embB K (!(pol b v))
  | true, true => K.add_neg K.one
  | true, false => by
    show K.add K.one (K.neg K.zero) = K.one
    rw [neg_zero K]
    exact add_zero' K K.one
  | false, true => rfl
  | false, false => rfl

theorem emb_mul : forall x y : Bool, K.mul (embB K x) (embB K y) = embB K (x && y)
  | true, true => K.one_mul K.one
  | true, false => K.one_mul K.zero
  | false, true => zero_mul' K K.one
  | false, false => zero_mul' K K.zero

/-- The product of the falseness terms of the literals of the clause. -/
def clR {α : Type} (a : α -> R) : List (Bool × α) -> R
  | [] => K.one
  | l :: c => K.mul (litR K l.1 (a l.2)) (clR a c)

theorem not_or' (x y : Bool) : (!(x || y)) = ((!x) && (!y)) := by
  cases x <;> cases y <;> rfl

theorem clR_emb {α : Type} (s : α -> Bool) : forall c : List (Bool × α),
    clR K (fun v => embB K (s v)) c = embB K (!(clv s c))
  | [] => rfl
  | l :: c => by
    show K.mul (litR K l.1 (embB K (s l.2))) (clR K (fun v => embB K (s v)) c) = embB K (!(pol l.1 (s l.2) || clv s c))
    rw [lit_emb K, clR_emb s c, emb_mul K, not_or']

theorem clR_sat {α : Type} (s : α -> Bool) (c : List (Bool × α)) (h : clv s c = true) :
    clR K (fun v => embB K (s v)) c = K.zero := by
  rw [clR_emb K s c, h]
  rfl

theorem clR_unsat {α : Type} (s : α -> Bool) (c : List (Bool × α)) (h : clv s c = false) :
    clR K (fun v => embB K (s v)) c = K.one := by
  rw [clR_emb K s c, h]
  rfl

/-- Every listed value is zero. -/
def AllZ : List R -> Prop
  | [] => True
  | x :: xs => x = K.zero /\ AllZ xs

theorem and_l (a b : Bool) (h : (a && b) = true) : a = true :=
  match a, b, h with
  | true, _, _ => rfl

theorem and_r (a b : Bool) (h : (a && b) = true) : b = true :=
  match a, b, h with
  | true, true, _ => rfl

theorem cnfR_sat {α : Type} (s : α -> Bool) : forall F : List (List (Bool × α)), cnfv s F = true ->
    AllZ K (F.map (fun c => clR K (fun v => embB K (s v)) c))
  | [], _ => True.intro
  | c :: F, h => And.intro (clR_sat K s c (and_l _ _ h)) (cnfR_sat s F (and_r _ _ h))

end Found.Pnp2225

#print axioms Found.Pnp2225.embB
#print axioms Found.Pnp2225.litR
#print axioms Found.Pnp2225.neg_zero
#print axioms Found.Pnp2225.lit_emb
#print axioms Found.Pnp2225.emb_mul
#print axioms Found.Pnp2225.clR
#print axioms Found.Pnp2225.not_or'
#print axioms Found.Pnp2225.clR_emb
#print axioms Found.Pnp2225.clR_sat
#print axioms Found.Pnp2225.clR_unsat
#print axioms Found.Pnp2225.AllZ
#print axioms Found.Pnp2225.and_l
#print axioms Found.Pnp2225.and_r
#print axioms Found.Pnp2225.cnfR_sat
