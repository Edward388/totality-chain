/-
  hodge/Fermat8.lean — T41 cycle 25: the Hodge characters of X_8^n, every n.

  Lean 4 core plus hodge/Fermat6 (extract_lin) and hodge/FermatFull. For m = 8 the rows of the
  Hodge system come in opposite pairs (t = 1, 7 and t = 3, 5): rank 2. The two equations, with
  #v the number of exponents equal to v, are
      6#1 + 4#2 + 2#3 = 2#5 + 4#6 + 6#7          (row t = 1)
      2#1 + 6#3 + 4#6 = 4#2 + 6#5 + 2#7          (row t = 3)
  and every Hodge character of X_8^n satisfies both (hodge8_rel1, hodge8_rel2); the symmetric
  (paired) counts satisfy them trivially, the standard characters span the rest (NUMERIC_HODGE:
  EXC = 0 for m = 8, n = 2).
-/
import hodge.Fermat6

namespace Fermat8
open FTAChain FrobChain FermatPrime FermatFull Fermat6

def u1 (c : Nat) : Nat := match c with
  | 4 => 2 | 5 => 4 | 6 => 6 | _ => 0
def v1 (c : Nat) : Nat := match c with
  | 0 => 6 | 1 => 4 | 2 => 2 | _ => 0
def u2 (c : Nat) : Nat := match c with
  | 1 => 4 | 4 => 6 | 6 => 2 | _ => 0
def v2 (c : Nat) : Nat := match c with
  | 0 => 2 | 2 => 6 | 5 => 4 | _ => 0

def certL (l : List Int) (u v : Nat → Nat) : Bool :=
  allBelow (fun c =>
    Nat.beq (S1 (units 8) (fun t => pos (nthD l (t - 1))) (fun t => negp (nthD l (t - 1))) (qf 8) (rf 8) c + u c)
      (S1 (units 8) (fun t => pos (nthD l (t - 1))) (fun t => negp (nthD l (t - 1))) (rf 8) (qf 8) c + v c)) 7

theorem cert8_1 : certL [-1, 0, 0, 0, 0, 0, 0] u1 v1 = true := rfl
theorem cert8_2 : certL [0, 0, -1, 0, 0, 0, 0] u2 v2 = true := rfl

theorem hx8 (a : List Nat) (hin : AllIn 7 a) (h : HodgeList 8 a) :
    ∀ t, t ∈ units 8 → dot 7 (qf 8 t) (fun c => cnt (c + 1) a) = dot 7 (rf 8 t) (fun c => cnt (c + 1) a) := by
  intro t ht
  have e := h t ht
  rw [regroup 7 _ a hin, regroup 7 _ a hin] at e
  unfold dot
  rw [sum_ext _ _ _ (fun c _ => nmul_comm (qf 8 t c) (cnt (c + 1) a)),
    sum_ext _ _ _ (fun c _ => nmul_comm (rf 8 t c) (cnt (c + 1) a))]
  exact e

/-- Row t = 1: 2#5 + 4#6 + 6#7 = 6#1 + 4#2 + 2#3 (as u₁·x = v₁·x). -/
theorem hodge8_rel1 (a : List Nat) (hin : AllIn 7 a) (h : HodgeList 8 a) :
    dot 7 u1 (fun c => cnt (c + 1) a) = dot 7 v1 (fun c => cnt (c + 1) a) :=
  extract_lin 7 _ _ u1 v1 _ (fun c hc => beq_eq (all_range _ 7 cert8_1 c hc))
    (combine1 7 (qf 8) (rf 8) _ _ _ (units 8) (hx8 a hin h))

/-- Row t = 3: 4#2 + 6#5 + 2#7 = 2#1 + 6#3 + 4#6 (as u₂·x = v₂·x). -/
theorem hodge8_rel2 (a : List Nat) (hin : AllIn 7 a) (h : HodgeList 8 a) :
    dot 7 u2 (fun c => cnt (c + 1) a) = dot 7 v2 (fun c => cnt (c + 1) a) :=
  extract_lin 7 _ _ u2 v2 _ (fun c hc => beq_eq (all_range _ 7 cert8_2 c hc))
    (combine1 7 (qf 8) (rf 8) _ _ _ (units 8) (hx8 a hin h))

end Fermat8

#print axioms Fermat8.cert8_1
#print axioms Fermat8.cert8_2
#print axioms Fermat8.hx8
#print axioms Fermat8.hodge8_rel1
#print axioms Fermat8.hodge8_rel2
