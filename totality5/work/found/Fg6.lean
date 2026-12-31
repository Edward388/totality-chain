/-
  T185 (Fagin: NP = ESO), part 6. found/Fg6 — tuples of variables (lists of
  variable indices) under an order relation symbol ℓ: equality, all-least,
  all-greatest, lexicographic comparison and lexicographic successor; all
  first-order definable.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Fg5

namespace Found

namespace Fg

open Gt

variable (ℓ : Nat)

def ltR (A : FStr) (x y : Nat) : Prop := A.rel ℓ [x, y] = true

/-- x is least -/
def IsMin (A : FStr) (x : Nat) : Prop := ∀ y, y < A.n → ¬ ltR ℓ A y x
/-- x is greatest -/
def IsMax (A : FStr) (x : Nat) : Prop := ∀ y, y < A.n → ¬ ltR ℓ A x y
/-- y is the immediate successor of x -/
def Succ1 (A : FStr) (x y : Nat) : Prop := ltR ℓ A x y ∧ ∀ z, z < A.n → ¬ (ltR ℓ A x z ∧ ltR ℓ A z y)

def TupEq (A : FStr) (v : Nat → Nat) : List Nat → List Nat → Prop
  | [], [] => True
  | a :: as, b :: bs => v a = v b ∧ TupEq A v as bs
  | [], _ :: _ => False
  | _ :: _, [] => False

def AllMin (A : FStr) (v : Nat → Nat) : List Nat → Prop
  | [] => True
  | a :: as => IsMin ℓ A (v a) ∧ AllMin A v as

def AllMax (A : FStr) (v : Nat → Nat) : List Nat → Prop
  | [] => True
  | a :: as => IsMax ℓ A (v a) ∧ AllMax A v as

def LexLt (A : FStr) (v : Nat → Nat) : List Nat → List Nat → Prop
  | [], [] => False
  | a :: as, b :: bs => ltR ℓ A (v a) (v b) ∨ (v a = v b ∧ LexLt A v as bs)
  | [], _ :: _ => False
  | _ :: _, [] => False

def TupSucc (A : FStr) (v : Nat → Nat) : List Nat → List Nat → Prop
  | [], [] => False
  | a :: as, b :: bs => (v a = v b ∧ TupSucc A v as bs) ∨
      (Succ1 ℓ A (v a) (v b) ∧ AllMax ℓ A v as ∧ AllMin ℓ A v bs)
  | [], _ :: _ => False
  | _ :: _, [] => False

theorem defF_isMin (a : Nat) : DefF (fun A v => IsMin ℓ A (v a)) :=
  defF_all (defF_neg (defF_rel ℓ [0, a + 1]))

theorem defF_isMax (a : Nat) : DefF (fun A v => IsMax ℓ A (v a)) :=
  defF_all (defF_neg (defF_rel ℓ [a + 1, 0]))

theorem defF_succ1 (a b : Nat) : DefF (fun A v => Succ1 ℓ A (v a) (v b)) :=
  defF_and (defF_rel ℓ [a, b]) (defF_all (defF_neg (defF_and (defF_rel ℓ [a + 1, 0]) (defF_rel ℓ [0, b + 1]))))

theorem defF_tupEq : (as bs : List Nat) → DefF (fun A v => TupEq A v as bs)
  | [], [] => defF_true
  | a :: as, b :: bs => defF_and (defF_eq a b) (defF_tupEq as bs)
  | [], _ :: _ => defF_false
  | _ :: _, [] => defF_false

theorem defF_allMin : (as : List Nat) → DefF (fun A v => AllMin ℓ A v as)
  | [] => defF_true
  | a :: as => defF_and (defF_isMin ℓ a) (defF_allMin as)

theorem defF_allMax : (as : List Nat) → DefF (fun A v => AllMax ℓ A v as)
  | [] => defF_true
  | a :: as => defF_and (defF_isMax ℓ a) (defF_allMax as)

theorem defF_lexLt : (as bs : List Nat) → DefF (fun A v => LexLt ℓ A v as bs)
  | [], [] => defF_false
  | a :: as, b :: bs => defF_or (defF_rel ℓ [a, b]) (defF_and (defF_eq a b) (defF_lexLt as bs))
  | [], _ :: _ => defF_false
  | _ :: _, [] => defF_false

theorem defF_tupSucc : (as bs : List Nat) → DefF (fun A v => TupSucc ℓ A v as bs)
  | [], [] => defF_false
  | a :: as, b :: bs => defF_or (defF_and (defF_eq a b) (defF_tupSucc as bs))
      (defF_and (defF_succ1 ℓ a b) (defF_and (defF_allMax ℓ as) (defF_allMin ℓ bs)))
  | [], _ :: _ => defF_false
  | _ :: _, [] => defF_false

end Fg

end Found

#print axioms Found.Fg.defF_lexLt
#print axioms Found.Fg.defF_tupSucc
#print axioms Found.Fg.defF_isMin
#print axioms Found.Fg.defF_isMax
#print axioms Found.Fg.defF_succ1
#print axioms Found.Fg.defF_tupEq
#print axioms Found.Fg.defF_allMin
#print axioms Found.Fg.defF_allMax
