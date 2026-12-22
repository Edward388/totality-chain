/-
  lib/acc/AccConvExpand.lean — T46 shared library, P vs NP cell 5' (round 34 of work/PNP_MAG.md, step (b) of the
  conversion Conv in AccNofGoal): a polynomial with natural coefficients over AND terms is a SYM∘AND circuit. Each
  term (a, T) is repeated a times; the number of true repeated terms is the value of the polynomial, the term count is
  the sum of the coefficients, and the fan-in is unchanged. With coefficients reduced modulo M (negative ones replaced by
  their residues) this turns the Beigel–Tarui polynomial read modulo M into the form h (cntT x Ts) used by Conv.
    valN x P       Σ a · [all variables of T true]
    expand P       every term repeated a times
    cnt_expand     cntT x (expand P) = valN x P
    len_expand     (expand P).length = Σ a
    allLen_expand  terms of at most k variables stay at most k
    conv_of_poly   F x = h (valN x P) for all x  ⇒  F x = h (cntT x (expand P)) for all x
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccNofGoal

namespace LibAccConvExpand
open LibAccMagNof

def valN (x : Nat → Bool) : List (Nat × List Nat) → Nat
  | [] => 0
  | (a, T) :: P => valN x P + a * cond (evT x T) 1 0

def rep (T : List Nat) : Nat → List (List Nat)
  | 0 => []
  | a + 1 => T :: rep T a

def expand : List (Nat × List Nat) → List (List Nat)
  | [] => []
  | (a, T) :: P => rep T a ++ expand P

def sumA : List (Nat × List Nat) → Nat
  | [] => 0
  | (a, _) :: P => sumA P + a

def maxT (k : Nat) : List (Nat × List Nat) → Prop
  | [] => True
  | (_, T) :: P => T.length ≤ k ∧ maxT k P

theorem cnt_app (x : Nat → Bool) : ∀ A B : List (List Nat), cntT x (A ++ B) = cntT x A + cntT x B
  | [], B => (Nat.zero_add _).symm
  | T :: A, B => by
    show cntT x (A ++ B) + cond (evT x T) 1 0 = (cntT x A + cond (evT x T) 1 0) + cntT x B
    rw [cnt_app x A B]
    generalize cntT x A = p; generalize cntT x B = q; generalize cond (evT x T) 1 0 = r
    lib_nat

theorem cnt_rep (x : Nat → Bool) (T : List Nat) : ∀ a, cntT x (rep T a) = a * cond (evT x T) 1 0
  | 0 => (Nat.zero_mul _).symm
  | a + 1 => by
    show cntT x (rep T a) + cond (evT x T) 1 0 = (a + 1) * cond (evT x T) 1 0
    rw [cnt_rep x T a]
    generalize cond (evT x T) 1 0 = r
    lib_nat

/-- **Expanding a polynomial gives its value as a term count.** -/
theorem cnt_expand (x : Nat → Bool) : ∀ P, cntT x (expand P) = valN x P
  | [] => rfl
  | (a, T) :: P => by
    show cntT x (rep T a ++ expand P) = valN x P + a * cond (evT x T) 1 0
    rw [cnt_app, cnt_rep, cnt_expand x P, Nat.add_comm]

theorem len_app' : ∀ A B : List (List Nat), (A ++ B).length = A.length + B.length
  | [], B => (Nat.zero_add _).symm
  | _ :: A, B => by
    show (A ++ B).length + 1 = A.length + 1 + B.length
    rw [len_app' A B]
    generalize A.length = p; generalize B.length = q
    lib_nat

theorem len_rep (T : List Nat) : ∀ a, (rep T a).length = a
  | 0 => rfl
  | a + 1 => by show (rep T a).length + 1 = a + 1; rw [len_rep T a]

theorem len_expand : ∀ P, (expand P).length = sumA P
  | [] => rfl
  | (a, T) :: P => by
    show (rep T a ++ expand P).length = sumA P + a
    rw [len_app', len_rep, len_expand P, Nat.add_comm]

theorem allLen_app (k : Nat) : ∀ A B : List (List Nat), AllLen k A → AllLen k B → AllLen k (A ++ B)
  | [], _, _, hB => hB
  | _ :: A, B, hA, hB => ⟨hA.1, allLen_app k A B hA.2 hB⟩

theorem allLen_rep (k : Nat) (T : List Nat) (hT : T.length ≤ k) : ∀ a, AllLen k (rep T a)
  | 0 => trivial
  | a + 1 => ⟨hT, allLen_rep k T hT a⟩

theorem allLen_expand (k : Nat) : ∀ P, maxT k P → AllLen k (expand P)
  | [], _ => trivial
  | (a, T) :: P, h => allLen_app k _ _ (allLen_rep k T h.1 a) (allLen_expand k P h.2)

/-- **Conv from a polynomial.** -/
theorem conv_of_poly (F : (Nat → Bool) → Bool) (h : Nat → Bool) (P : List (Nat × List Nat))
    (hF : ∀ x, F x = h (valN x P)) : ∀ x, F x = h (cntT x (expand P)) :=
  fun x => by rw [cnt_expand]; exact hF x

end LibAccConvExpand

#print axioms LibAccConvExpand.cnt_app
#print axioms LibAccConvExpand.cnt_rep
#print axioms LibAccConvExpand.cnt_expand
#print axioms LibAccConvExpand.len_app'
#print axioms LibAccConvExpand.len_rep
#print axioms LibAccConvExpand.len_expand
#print axioms LibAccConvExpand.allLen_app
#print axioms LibAccConvExpand.allLen_rep
#print axioms LibAccConvExpand.allLen_expand
#print axioms LibAccConvExpand.conv_of_poly
