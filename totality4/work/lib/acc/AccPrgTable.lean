/-
  lib/acc/AccPrgTable.lean — T46 shared library, P vs NP cell 4 (A3-EW), PRG counting side: every Boolean function of
  a bits is a lookup in its truth table of 2^a bits. In the Nisan–Wigderson reconstruction each other output bit,
  with the bits outside the current design set fixed, depends on fewer than k bits of the current set (AccNWDesign),
  so it is stored as such a table of size 2^(k−1); this is the size term m·2^a of the predictor circuit.
    tbl, look                   the truth table (first-bit split, like cube) and the lookup
    len_tbl                     |tbl g a| = 2^a
    tk_app, dp_app              tk |A| (A ++ B) = A, dp |A| (A ++ B) = B
    look_tbl                    |x| = a ⇒ look a (tbl g a) x = g x
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccNWDesign

namespace LibAccPrgTable
open LibAccPrgHybStr

def tbl (g : List Bool → Bool) : Nat → List Bool
  | 0 => [g []]
  | a + 1 => tbl (fun x => g (false :: x)) a ++ tbl (fun x => g (true :: x)) a

def hd' : List Bool → Bool
  | [] => false
  | b :: _ => b

def look : Nat → List Bool → List Bool → Bool
  | 0, T, _ => hd' T
  | _ + 1, _, [] => false
  | a + 1, T, false :: x => look a (tk (2 ^ a) T) x
  | a + 1, T, true :: x => look a (dp (2 ^ a) T) x

theorem len_app' : ∀ (A B : List Bool), (A ++ B).length = A.length + B.length
  | [], B => (Nat.zero_add _).symm
  | _ :: A, B => by
    show (A ++ B).length + 1 = A.length + 1 + B.length
    rw [len_app' A B, Nat.add_right_comm]

theorem len_tbl (g : List Bool → Bool) : ∀ a, (tbl g a).length = 2 ^ a
  | 0 => rfl
  | a + 1 => by
    show (tbl (fun x => g (false :: x)) a ++ tbl (fun x => g (true :: x)) a).length = 2 ^ a * 2
    rw [len_app', len_tbl _ a, len_tbl _ a, Nat.mul_two]

theorem tk_app : ∀ (A B : List Bool), tk A.length (A ++ B) = A
  | [], _ => rfl
  | b :: A, B => congrArg (b :: ·) (tk_app A B)

theorem dp_app : ∀ (A B : List Bool), dp A.length (A ++ B) = B
  | [], _ => rfl
  | _ :: A, B => dp_app A B

/-- **Lookup in the truth table computes the function.** -/
theorem look_tbl : ∀ (a : Nat) (g : List Bool → Bool) (x : List Bool), x.length = a → look a (tbl g a) x = g x
  | 0, g, [], _ => rfl
  | 0, _, _ :: _, h => Nat.noConfusion h
  | _ + 1, _, [], h => Nat.noConfusion h
  | a + 1, g, false :: x, h => by
    show look a (tk (2 ^ a) (tbl (fun x => g (false :: x)) a ++ tbl (fun x => g (true :: x)) a)) x = g (false :: x)
    have e := tk_app (tbl (fun x => g (false :: x)) a) (tbl (fun x => g (true :: x)) a)
    rw [len_tbl] at e
    rw [e]
    exact look_tbl a (fun x => g (false :: x)) x (Nat.succ.inj h)
  | a + 1, g, true :: x, h => by
    show look a (dp (2 ^ a) (tbl (fun x => g (false :: x)) a ++ tbl (fun x => g (true :: x)) a)) x = g (true :: x)
    have e := dp_app (tbl (fun x => g (false :: x)) a) (tbl (fun x => g (true :: x)) a)
    rw [len_tbl] at e
    rw [e]
    exact look_tbl a (fun x => g (true :: x)) x (Nat.succ.inj h)

end LibAccPrgTable

#print axioms LibAccPrgTable.len_app'
#print axioms LibAccPrgTable.len_tbl
#print axioms LibAccPrgTable.tk_app
#print axioms LibAccPrgTable.dp_app
#print axioms LibAccPrgTable.look_tbl
