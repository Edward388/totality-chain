/-
  lib/acc/AccRowCeil.lean — T46 shared library, P vs NP cell 5' (round 43, wall W19): the row form of the rank ceiling.
  For a split of the variables (inB: block side, the rest: outside) and any SYM∘AND circuit h(#true terms of Ts), the
  value at mix y z depends on the outside part z only through the key (outside part of each term true at z?) — a
  list of |Ts| bits (key_cnt). So any list of pairwise different subfunctions (AccNechCeil.Sub) has at most 2^|Ts|
  entries (row_ceil): |Ts| ≥ log₂(#rows). With #rows ≤ 2^(outside variables) this bound can never exceed the number
  of variables — the measured ceiling W19 for every single-split measure of SYM∘AND size.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccNofTwo

namespace LibAccRowCeil
open LibAccMagNof LibAccNechSep LibAccNechCeil LibAccNechAF

/-- the block part / outside part of a term. -/
def evI (inB : Nat → Bool) (y : Nat → Bool) : List Nat → Bool
  | [] => true
  | i :: T => cond (inB i) (y i) true && evI inB y T

def evO (inB : Nat → Bool) (z : Nat → Bool) : List Nat → Bool
  | [] => true
  | i :: T => cond (inB i) true (z i) && evO inB z T

theorem evT_mix (inB : Nat → Bool) (y z : Nat → Bool) : ∀ T : List Nat,
    evT (mix inB y z) T = (evI inB y T && evO inB z T)
  | [] => rfl
  | i :: T => by
    show (cond (inB i) (y i) (z i) && evT (mix inB y z) T) =
      ((cond (inB i) (y i) true && evI inB y T) && (cond (inB i) true (z i) && evO inB z T))
    rw [evT_mix inB y z T]
    cases inB i <;> cases y i <;> cases z i <;> cases evI inB y T <;> cases evO inB z T <;> rfl

/-- the key of z: outside part of every term. -/
def keyL (inB : Nat → Bool) (z : Nat → Bool) : List (List Nat) → List Bool
  | [] => []
  | T :: Ts => evO inB z T :: keyL inB z Ts

theorem len_keyL (inB : Nat → Bool) (z : Nat → Bool) : ∀ Ts : List (List Nat), (keyL inB z Ts).length = Ts.length
  | [] => rfl
  | _ :: Ts => congrArg (· + 1) (len_keyL inB z Ts)

/-- **The count sees z only through its key.** -/
theorem key_cnt (inB : Nat → Bool) (y z1 z2 : Nat → Bool) : ∀ Ts : List (List Nat),
    keyL inB z1 Ts = keyL inB z2 Ts → cntT (mix inB y z1) Ts = cntT (mix inB y z2) Ts
  | [], _ => rfl
  | T :: Ts, h => by
    have h1 : evO inB z1 T = evO inB z2 T := (List.cons.inj h).1
    have h2 := key_cnt inB y z1 z2 Ts (List.cons.inj h).2
    show cntT (mix inB y z1) Ts + cond (evT (mix inB y z1) T) 1 0 = cntT (mix inB y z2) Ts + cond (evT (mix inB y z2) T) 1 0
    rw [h2, evT_mix, evT_mix, h1]

/-- **Row ceiling**: a SYM∘AND circuit with |Ts| terms has at most 2^|Ts| different subfunctions on any block. -/
theorem row_ceil (inB : Nat → Bool) (F : (Nat → Bool) → Bool) (h : Nat → Bool) (Ts : List (List Nat))
    (hF : ∀ x, F x = h (cntT x Ts)) (Zs : List (Nat → Bool)) (hp : PW (Sub inB F) Zs) : Zs.length ≤ 2 ^ Ts.length :=
  key_pigeon (Sub inB F) (fun z => keyL inB z Ts) Ts.length (fun z => len_keyL inB z Ts)
    (fun z1 z2 hs e => match hs with
      | ⟨y, hy⟩ => hy (by rw [hF, hF, key_cnt inB y z1 z2 Ts e])) Zs hp

end LibAccRowCeil

#print axioms LibAccRowCeil.evT_mix
#print axioms LibAccRowCeil.len_keyL
#print axioms LibAccRowCeil.key_cnt
#print axioms LibAccRowCeil.row_ceil
