/-
  lib/acc/AccFieldTable.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, toward C2b): a finite field as
  Nat tables. Elements are coded by their position in the element list els:
    posL d x l     the position of x in l (by the decidable equality d);  getL z l i  the i-th entry (z past the end)
    get_pos        x ∈ l  ⇒  getL z l (posL d x l) = x;   pos_get   Dist l, i < |l|  ⇒  posL d (getL z l i) l = i
    pos_lt         x ∈ l  ⇒  posL d x l < |l|
    addI, mulI     i + j and i·j on codes: posL of K.add / K.mul of the decoded entries
    add_code, mul_code   decoding commutes: getL (addI i j) = K.add (getL i) (getL j) (same for mul)
    tabL N g       the N × N table of g as a list of rows, entry (i, j) = g i j (tab_get)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSatD

namespace LibAccFieldTable
open DetChain LibKumTower

section
variable {T : Type}

/-- the position of x in l. -/
def posL (d : DecidableEq T) (x : T) : List T → Nat
  | [] => 0
  | a :: l => match d x a with
    | isTrue _ => 0
    | isFalse _ => posL d x l + 1

/-- the i-th entry of l, z past the end. -/
def getL (z : T) : List T → Nat → T
  | [], _ => z
  | a :: l, i => match i with
    | 0 => a
    | i + 1 => getL z l i

theorem get_pos (d : DecidableEq T) (z x : T) : ∀ l : List T, x ∈ l → getL z l (posL d x l) = x
  | [], h => nomatch h
  | a :: l, h => by
    show getL z (a :: l) (match d x a with | isTrue _ => 0 | isFalse _ => posL d x l + 1) = x
    cases d x a with
    | isTrue e => exact e.symm
    | isFalse ne =>
      show getL z l (posL d x l) = x
      cases h with
      | head => exact absurd rfl ne
      | tail _ h' => exact get_pos d z x l h'

theorem pos_lt (d : DecidableEq T) (x : T) : ∀ l : List T, x ∈ l → posL d x l < l.length
  | [], h => nomatch h
  | a :: l, h => by
    show (match d x a with | isTrue _ => 0 | isFalse _ => posL d x l + 1) < l.length + 1
    cases d x a with
    | isTrue _ => exact Nat.zero_lt_succ _
    | isFalse ne =>
      cases h with
      | head => exact absurd rfl ne
      | tail _ h' => exact Nat.succ_lt_succ (pos_lt d x l h')

theorem get_mem (z : T) : ∀ (l : List T) (i : Nat), i < l.length → getL z l i ∈ l
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => List.Mem.head _
  | a :: l, i + 1, h => List.Mem.tail a (get_mem z l i (Nat.lt_of_succ_lt_succ h))

theorem pos_eq (d : DecidableEq T) (x a : T) (l : List T) (h : x = a) : posL d x (a :: l) = 0 := by
  show (match d x a with | isTrue _ => 0 | isFalse _ => posL d x l + 1) = 0
  cases d x a with
  | isTrue _ => rfl
  | isFalse ne => exact absurd h ne

theorem pos_ne (d : DecidableEq T) (x a : T) (l : List T) (h : x ≠ a) : posL d x (a :: l) = posL d x l + 1 := by
  show (match d x a with | isTrue _ => 0 | isFalse _ => posL d x l + 1) = posL d x l + 1
  cases d x a with
  | isTrue e => exact absurd e h
  | isFalse _ => rfl

theorem pos_get (d : DecidableEq T) (z : T) : ∀ (l : List T), LibPoly.Dist l → ∀ i, i < l.length → posL d (getL z l i) l = i
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | a :: l, _, 0, _ => by
    rw [show getL z (a :: l) 0 = a from rfl]
    exact pos_eq d a a l rfl
  | a :: l, hd, i + 1, h => by
    rw [show getL z (a :: l) (i + 1) = getL z l i from rfl]
    have hm := get_mem z l i (Nat.lt_of_succ_lt_succ h)
    rw [pos_ne d _ a l (fun e' => hd.1 _ hm e')]
    exact congrArg (· + 1) (pos_get d z l hd.2 i (Nat.lt_of_succ_lt_succ h))

end

section Field
variable {R : Type} (F : FFData R)

/-- decode a code. -/
def dec (i : Nat) : R := getL F.K.zero F.els i

/-- encode an element. -/
def enc (x : R) : Nat := posL F.dec x F.els

/-- addition on codes. -/
def addI (i j : Nat) : Nat := enc F (F.K.add (dec F i) (dec F j))

/-- multiplication on codes. -/
def mulI (i j : Nat) : Nat := enc F (F.K.mul (dec F i) (dec F j))

theorem dec_enc (x : R) : dec F (enc F x) = x := get_pos F.dec F.K.zero x F.els (F.comp x)

theorem enc_lt (x : R) : enc F x < F.els.length := pos_lt F.dec x F.els (F.comp x)

theorem enc_dec (i : Nat) (h : i < F.els.length) : enc F (dec F i) = i := pos_get F.dec F.K.zero F.els F.dist i h

theorem add_code (i j : Nat) : dec F (addI F i j) = F.K.add (dec F i) (dec F j) := dec_enc F _

theorem mul_code (i j : Nat) : dec F (mulI F i j) = F.K.mul (dec F i) (dec F j) := dec_enc F _

theorem addI_lt (i j : Nat) : addI F i j < F.els.length := enc_lt F _

theorem mulI_lt (i j : Nat) : mulI F i j < F.els.length := enc_lt F _

end Field

/-- g s, g (s + 1), …, g (s + N − 1). -/
def rowFrom {α : Type} (g : Nat → α) : Nat → Nat → List α
  | _, 0 => []
  | s, N + 1 => g s :: rowFrom g (s + 1) N

theorem len_rowFrom {α : Type} (g : Nat → α) : ∀ s N, (rowFrom g s N).length = N
  | _, 0 => rfl
  | s, N + 1 => congrArg (· + 1) (len_rowFrom g (s + 1) N)

theorem get_rowFrom {α : Type} (z : α) (g : Nat → α) : ∀ N s i, i < N → getL z (rowFrom g s N) i = g (s + i)
  | 0, _, i, h => absurd h (Nat.not_lt_zero i)
  | N + 1, s, 0, _ => rfl
  | N + 1, s, i + 1, h => by
    show getL z (rowFrom g (s + 1) N) i = g (s + (i + 1))
    rw [get_rowFrom z g N (s + 1) i (Nat.lt_of_succ_lt_succ h)]
    exact congrArg g (by lib_nat)

/-- the N × N table of g: row i is g i 0, …, g i (N − 1). -/
def tabL (g : Nat → Nat → Nat) (N : Nat) : List (List Nat) := rowFrom (fun i => rowFrom (g i) 0 N) 0 N

theorem tab_get (g : Nat → Nat → Nat) (N i j : Nat) (hi : i < N) (hj : j < N) :
    getL 0 (getL [] (tabL g N) i) j = g i j := by
  unfold tabL
  rw [get_rowFrom [] _ N 0 i hi, get_rowFrom 0 _ N 0 j hj, Nat.zero_add, Nat.zero_add]

end LibAccFieldTable

#print axioms LibAccFieldTable.get_pos
#print axioms LibAccFieldTable.pos_lt
#print axioms LibAccFieldTable.get_mem
#print axioms LibAccFieldTable.pos_eq
#print axioms LibAccFieldTable.pos_ne
#print axioms LibAccFieldTable.pos_get
#print axioms LibAccFieldTable.dec_enc
#print axioms LibAccFieldTable.enc_lt
#print axioms LibAccFieldTable.enc_dec
#print axioms LibAccFieldTable.add_code
#print axioms LibAccFieldTable.mul_code
#print axioms LibAccFieldTable.addI_lt
#print axioms LibAccFieldTable.mulI_lt
#print axioms LibAccFieldTable.len_rowFrom
#print axioms LibAccFieldTable.get_rowFrom
#print axioms LibAccFieldTable.tab_get
