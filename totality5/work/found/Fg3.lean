/-
  T185 (Fagin: NP = ESO), part 3. found/Fg3 — the standard encoding of a
  finite structure as a word: n in unary (symbol 3), then for each relation
  symbol i < m a separator 4 followed by the bits (2 = true, 1 = false) of
  R_i on all ar(i)-tuples in lexicographic order. NP classes of finite
  structures (all runs polynomially bounded); ESO-definable classes.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Fg2

namespace Found

namespace Fg

open Gt

def appG {X : Type} : List X → List X → List X
  | [], l => l
  | x :: k, l => x :: appG k l

def flatMapG {X Y : Type} (f : X → List Y) : List X → List Y
  | [] => []
  | x :: l => appG (f x) (flatMapG f l)

def replG {X : Type} (x : X) : Nat → List X
  | 0 => []
  | n + 1 => x :: replG x n

/-- k, k+1, …, k+n-1 -/
def upFrom (k : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => k :: upFrom (k + 1) n

section Inc

variable (n : Nat)

def AllMaxL : List Nat → Prop
  | [] => True
  | x :: l => x + 1 = n ∧ AllMaxL l

def decAllMax : (l : List Nat) → Decidable (AllMaxL n l)
  | [] => isTrue trivial
  | x :: l => match Nat.decEq (x + 1) n, decAllMax l with
    | isTrue h1, isTrue h2 => isTrue ⟨h1, h2⟩
    | isFalse h1, _ => isFalse (fun h => h1 h.1)
    | _, isFalse h2 => isFalse (fun h => h2 h.2)

def incStep (a : Nat) (as : List Nat) (r : List Nat) : List Nat :=
  match decAllMax n as with
  | isTrue _ => (a + 1) :: replG 0 (lenG as)
  | isFalse _ => a :: r

/-- the lexicographic successor (wrapping all-max lists to zeros) -/
def incL : List Nat → List Nat
  | [] => []
  | a :: as => incStep n a as (incL as)

/-- the k-th d-digit list -/
def iterL (d : Nat) : Nat → List Nat
  | 0 => replG 0 d
  | k + 1 => incL n (iterL d k)

end Inc

/-- all a-tuples over {0..n-1}: the first n^a lexicographic successors of the zero tuple -/
def allTup (n a : Nat) : List (List Nat) := lmapG (iterL n a) (upFrom 0 (n ^ a))

def bitOf (b : Bool) : Nat := match b with
  | true => 2
  | false => 1

def relBits (A : FStr) (i a : Nat) : List Nat := lmapG (fun t => bitOf (A.rel i t)) (allTup A.n a)

def relsEnc (ar : Nat → Nat) (A : FStr) : Nat → List Nat
  | 0 => []
  | i + 1 => appG (relsEnc ar A i) (4 :: relBits A i (ar i))

/-- the encoding of a structure with m relations of arities ar -/
def enc (m : Nat) (ar : Nat → Nat) (A : FStr) : List Nat := appG (replG 3 A.n) (relsEnc ar A m)

/-- every run of M on w has at most t steps -/
def RunsBounded (M : NTM) (w : List Nat) (t : Nat) : Prop :=
  ∀ s c, Steps M s (initC M w) c → s ≤ t

/-- M accepts w -/
def Accepts (M : NTM) (w : List Nat) : Prop := ∃ s c, Steps M s (initC M w) c ∧ c.q = M.acc

/-- M is a finite machine: states < Qn, symbols < G -/
def FinM (M : NTM) (Qn G : Nat) : Prop :=
  M.q0 < Qn ∧ M.acc < Qn ∧ 4 < G ∧ (∀ q a, (Qn ≤ q ∨ G ≤ a) → M.δ q a = []) ∧
  ∀ q a q' w d, (q', w, d) ∈ M.δ q a → q' < Qn ∧ w < G

/-- NP classes of (nonempty) finite structures: a finite nondeterministic machine all of whose runs
    on the encoding have polynomially many steps accepts exactly the encodings of members -/
def InNP (m : Nat) (ar : Nat → Nat) (Kl : FStr → Prop) : Prop :=
  ∃ (M : NTM) (Qn G c k : Nat), FinM M Qn G ∧ ∀ A : FStr, 1 ≤ A.n →
    RunsBounded M (enc m ar A) (pbound c k (lenG (enc m ar A))) ∧ (Kl A ↔ Accepts M (enc m ar A))

/-- ESO-definable classes (φ uses relation symbols < m with arities ar, and new ones ≥ m) -/
def ESODef (m : Nat) (Kl : FStr → Prop) : Prop :=
  ∃ φ : FFm, ∀ A : FStr, 1 ≤ A.n → (Kl A ↔ ESO m φ A)

end Fg

end Found

#print axioms Found.Fg.enc
#print axioms Found.Fg.InNP
