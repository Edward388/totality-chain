/-
  T185 (Fagin: NP = ESO), part 13. found/Fg13 — the tableau sentence for a
  finite nondeterministic machine, as constraints on an expansion B of the
  input structure: a linear order (symbol m); states St_q(t̄), head
  Hd(t̄, s̄), tape symbols Tb_a(t̄, s̄) over d-tuples of times and cells
  (d = e + 1); the layout of the encoding (separators Sp_i, bit positions
  Bp_i); the initial row; uniqueness; transitions; acceptance.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Fg12

namespace Found

namespace Fg

open Gt

structure TabP where
  m : Nat
  ar : Nat → Nat
  e : Nat
  M : NTM
  Qn : Nat
  G : Nat

namespace TabP

variable (P : TabP)

def d : Nat := P.e + 1
def iLT : Nat := P.m
def iSt (q : Nat) : Nat := P.m + 1 + q
def iHd : Nat := P.m + 1 + P.Qn
def iTb (a : Nat) : Nat := P.m + 2 + P.Qn + a
def iSp (i : Nat) : Nat := P.m + 2 + P.Qn + P.G + i
def iBp (i : Nat) : Nat := P.m + 2 + P.Qn + P.G + P.m + i

/-! closed forms -/

def R1 (B : FStr) (j : Nat) (xs : List Nat) : Prop := B.rel j (appG xs []) = true
def R2 (B : FStr) (j : Nat) (xs ys : List Nat) : Prop := B.rel j (appG xs (appG ys [])) = true

/-- tuples of length k in the universe -/
def Tu (B : FStr) (k : Nat) (xs : List Nat) : Prop := lenG xs = k ∧ DigitsLt B.n xs

def Sc (B : FStr) (xs ys : List Nat) : Prop := TupSucc P.iLT B (fun x => x) xs ys
def Mn (B : FStr) (xs : List Nat) : Prop := AllMin P.iLT B (fun x => x) xs
def Mx (B : FStr) (xs : List Nat) : Prop := AllMax P.iLT B (fun x => x) xs
def Eqt (B : FStr) (xs ys : List Nat) : Prop := TupEq B (fun x => x) xs ys

/-- the order axioms -/
def COrd (B : FStr) : Prop :=
  ∀ x, Tu B 1 x → ∀ y, Tu B 1 y → ∀ z, Tu B 1 z →
    ¬ R2 B P.iLT x x ∧ (R2 B P.iLT x y → R2 B P.iLT y z → R2 B P.iLT x z) ∧
    (R2 B P.iLT x y ∨ Eqt B x y ∨ R2 B P.iLT y x)

/-- s is a position of the unary block: (min, …, min, x) -/
def Unary (B : FStr) (s : List Nat) : Prop :=
  ∃ p, Tu B P.e p ∧ ∃ x, Tu B 1 x ∧ Mn P B p ∧ Eqt B s (appG p (appG x []))

/-- the last unary position (min, …, min, max) -/
def UnaryLast (B : FStr) (s : List Nat) : Prop :=
  ∃ p, Tu B P.e p ∧ ∃ x, Tu B 1 x ∧ Mn P B p ∧ Mx P B x ∧ Eqt B s (appG p (appG x []))

/-- the layout of the encoding -/
def CLay (B : FStr) : Prop :=
  (∀ s, Tu B P.d s → (R1 B (P.iSp 0) s ↔ ∃ r, Tu B P.d r ∧ UnaryLast P B r ∧ Sc P B r s)) ∧
  (∀ i, i < P.m → ∀ u, Tu B (P.ar i) u → ∀ s, Tu B P.d s →
    (R2 B (P.iBp i) u s ↔ ((Mn P B u ∧ ∃ r, Tu B P.d r ∧ R1 B (P.iSp i) r ∧ Sc P B r s) ∨
      (∃ u', Tu B (P.ar i) u' ∧ ∃ r, Tu B P.d r ∧ Sc P B u' u ∧ R2 B (P.iBp i) u' r ∧ Sc P B r s)))) ∧
  (∀ i, i + 1 < P.m → ∀ s, Tu B P.d s →
    (R1 B (P.iSp (i + 1)) s ↔ ∃ u, Tu B (P.ar i) u ∧ ∃ r, Tu B P.d r ∧ Mx P B u ∧ R2 B (P.iBp i) u r ∧ Sc P B r s))

/-- the symbol a belongs at position s of the initial tape -/
def InitSym (B : FStr) (a : Nat) (s : List Nat) : Prop :=
  (a = 3 ∧ Unary P B s) ∨ (a = 4 ∧ ∃ i, i < P.m ∧ R1 B (P.iSp i) s) ∨
  (∃ i, i < P.m ∧ ∃ u, Tu B (P.ar i) u ∧ R2 B (P.iBp i) u s ∧ ((a = 2 ∧ R1 B i u) ∨ (a = 1 ∧ ¬ R1 B i u))) ∨
  (a = 0 ∧ ¬ Unary P B s ∧ (∀ i, i < P.m → ¬ R1 B (P.iSp i) s) ∧
    (∀ i, i < P.m → ¬ ∃ u, Tu B (P.ar i) u ∧ R2 B (P.iBp i) u s))

/-- the initial row -/
def CInit (B : FStr) : Prop :=
  ∀ z, Tu B P.d z → Mn P B z →
    R1 B (P.iSt P.M.q0) z ∧ R2 B P.iHd z z ∧
    ∀ s, Tu B P.d s → ∀ a, a < P.G → (R2 B (P.iTb a) z s ↔ InitSym P B a s)

/-- uniqueness of state, head and symbols -/
def CUniq (B : FStr) : Prop :=
  ∀ t, Tu B P.d t →
    (∃ q, q < P.Qn ∧ R1 B (P.iSt q) t) ∧
    (∀ q, q < P.Qn → ∀ q', q' < P.Qn → R1 B (P.iSt q) t → R1 B (P.iSt q') t → q = q') ∧
    (∃ h, Tu B P.d h ∧ R2 B P.iHd t h) ∧
    (∀ h, Tu B P.d h → ∀ h', Tu B P.d h' → R2 B P.iHd t h → R2 B P.iHd t h' → Eqt B h h') ∧
    ∀ s, Tu B P.d s → (∃ a, a < P.G ∧ R2 B (P.iTb a) t s) ∧
      (∀ a, a < P.G → ∀ a', a' < P.G → R2 B (P.iTb a) t s → R2 B (P.iTb a') t s → a = a')

/-- the head moves right (true) or left (false; staying at the first cell) -/
def MoveOK (B : FStr) (t' h : List Nat) : Bool → Prop
  | true => ∃ r, Tu B P.d r ∧ Sc P B h r ∧ R2 B P.iHd t' r
  | false => (Mn P B h ∧ R2 B P.iHd t' h) ∨ ∃ r, Tu B P.d r ∧ Sc P B r h ∧ R2 B P.iHd t' r

/-- a step from row t to row t' -/
def Trans (B : FStr) (t t' : List Nat) : Prop :=
  ∃ h, Tu B P.d h ∧ R2 B P.iHd t h ∧
    (∃ q, q < P.Qn ∧ ∃ a, a < P.G ∧ R1 B (P.iSt q) t ∧ R2 B (P.iTb a) t h ∧
      ∃ mv, mv ∈ P.M.δ q a ∧ R1 B (P.iSt mv.1) t' ∧ R2 B (P.iTb mv.2.1) t' h ∧ MoveOK P B t' h mv.2.2) ∧
    ∀ s, Tu B P.d s → Eqt B s h ∨ ∀ a, a < P.G → (R2 B (P.iTb a) t s ↔ R2 B (P.iTb a) t' s)

def CTrans (B : FStr) : Prop :=
  ∀ t, Tu B P.d t → ∀ t', Tu B P.d t' → Sc P B t t' → R1 B (P.iSt P.M.acc) t ∨ Trans P B t t'

def CAcc (B : FStr) : Prop := ∃ t, Tu B P.d t ∧ R1 B (P.iSt P.M.acc) t

/-- the tableau sentence -/
def Tab (B : FStr) : Prop :=
  COrd P B ∧ CLay P B ∧ CInit P B ∧ CUniq P B ∧ CTrans P B ∧ CAcc P B

end TabP

end Fg

end Found

#print axioms Found.Fg.TabP.Tab
