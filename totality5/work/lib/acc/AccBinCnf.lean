/-
  lib/acc/AccBinCnf.lean — T46 shared library, P vs NP cell 5' (combination C3b of work/PNP_MAG.md): a binary
  fixed-width encoding of CNFs over variables (tag, index) and the projection property for phi ++ unitX x
  (AccCoEdCnf). A literal (s, (tg, i)) is written s, then tg and i in W bits each (AccHadAgree.binT); a clause is its
  literals each after a 1 and a closing 0; a CNF its clauses each after a 1 and a closing 0. A template is the same
  with every bit either fixed (inl b) or "input bit p" (inr p); fill x replaces inr p by x p.
    enc_fill    encCnfB (phi K r ++ unitX x n) = fill x (tmpl K r W n): every bit of the encoding is a constant or
                one input bit — x ↦ encoding is a projection
    len_tmpl    |tmpl| = 1 + Σ_clauses (2 + |clause|·(2 + 2W)): O((n + K·r)·W) = O(n log n) bits for W = O(log n)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccCoEdCnf

namespace LibAccBinCnf
open LibAccNechSep LibAccNechCount LibAccNechED LibAccCoEdCnf

def encLitB (W : Nat) (l : Lit) : List Bool := l.1 :: (LibAccHadAgree.binT W l.2.1 ++ LibAccHadAgree.binT W l.2.2)

def encClB (W : Nat) : List Lit → List Bool
  | [] => [false]
  | l :: c => true :: (encLitB W l ++ encClB W c)

def encCnfB (W : Nat) : List (List Lit) → List Bool
  | [] => [false]
  | c :: f => true :: (encClB W c ++ encCnfB W f)

/-- template literal: polarity fixed (inl s) or an input bit (inr p). -/
abbrev TLit := (Bool ⊕ Nat) × (Nat × Nat)

def fillB (x : Nat → Bool) : Bool ⊕ Nat → Bool
  | .inl b => b
  | .inr p => x p

def fillLit (x : Nat → Bool) (l : TLit) : Lit := (fillB x l.1, l.2)

def fill (x : Nat → Bool) (t : List (Bool ⊕ Nat)) : List Bool := LibAccMcsp.mapB (fillB x) t

def cst (l : List Bool) : List (Bool ⊕ Nat) := LibAccMcsp.mapB Sum.inl l

def tLitB (W : Nat) (l : TLit) : List (Bool ⊕ Nat) := l.1 :: cst (LibAccHadAgree.binT W l.2.1 ++ LibAccHadAgree.binT W l.2.2)

def tClB (W : Nat) : List TLit → List (Bool ⊕ Nat)
  | [] => [.inl false]
  | l :: c => .inl true :: (tLitB W l ++ tClB W c)

def tCnfB (W : Nat) : List (List TLit) → List (Bool ⊕ Nat)
  | [] => [.inl false]
  | c :: f => .inl true :: (tClB W c ++ tCnfB W f)

theorem map_app {α β : Type} (f : α → β) : ∀ a b : List α, LibAccMcsp.mapB f (a ++ b) = LibAccMcsp.mapB f a ++ LibAccMcsp.mapB f b
  | [], _ => rfl
  | x :: a, b => congrArg (f x :: ·) (map_app f a b)

theorem fill_cst (x : Nat → Bool) : ∀ l : List Bool, fill x (cst l) = l
  | [] => rfl
  | b :: l => congrArg (b :: ·) (fill_cst x l)

theorem fill_lit (x : Nat → Bool) (W : Nat) (l : TLit) : fill x (tLitB W l) = encLitB W (fillLit x l) := by
  show fillB x l.1 :: fill x (cst _) = fillB x l.1 :: _
  rw [fill_cst]; rfl

theorem fill_cl (x : Nat → Bool) (W : Nat) : ∀ c : List TLit, fill x (tClB W c) = encClB W (LibAccMcsp.mapB (fillLit x) c)
  | [] => rfl
  | l :: c => by
    show true :: fill x (tLitB W l ++ tClB W c) = true :: (encLitB W (fillLit x l) ++ encClB W (LibAccMcsp.mapB (fillLit x) c))
    rw [fill, map_app, ← fill, ← fill, fill_lit, fill_cl x W c]

theorem fill_cnf (x : Nat → Bool) (W : Nat) : ∀ f : List (List TLit),
    fill x (tCnfB W f) = encCnfB W (LibAccMcsp.mapB (LibAccMcsp.mapB (fillLit x)) f)
  | [] => rfl
  | c :: f => by
    show true :: fill x (tClB W c ++ tCnfB W f) = true :: (encClB W (LibAccMcsp.mapB (fillLit x) c) ++ _)
    rw [fill, map_app, ← fill, ← fill, fill_cl, fill_cnf x W f]

/-- constant template literals. -/
def cLit (l : Lit) : TLit := (.inl l.1, l.2)

def tmplF (K r n : Nat) : List (List TLit) :=
  LibAccMcsp.mapB (LibAccMcsp.mapB cLit) (phi K r) ++ LibAccMcsp.mapB (fun p => [((.inr p : Bool ⊕ Nat), (0, p))]) (rng n)

theorem map_map {α β γ : Type} (f : α → β) (g : β → γ) : ∀ l : List α,
    LibAccMcsp.mapB g (LibAccMcsp.mapB f l) = LibAccMcsp.mapB (fun a => g (f a)) l
  | [] => rfl
  | a :: l => congrArg (g (f a) :: ·) (map_map f g l)

theorem map_id' {α : Type} (f : α → α) (hf : ∀ a, f a = a) : ∀ l : List α, LibAccMcsp.mapB f l = l
  | [] => rfl
  | a :: l => by show f a :: LibAccMcsp.mapB f l = a :: l; rw [hf a, map_id' f hf l]

theorem map_congr' {α β : Type} (f g : α → β) (h : ∀ a, f a = g a) : ∀ l : List α, LibAccMcsp.mapB f l = LibAccMcsp.mapB g l
  | [] => rfl
  | a :: l => by show f a :: _ = g a :: _; rw [h a, map_congr' f g h l]

theorem tmpl_fill (x : Nat → Bool) (K r n : Nat) :
    LibAccMcsp.mapB (LibAccMcsp.mapB (fillLit x)) (tmplF K r n) = phi K r ++ unitX x n := by
  rw [tmplF, map_app, map_map, map_map]
  have e1 : LibAccMcsp.mapB (fun c => LibAccMcsp.mapB (fillLit x) (LibAccMcsp.mapB cLit c)) (phi K r) = phi K r :=
    map_id' _ (fun c => by rw [map_map]; exact map_id' _ (fun l => rfl) c) _
  rw [e1]
  rfl

/-- **Projection**: the binary encoding of phi ++ unitX x is a fixed template filled with input bits. -/
theorem enc_fill (x : Nat → Bool) (K r n W : Nat) :
    encCnfB W (phi K r ++ unitX x n) = fill x (tCnfB W (tmplF K r n)) := by
  rw [fill_cnf, tmpl_fill]

def lenCl (W : Nat) (c : List TLit) : Nat := 2 + c.length * (2 + 2 * W)

def sumL {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | a :: l => f a + sumL f l

theorem len_cst (l : List Bool) : (cst l).length = l.length := len_map _ l

theorem len_tLit (W : Nat) (l : TLit) : (tLitB W l).length = 1 + 2 * W := by
  show (cst (LibAccHadAgree.binT W l.2.1 ++ LibAccHadAgree.binT W l.2.2)).length + 1 = 1 + 2 * W
  rw [len_cst, lenApp, LibAccHadAgree.len_binT, LibAccHadAgree.len_binT]
  generalize W = a; lib_nat

theorem len_tCl (W : Nat) : ∀ c : List TLit, (tClB W c).length + 1 = lenCl W c
  | [] => by show 2 = 2 + 0 * (2 + 2 * W); rw [Nat.zero_mul]
  | l :: c => by
    show (tLitB W l ++ tClB W c).length + 1 + 1 = 2 + (c.length + 1) * (2 + 2 * W)
    rw [lenApp, len_tLit]
    have ih := len_tCl W c
    show 1 + 2 * W + (tClB W c).length + 1 + 1 = _
    have e : 1 + 2 * W + (tClB W c).length + 1 + 1 = ((tClB W c).length + 1) + (2 + 2 * W) := by
      generalize (tClB W c).length = a; generalize W = b; lib_nat
    rw [e, ih]; show 2 + c.length * (2 + 2 * W) + (2 + 2 * W) = 2 + (c.length + 1) * (2 + 2 * W)
    generalize c.length = a; generalize 2 + 2 * W = b; lib_nat

/-- **Length** of the template: one closing bit plus, per clause, 2 + (literals)·(2 + 2W). -/
theorem len_tmpl (W : Nat) : ∀ f : List (List TLit), (tCnfB W f).length = 1 + sumL (lenCl W) f
  | [] => rfl
  | c :: f => by
    show (tClB W c ++ tCnfB W f).length + 1 = 1 + (lenCl W c + sumL (lenCl W) f)
    rw [lenApp, len_tmpl W f, ← len_tCl W c]
    generalize (tClB W c).length = a; generalize sumL (lenCl W) f = b; lib_nat

end LibAccBinCnf

#print axioms LibAccBinCnf.map_app
#print axioms LibAccBinCnf.fill_cst
#print axioms LibAccBinCnf.fill_lit
#print axioms LibAccBinCnf.fill_cl
#print axioms LibAccBinCnf.fill_cnf
#print axioms LibAccBinCnf.map_map
#print axioms LibAccBinCnf.map_id'
#print axioms LibAccBinCnf.map_congr'
#print axioms LibAccBinCnf.tmpl_fill
#print axioms LibAccBinCnf.enc_fill
#print axioms LibAccBinCnf.len_cst
#print axioms LibAccBinCnf.len_tLit
#print axioms LibAccBinCnf.len_tCl
#print axioms LibAccBinCnf.len_tmpl
