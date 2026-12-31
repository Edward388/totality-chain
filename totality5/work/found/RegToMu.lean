/-
  T207 (L1, Church–Turing line), part 4. found/RegToMu — register machines
  compute μ-recursive functions.
  Part A: primitive recursive terms (T81) embed into μ-recursive programs with
  the same values (emb_ev); a small library of primitive recursive functions
  with their values: constants, predecessor, truncated subtraction, case
  distinction, addition, triangular numbers, and Cantor pairing with its
  inverse.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.ChurchTuring3

namespace Found

namespace RM

open Rec CT3

mutual
def emb : PR → MR
  | .zero => .zero
  | .succ => .succ
  | .proj i => .proj i
  | .comp f gs => .comp (emb f) (embL gs)
  | .prec f g => .prec (emb f) (emb g)
def embL : List PR → List MR
  | [] => []
  | g :: gs => emb g :: embL gs
end

theorem prec_ev (f g : PR) (hf : ∀ a, Ev (emb f) a (eval f a)) (hg : ∀ a, Ev (emb g) a (eval g a))
    (rest : List Nat) : ∀ k, Ev (.prec (emb f) (emb g)) (k :: rest) (precIter (eval f) (eval g) k rest)
  | 0 => .prec0 (hf rest)
  | k + 1 => .precS (prec_ev f g hf hg rest k) (hg _)

mutual
theorem emb_ev : (f : PR) → (a : List Nat) → Ev (emb f) a (eval f a)
  | .zero, a => .zero a
  | .succ, a => .succ a
  | .proj i, a => .proj i a
  | .comp f gs, a => .comp (embL_ev gs a) (emb_ev f _)
  | .prec f _, [] => .precNil (emb_ev f [])
  | .prec f g, k :: rest => prec_ev f g (emb_ev f) (emb_ev g) rest k
theorem embL_ev : (gs : List PR) → (a : List Nat) → EvL (embL gs) a (evalList gs a)
  | [], a => .nil a
  | g :: gs, a => .cons (emb_ev g a) (embL_ev gs a)
end

/-! ## a library of primitive recursive functions -/

def cst : Nat → PR
  | 0 => .zero
  | c + 1 => .comp .succ [cst c]

theorem cst_eval (a : List Nat) : (c : Nat) → eval (cst c) a = c
  | 0 => rfl
  | c + 1 => congrArg (· + 1) (cst_eval a c)

/-- predecessor, at [n] -/
def predP : PR := .prec .zero (.proj 0)

theorem predP_eval : (n : Nat) → eval predP [n] = n - 1
  | 0 => rfl
  | _ + 1 => rfl

/-- truncated subtraction, at [y, x]: x - y -/
def subRev : PR := .prec (.proj 0) (.comp predP [.proj 1])

theorem subRev_eval (x : Nat) : (y : Nat) → eval subRev [y, x] = x - y
  | 0 => rfl
  | y + 1 => by
    show eval predP [precIter (eval (.proj 0)) (eval (.comp predP [.proj 1])) y [x]] = x - (y + 1)
    show eval predP [eval subRev [y, x]] = _
    rw [subRev_eval x y, predP_eval]
    rfl

/-- x - y, at [x, y] -/
def subP : PR := .comp subRev [.proj 1, .proj 0]

theorem subP_eval (x y : Nat) : eval subP [x, y] = x - y := subRev_eval x y

/-- case distinction, at [c, a, b]: a if c = 0, else b -/
def condP : PR := .prec (.proj 0) (.proj 3)

theorem condP_zero (a b : Nat) : eval condP [0, a, b] = a := rfl
theorem condP_succ (k a b : Nat) : eval condP [k + 1, a, b] = b := rfl

/-- addition, at [x, y] (T81) -/
theorem addP_eval (x y : Nat) : eval addPR [x, y] = x + y := add_correct y x

/-- triangular numbers, at [s]: T(0) = 0, T(s+1) = T(s) + s + 1 -/
def tri : Nat → Nat
  | 0 => 0
  | s + 1 => tri s + (s + 1)

def triP : PR := .prec .zero (.comp addPR [.proj 1, .comp .succ [.proj 0]])

theorem triP_eval : (s : Nat) → eval triP [s] = tri s
  | 0 => rfl
  | s + 1 => by
    show eval addPR [eval triP [s], s + 1] = tri s + (s + 1)
    rw [addP_eval, triP_eval s]

/-! ## Cantor pairing ⟨a, b⟩ = T(a+b) + b and its inverse -/

def leb (x y : Nat) : Nat := match x - y with
  | 0 => 1
  | _ + 1 => 0

/-- 1 if x ≤ y, else 0; at [x, y] -/
def leP : PR := .comp condP [subP, cst 1, cst 0]

theorem leP_eval (x y : Nat) : eval leP [x, y] = leb x y := by
  show eval condP [eval subP [x, y], eval (cst 1) [x, y], eval (cst 0) [x, y]] = leb x y
  rw [subP_eval, cst_eval, cst_eval]
  unfold leb
  cases x - y with
  | zero => rfl
  | succ _ => rfl

theorem sub_ne_zero : (x y : Nat) → y < x → x - y ≠ 0
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | x + 1, 0, _ => fun e => Nat.noConfusion e
  | x + 1, y + 1, h => by
    rw [Nat.succ_sub_succ]
    exact sub_ne_zero x y (Nat.lt_of_succ_lt_succ h)

theorem leb_lt {x y : Nat} (h : y < x) : leb x y = 0 := by
  unfold leb
  have := sub_ne_zero x y h
  cases e : x - y with
  | zero => exact absurd e this
  | succ _ => rfl

theorem leb_self (x : Nat) : leb x x = 1 := by
  unfold leb
  rw [Nat.sub_self]

def sfun : Nat → Nat
  | 0 => 0
  | z + 1 => sfun z + leb (tri (sfun z + 1)) (z + 1)

theorem tri_succ (s : Nat) : tri (s + 1) = tri s + (s + 1) := rfl

theorem sfun_inv : (z : Nat) → tri (sfun z) ≤ z ∧ z < tri (sfun z + 1)
  | 0 => ⟨Nat.le_refl 0, Nat.lt_succ_self 0⟩
  | z + 1 => by
    have ih := sfun_inv z
    show tri (sfun z + leb (tri (sfun z + 1)) (z + 1)) ≤ z + 1 ∧
      z + 1 < tri (sfun z + leb (tri (sfun z + 1)) (z + 1) + 1)
    cases Nat.lt_or_ge (z + 1) (tri (sfun z + 1)) with
    | inl hlt =>
      rw [leb_lt hlt]
      exact ⟨Nat.le_succ_of_le ih.1, hlt⟩
    | inr hge =>
      have heq : tri (sfun z + 1) = z + 1 := Nat.le_antisymm hge (Nat.succ_le_of_lt ih.2)
      rw [heq, leb_self]
      refine ⟨Nat.le_of_eq heq, ?_⟩
      rw [tri_succ, heq]
      exact Nat.lt_add_of_pos_right (Nat.succ_pos _)

theorem tri_mono : {a b : Nat} → a ≤ b → tri a ≤ tri b
  | _, _, .refl => Nat.le_refl _
  | _, _, .step h => Nat.le_trans (tri_mono h) (Nat.le_add_right _ _)

theorem tri_unique {s s' z : Nat} (h : tri s ≤ z ∧ z < tri (s + 1)) (h' : tri s' ≤ z ∧ z < tri (s' + 1)) :
    s = s' := by
  cases Nat.lt_or_ge s s' with
  | inl hl => exact absurd (Nat.lt_of_lt_of_le h.2 (Nat.le_trans (tri_mono hl) h'.1)) (Nat.lt_irrefl _)
  | inr hg =>
    cases Nat.lt_or_ge s' s with
    | inl hl => exact absurd (Nat.lt_of_lt_of_le h'.2 (Nat.le_trans (tri_mono hl) h.1)) (Nat.lt_irrefl _)
    | inr hg' => exact Nat.le_antisymm hg' hg

def pair (a b : Nat) : Nat := tri (a + b) + b

theorem sfun_pair (a b : Nat) : sfun (pair a b) = a + b :=
  tri_unique (sfun_inv _) ⟨Nat.le_add_right _ _, by
    show tri (a + b) + b < tri (a + b) + (a + b + 1)
    exact Nat.add_lt_add_left (Nat.lt_succ_of_le (Nat.le_add_left b a)) _⟩

theorem add_sub_left' : (x y : Nat) → (x + y) - x = y
  | 0, y => by rw [Nat.zero_add]; rfl
  | x + 1, y => by rw [Nat.succ_add, Nat.succ_sub_succ]; exact add_sub_left' x y

theorem add_sub_right' (a : Nat) : (b : Nat) → (a + b) - b = a
  | 0 => rfl
  | b + 1 => by rw [Nat.add_succ, Nat.succ_sub_succ]; exact add_sub_right' a b

def sndU (z : Nat) : Nat := z - tri (sfun z)
def fstU (z : Nat) : Nat := sfun z - sndU z

theorem sndU_pair (a b : Nat) : sndU (pair a b) = b := by
  unfold sndU
  rw [sfun_pair]
  exact add_sub_left' _ _

theorem fstU_pair (a b : Nat) : fstU (pair a b) = a := by
  unfold fstU
  rw [sndU_pair, sfun_pair]
  exact add_sub_right' a b

/-! primitive recursive versions -/

def sP : PR := .prec .zero (.comp addPR [.proj 1, .comp leP [.comp triP [.comp .succ [.proj 1]], .comp .succ [.proj 0]]])

theorem sP_eval : (z : Nat) → eval sP [z] = sfun z
  | 0 => rfl
  | z + 1 => by
    show eval addPR [eval sP [z], eval leP [eval triP [eval sP [z] + 1], z + 1]] = _
    rw [sP_eval z, triP_eval, leP_eval, addP_eval]
    rfl

def sndP : PR := .comp subP [.proj 0, .comp triP [sP]]
def fstP : PR := .comp subP [sP, sndP]
def pairP : PR := .comp addPR [.comp triP [addPR], .proj 1]

theorem sndP_eval (z : Nat) : eval sndP [z] = sndU z := by
  show eval subP [z, eval triP [eval sP [z]]] = _
  rw [sP_eval, triP_eval, subP_eval]
  rfl

theorem fstP_eval (z : Nat) : eval fstP [z] = fstU z := by
  show eval subP [eval sP [z], eval sndP [z]] = _
  rw [sP_eval, sndP_eval, subP_eval]
  rfl

theorem pairP_eval (a b : Nat) : eval pairP [a, b] = pair a b := by
  show eval addPR [eval triP [eval addPR [a, b]], b] = _
  rw [addP_eval, triP_eval, addP_eval]
  rfl

/-! ## Part B: two-counter machines and their μ-recursive simulation -/

inductive Ins where
  | inc0 : Nat → Ins
  | inc1 : Nat → Ins
  | dec0 : Nat → Nat → Ins      -- if r0 = 0 goto a else (r0 -= 1, goto b)
  | dec1 : Nat → Nat → Ins
  | halt : Ins

structure Cf where
  pc : Nat
  r0 : Nat
  r1 : Nat

def fetch : List Ins → Nat → Ins
  | [], _ => .halt
  | i :: _, 0 => i
  | _ :: is, k + 1 => fetch is k

def exec : Ins → Cf → Cf
  | .inc0 g, c => ⟨g, c.r0 + 1, c.r1⟩
  | .inc1 g, c => ⟨g, c.r0, c.r1 + 1⟩
  | .dec0 a b, c => match c.r0 with
    | 0 => ⟨a, 0, c.r1⟩
    | k + 1 => ⟨b, k, c.r1⟩
  | .dec1 a b, c => match c.r1 with
    | 0 => ⟨a, c.r0, 0⟩
    | k + 1 => ⟨b, c.r0, k⟩
  | .halt, c => c

def step (prog : List Ins) (c : Cf) : Cf := exec (fetch prog c.pc) c

def run (prog : List Ins) (c : Cf) : Nat → Cf
  | 0 => c
  | t + 1 => step prog (run prog c t)

def haltNum : Ins → Nat
  | .halt => 0
  | .inc0 _ => 1
  | .inc1 _ => 1
  | .dec0 _ _ => 1
  | .dec1 _ _ => 1

def code (c : Cf) : Nat := pair c.pc (pair c.r0 c.r1)

def r0P : PR := .comp fstP [sndP]
def r1P : PR := .comp sndP [sndP]

theorem fst_code (c : Cf) : eval fstP [code c] = c.pc := by rw [fstP_eval]; exact fstU_pair _ _
theorem r0_code (c : Cf) : eval r0P [code c] = c.r0 := by
  show eval fstP [eval sndP [code c]] = _
  rw [sndP_eval]; unfold code; rw [sndU_pair, fstP_eval, fstU_pair]
theorem r1_code (c : Cf) : eval r1P [code c] = c.r1 := by
  show eval sndP [eval sndP [code c]] = _
  rw [sndP_eval, sndP_eval]; unfold code; rw [sndU_pair, sndU_pair]

def codeP (pcT r0T r1T : PR) : PR := .comp pairP [pcT, .comp pairP [r0T, r1T]]

theorem codeP_eval (pcT r0T r1T : PR) (a : List Nat) :
    eval (codeP pcT r0T r1T) a = code ⟨eval pcT a, eval r0T a, eval r1T a⟩ := by
  show eval pairP [eval pcT a, eval pairP [eval r0T a, eval r1T a]] = _
  rw [pairP_eval, pairP_eval]
  rfl

def effect : Ins → PR
  | .inc0 g => codeP (cst g) (.comp .succ [r0P]) r1P
  | .inc1 g => codeP (cst g) r0P (.comp .succ [r1P])
  | .dec0 a b => .comp condP [r0P, codeP (cst a) r0P r1P, codeP (cst b) (.comp predP [r0P]) r1P]
  | .dec1 a b => .comp condP [r1P, codeP (cst a) r0P r1P, codeP (cst b) r0P (.comp predP [r1P])]
  | .halt => .proj 0

theorem effect_eval (i : Ins) (c : Cf) : eval (effect i) [code c] = code (exec i c) := by
  cases i with
  | inc0 g =>
    show eval (codeP (cst g) (.comp .succ [r0P]) r1P) [code c] = _
    rw [codeP_eval, cst_eval]
    show code ⟨g, eval r0P [code c] + 1, eval r1P [code c]⟩ = _
    rw [r0_code, r1_code]; rfl
  | inc1 g =>
    show eval (codeP (cst g) r0P (.comp .succ [r1P])) [code c] = _
    rw [codeP_eval, cst_eval]
    show code ⟨g, eval r0P [code c], eval r1P [code c] + 1⟩ = _
    rw [r0_code, r1_code]; rfl
  | dec0 a b =>
    show eval condP [eval r0P [code c], eval (codeP (cst a) r0P r1P) [code c],
      eval (codeP (cst b) (.comp predP [r0P]) r1P) [code c]] = _
    rw [codeP_eval, codeP_eval, cst_eval, cst_eval]
    show eval condP [eval r0P [code c], code ⟨a, eval r0P [code c], eval r1P [code c]⟩,
      code ⟨b, eval predP [eval r0P [code c]], eval r1P [code c]⟩] = _
    rw [r0_code, r1_code, predP_eval]
    cases c with
    | mk pc r0 r1 => cases r0 with
      | zero => rfl
      | succ k => rfl
  | dec1 a b =>
    show eval condP [eval r1P [code c], eval (codeP (cst a) r0P r1P) [code c],
      eval (codeP (cst b) r0P (.comp predP [r1P])) [code c]] = _
    rw [codeP_eval, codeP_eval, cst_eval, cst_eval]
    show eval condP [eval r1P [code c], code ⟨a, eval r0P [code c], eval r1P [code c]⟩,
      code ⟨b, eval r0P [code c], eval predP [eval r1P [code c]]⟩] = _
    rw [r0_code, r1_code, predP_eval]
    cases c with
    | mk pc r0 r1 => cases r1 with
      | zero => rfl
      | succ k => rfl
  | halt => rfl

/-- dispatch on the program counter -/
def table : List Ins → PR → PR
  | [], _ => .proj 0
  | i :: is, pcT => .comp condP [pcT, effect i, table is (.comp predP [pcT])]

theorem table_eval (c : Cf) : (is : List Ins) → (pcT : PR) → (n : Nat) → eval pcT [code c] = n →
    eval (table is pcT) [code c] = code (exec (fetch is n) c)
  | [], _, _, _ => rfl
  | i :: is, pcT, n, h => by
    show eval condP [eval pcT [code c], eval (effect i) [code c], eval (table is (.comp predP [pcT])) [code c]] = _
    rw [h]
    cases n with
    | zero => rw [effect_eval]; rfl
    | succ k =>
      have hk : eval (.comp predP [pcT]) [code c] = k := by
        show eval predP [eval pcT [code c]] = k
        rw [h, predP_eval]; rfl
      rw [table_eval c is _ k hk]
      rfl

def stepP (prog : List Ins) : PR := table prog fstP

theorem stepP_eval (prog : List Ins) (c : Cf) : eval (stepP prog) [code c] = code (step prog c) :=
  table_eval c prog fstP c.pc (fst_code c)

def htable : List Ins → PR → PR
  | [], _ => cst 0
  | i :: is, pcT => .comp condP [pcT, cst (haltNum i), htable is (.comp predP [pcT])]

theorem htable_eval (c : Cf) : (is : List Ins) → (pcT : PR) → (n : Nat) → eval pcT [code c] = n →
    eval (htable is pcT) [code c] = haltNum (fetch is n)
  | [], _, _, _ => rfl
  | i :: is, pcT, n, h => by
    show eval condP [eval pcT [code c], eval (cst (haltNum i)) [code c], eval (htable is (.comp predP [pcT])) [code c]] = _
    rw [h, cst_eval]
    cases n with
    | zero => rfl
    | succ k =>
      have hk : eval (.comp predP [pcT]) [code c] = k := by
        show eval predP [eval pcT [code c]] = k
        rw [h, predP_eval]; rfl
      rw [htable_eval c is _ k hk]
      rfl

def haltP (prog : List Ins) : PR := htable prog fstP

theorem haltP_eval (prog : List Ins) (c : Cf) : eval (haltP prog) [code c] = haltNum (fetch prog c.pc) :=
  htable_eval c prog fstP c.pc (fst_code c)

/-- run, at [t, x, y], from the start configuration ⟨0, x, y⟩ -/
def runP (prog : List Ins) : PR :=
  .prec (codeP (cst 0) (.proj 0) (.proj 1)) (.comp (stepP prog) [.proj 1])

theorem runP_eval (prog : List Ins) (x y : Nat) : (t : Nat) →
    eval (runP prog) [t, x, y] = code (run prog ⟨0, x, y⟩ t)
  | 0 => by
    show eval (codeP (cst 0) (.proj 0) (.proj 1)) [x, y] = _
    rw [codeP_eval, cst_eval]; rfl
  | t + 1 => by
    show eval (stepP prog) [eval (runP prog) [t, x, y]] = _
    rw [runP_eval prog x y t, stepP_eval]
    rfl

/-! ## Part C: the halting time by μ, and the main theorem -/

def hv (prog : List Ins) (x y t : Nat) : Nat := haltNum (fetch prog (run prog ⟨0, x, y⟩ t).pc)

def fM (prog : List Ins) : MR := .comp (emb (haltP prog)) [emb (runP prog)]

theorem ev_f (prog : List Ins) (x y t : Nat) : Ev (fM prog) (t :: [x, y]) (hv prog x y t) := by
  have e : eval (haltP prog) [eval (runP prog) [t, x, y]] = hv prog x y t := by
    rw [runP_eval, haltP_eval]; rfl
  rw [← e]
  exact .comp (.cons (emb_ev (runP prog) [t, x, y]) (.nil _)) (emb_ev (haltP prog) _)

def lsearch (prog : List Ins) (x y : Nat) (j : Nat) : Nat → Nat
  | 0 => j
  | k + 1 => match hv prog x y j with
    | 0 => j
    | _ + 1 => lsearch prog x y (j + 1) k

theorem search_spec (prog : List Ins) (x y : Nat) : (k j : Nat) → hv prog x y (j + k) = 0 →
    MuS (fM prog) [x, y] j (lsearch prog x y j k) ∧ hv prog x y (lsearch prog x y j k) = 0 ∧
      ∀ i, j ≤ i → i < lsearch prog x y j k → hv prog x y i ≠ 0
  | 0, j, h => by
    have h0 : hv prog x y j = 0 := h
    have ef := ev_f prog x y j
    rw [h0] at ef
    exact ⟨.stop ef, h0, fun i hi hl => absurd (Nat.lt_of_le_of_lt hi hl) (Nat.lt_irrefl _)⟩
  | k + 1, j, h => by
    have ef := ev_f prog x y j
    cases hj : hv prog x y j with
    | zero =>
      rw [hj] at ef
      show MuS (fM prog) [x, y] j (match hv prog x y j with | 0 => j | _ + 1 => lsearch prog x y (j + 1) k) ∧
        hv prog x y (match hv prog x y j with | 0 => j | _ + 1 => lsearch prog x y (j + 1) k) = 0 ∧
        ∀ i, j ≤ i → i < (match hv prog x y j with | 0 => j | _ + 1 => lsearch prog x y (j + 1) k) → hv prog x y i ≠ 0
      rw [hj]
      exact ⟨.stop ef, hj, fun i hi hl => absurd (Nat.lt_of_le_of_lt hi hl) (Nat.lt_irrefl _)⟩
    | succ n =>
      rw [hj] at ef
      have h' : hv prog x y (j + 1 + k) = 0 := by rw [Nat.add_right_comm, Nat.add_assoc]; exact h
      have ih := search_spec prog x y k (j + 1) h'
      show MuS (fM prog) [x, y] j (match hv prog x y j with | 0 => j | _ + 1 => lsearch prog x y (j + 1) k) ∧
        hv prog x y (match hv prog x y j with | 0 => j | _ + 1 => lsearch prog x y (j + 1) k) = 0 ∧
        ∀ i, j ≤ i → i < (match hv prog x y j with | 0 => j | _ + 1 => lsearch prog x y (j + 1) k) → hv prog x y i ≠ 0
      rw [hj]
      refine ⟨.next ef ih.1, ih.2.1, fun i hi hl => ?_⟩
      cases Nat.lt_or_ge i (j + 1) with
      | inl hlt =>
        have hij : i = j := Nat.le_antisymm (Nat.le_of_lt_succ hlt) hi
        rw [hij, hj]
        exact fun e => Nat.noConfusion e
      | inr hge => exact ih.2.2 i hge hl

/-- the μ-recursive program computing a two-counter machine's output -/
def F (prog : List Ins) : MR :=
  .comp (emb r0P) [.comp (emb (runP prog)) [.mu (fM prog), .proj 0, .proj 1]]

/-- register machines → μ-recursive: if the machine halts from ⟨0, x, y⟩ at some
  time t0, then F prog evaluates on [x, y] to r0 at the first halting time -/
theorem reg_to_mu (prog : List Ins) (x y t0 : Nat) (h : hv prog x y t0 = 0) :
    Ev (F prog) [x, y] (run prog ⟨0, x, y⟩ (lsearch prog x y 0 t0)).r0 ∧
      hv prog x y (lsearch prog x y 0 t0) = 0 ∧ ∀ i, i < lsearch prog x y 0 t0 → hv prog x y i ≠ 0 := by
  have hs := search_spec prog x y t0 0 (by rw [Nat.zero_add]; exact h)
  refine ⟨?_, hs.2.1, fun i hl => hs.2.2 i (Nat.zero_le i) hl⟩
  generalize lsearch prog x y 0 t0 = m at hs
  have er : eval r0P [eval (runP prog) [m, x, y]] = (run prog ⟨0, x, y⟩ m).r0 := by
    rw [runP_eval, r0_code]
  rw [← er]
  exact .comp (.cons (.comp (.cons (.mu hs.1) (.cons (.proj 0 [x, y]) (.cons (.proj 1 [x, y]) (.nil _))))
    (emb_ev (runP prog) [m, x, y])) (.nil _)) (emb_ev r0P _)

end RM

end Found

#print axioms Found.RM.emb_ev
#print axioms Found.RM.subP_eval
#print axioms Found.RM.triP_eval
#print axioms Found.RM.fstU_pair
#print axioms Found.RM.sndU_pair
#print axioms Found.RM.fstP_eval
#print axioms Found.RM.pairP_eval
#print axioms Found.RM.effect_eval
#print axioms Found.RM.stepP_eval
#print axioms Found.RM.runP_eval
#print axioms Found.RM.search_spec
#print axioms Found.RM.reg_to_mu
#print axioms Found.RM.prec_ev
#print axioms Found.RM.embL_ev
#print axioms Found.RM.cst_eval
#print axioms Found.RM.predP_eval
#print axioms Found.RM.subRev_eval
#print axioms Found.RM.condP_zero
#print axioms Found.RM.condP_succ
#print axioms Found.RM.addP_eval
#print axioms Found.RM.leP_eval
#print axioms Found.RM.sub_ne_zero
#print axioms Found.RM.leb_lt
#print axioms Found.RM.leb_self
#print axioms Found.RM.tri_succ
#print axioms Found.RM.sfun_inv
#print axioms Found.RM.tri_mono
#print axioms Found.RM.tri_unique
#print axioms Found.RM.sfun_pair
#print axioms Found.RM.add_sub_left'
#print axioms Found.RM.add_sub_right'
#print axioms Found.RM.sP_eval
#print axioms Found.RM.sndP_eval
#print axioms Found.RM.fst_code
#print axioms Found.RM.r0_code
#print axioms Found.RM.r1_code
#print axioms Found.RM.codeP_eval
#print axioms Found.RM.table_eval
#print axioms Found.RM.htable_eval
#print axioms Found.RM.haltP_eval
#print axioms Found.RM.ev_f
