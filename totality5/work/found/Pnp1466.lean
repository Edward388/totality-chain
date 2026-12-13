/-
  T330 piece 1466. found/Pnp1466 -- decoding the witness for the cover meaning (route (a)-2, PNP_MAP
  note 91 progress 103, (i)-(iii)): the J list as a node test jAny (some of the first n entries has
  value u), the item list as a node-value list wOf (block number of item i with its value), and a claim
  entry as a flag and a node (decC). jany_of: membership in the J list (rest 0) gives jAny = true.
  lk_wOf: a block number among the items has an entry in wOf. cov_dflt: for a passed claim, the
  predecessor dflt (clm ...) j it stands for is j, or the node of a set flag lying in one of the lists.

  jAny, wOf, decC, or_r, or_l, jany_mono, jany_le, ex_add, jany_of, lk_app, lk_wOf, cov_dflt.
    * jAny, wOf, decC; or_r, or_l, jany_mono, jany_le, ex_add, jany_of, lk_app, lk_wOf, cov_dflt.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1465
import found.Pnp1446
import found.Pnp1286
import found.Pnp741

namespace Found.Pnp1466

open Found.Pnp774 (binV)
open Found.Pnp1279 (lk eq_of_beq beq_self)
open Found.Pnp1286 (clm)
open Found.Pnp741 (dflt)
open Found.Pnp1446 (jE)
open Found.Pnp1454 (ent)
open Found.Pnp1456 (memL cov1)

/-- Some of the first n entries of the J list has value u. -/
def jAny (xs : List (List Bool)) (k P W : Nat) : Nat -> Nat -> Bool
  | 0, _ => false
  | n + 1, u => jAny xs k P W n u || Nat.beq (binV (jE xs k P W n)) u

/-- The node-value list of the first n items. -/
def wOf {α : Type} (blk : Nat -> Nat) (val : Nat -> α) : Nat -> List (Prod Nat α)
  | 0 => []
  | n + 1 => wOf blk val n ++ [(blk n, val n)]

/-- A claim entry: its flag and its node. -/
def decC : List Bool -> Prod Bool Nat
  | [] => (false, 0)
  | b :: u => (b, binV u)

theorem or_r (a : Bool) : (a || true) = true := by cases a <;> rfl

theorem or_l (b : Bool) : (true || b) = true := rfl

theorem jany_mono (xs : List (List Bool)) (k P W u : Nat) : forall n, jAny xs k P W n u = true -> jAny xs k P W (n + 1) u = true
  | n, h => by show (jAny xs k P W n u || _) = true; rw [h]; rfl

theorem jany_le (xs : List (List Bool)) (k P W u i : Nat) (h : Nat.beq (binV (jE xs k P W i)) u = true) :
    forall d, jAny xs k P W (i + 1 + d) u = true
  | 0 => by show (jAny xs k P W i u || _) = true; rw [h]; exact or_r _
  | d + 1 => jany_mono xs k P W u (i + 1 + d) (jany_le xs k P W u i h d)

theorem ex_add (i : Nat) : forall n, i < n -> Exists fun d => n = i + 1 + d
  | 0, h => absurd h (Nat.not_lt_zero i)
  | n + 1, h => by
    cases Nat.lt_or_ge i n with
    | inl lt =>
      obtain ⟨d, hd⟩ := ex_add i n lt
      exact ⟨d + 1, by rw [hd]; rfl⟩
    | inr ge =>
      have e : i = n := Nat.le_antisymm (Nat.le_of_lt_succ h) ge
      exact ⟨0, by rw [e]⟩

theorem jany_of (xs : List (List Bool)) (k P W n : Nat) (u : List Bool) (h : memL xs k P W 0 n u) :
    jAny xs k P W n (binV u) = true := by
  obtain ⟨i, hi, e⟩ := h
  have e2 : binV (jE xs k P W i) = binV u := by
    show binV (Found.Pnp1289.rdL xs k (P + i * W) W []) = binV u
    exact e
  have b : Nat.beq (binV (jE xs k P W i)) (binV u) = true := by rw [e2]; exact beq_self _
  obtain ⟨d, hd⟩ := ex_add i n hi
  rw [hd]; exact jany_le xs k P W (binV u) i b d

theorem lk_app {α : Type} (u : Nat) (e : Prod Nat α) : forall (l : List (Prod Nat α)),
    (Exists fun a => lk l u = some a) \/ Nat.beq e.1 u = true -> Exists fun a => lk (l ++ [e]) u = some a
  | [], h => by
    cases h with
    | inl h => obtain ⟨a, ha⟩ := h; exact nomatch ha
    | inr h => exact ⟨e.2, by show (match Nat.beq e.1 u with | true => some e.2 | false => lk [] u) = some e.2; rw [h]⟩
  | f :: l, h => by
    cases hf : Nat.beq f.1 u with
    | true => exact ⟨f.2, by show (match Nat.beq f.1 u with | true => some f.2 | false => lk (l ++ [e]) u) = some f.2; rw [hf]⟩
    | false =>
      have t : lk (f :: (l ++ [e])) u = lk (l ++ [e]) u := by
        show (match Nat.beq f.1 u with | true => some f.2 | false => lk (l ++ [e]) u) = _; rw [hf]
      have h' : (Exists fun a => lk l u = some a) \/ Nat.beq e.1 u = true := by
        cases h with
        | inl h =>
          obtain ⟨a, ha⟩ := h
          have t2 : lk (f :: l) u = lk l u := by
            show (match Nat.beq f.1 u with | true => some f.2 | false => lk l u) = _; rw [hf]
          exact Or.inl ⟨a, t2 ▸ ha⟩
        | inr h => exact Or.inr h
      obtain ⟨a, ha⟩ := lk_app u e l h'
      exact ⟨a, t.trans ha⟩

theorem lk_wOf {α : Type} (blk : Nat -> Nat) (val : Nat -> α) (u : Nat) :
    forall n, (Exists fun i => i < n /\ blk i = u) -> Exists fun a => lk (wOf blk val n) u = some a
  | 0, h => by obtain ⟨i, hi, _⟩ := h; exact absurd hi (Nat.not_lt_zero i)
  | n + 1, h => by
    obtain ⟨i, hi, e⟩ := h
    cases Nat.lt_or_ge i n with
    | inl lt => exact lk_app u (blk n, val n) (wOf blk val n) (Or.inl (lk_wOf blk val u n ⟨i, lt, e⟩))
    | inr ge =>
      have hin : i = n := Nat.le_antisymm (Nat.le_of_lt_succ hi) ge
      rw [hin] at e
      exact lk_app u (blk n, val n) (wOf blk val n) (Or.inr (by show Nat.beq (blk n) u = true; rw [e]; exact beq_self u))

theorem cov_dflt (c : List Bool) (A B : List Bool -> Prop) (j : Nat) (h : cov1 c A B) :
    dflt (clm (decC c).1 (decC c).2) j = j \/
      Exists fun u => (A u \/ B u) /\ dflt (clm (decC c).1 (decC c).2) j = binV u := by
  cases c with
  | nil => exact Or.inl rfl
  | cons b u =>
    cases b with
    | false => exact Or.inl rfl
    | true => exact Or.inr ⟨u, h, rfl⟩

end Found.Pnp1466

#print axioms Found.Pnp1466.or_r
#print axioms Found.Pnp1466.or_l
#print axioms Found.Pnp1466.jany_mono
#print axioms Found.Pnp1466.jany_le
#print axioms Found.Pnp1466.ex_add
#print axioms Found.Pnp1466.jany_of
#print axioms Found.Pnp1466.lk_app
#print axioms Found.Pnp1466.lk_wOf
#print axioms Found.Pnp1466.cov_dflt
