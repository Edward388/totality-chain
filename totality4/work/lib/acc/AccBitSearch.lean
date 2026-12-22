/-
  lib/acc/AccBitSearch.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 148: a constructive
  finite search over Boolean inputs. If a Boolean test Q of an input x : Nat → Bool reads only the first m bits (Loc),
  then either Q holds for every input or an input with Q false is produced (search) — no excluded middle; the search
  fixes the bits one at a time (st). Used to turn the polynomial lower bounds (and_deg, and_mod3) into explicit
  zero-sum subsets.
    st, Loc, st_self, st_ne, st_same, loc_st, search
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccDavBound

namespace LibAccBitSearch

/-- set bit m of x to b. -/
def st (x : Nat → Bool) (m : Nat) (b : Bool) : Nat → Bool := fun i =>
  match Nat.beq i m with
  | true => b
  | false => x i

/-- Q reads only the bits below m. -/
def Loc (m : Nat) (Q : (Nat → Bool) → Bool) : Prop := ∀ x y, (∀ i, i < m → x i = y i) → Q x = Q y

theorem st_self (x : Nat → Bool) (m : Nat) (b : Bool) : st x m b m = b := by
  show (match Nat.beq m m with | true => b | false => x m) = b
  rw [LibAccModFlip.beq_self m]

theorem st_ne (x : Nat → Bool) (m : Nat) (b : Bool) (i : Nat) (h : i < m) : st x m b i = x i := by
  show (match Nat.beq i m with | true => b | false => x i) = x i
  rw [LibAccModFlip.beq_lt i m h]

theorem st_same (x : Nat → Bool) (m i : Nat) : st x m (x m) i = x i := by
  show (match Nat.beq i m with | true => x m | false => x i) = x i
  match h : Nat.beq i m with
  | true =>
    have e : i = m := LibMod.beq_true h
    rw [e]
  | false => rfl

theorem loc_st (m : Nat) (Q : (Nat → Bool) → Bool) (hQ : Loc (m + 1) Q) (b : Bool) :
    Loc m (fun x => Q (st x m b)) := fun x y hxy => hQ _ _ (fun i hi =>
  match Nat.lt_or_ge i m with
  | Or.inl hl => by
    rw [st_ne x m b i hl, st_ne y m b i hl]
    exact hxy i hl
  | Or.inr hg => by
    have e : i = m := Nat.le_antisymm (Nat.le_of_lt_succ hi) hg
    rw [e, st_self, st_self])

/-- **Constructive search over the first m bits.** -/
theorem search : ∀ (m : Nat) (Q : (Nat → Bool) → Bool), Loc m Q → (∀ x, Q x = true) ∨ (∃ x, Q x = false)
  | 0, Q, hQ => match h : Q (fun _ => true) with
    | true => Or.inl (fun x => (hQ x _ (fun i hi => absurd hi (Nat.not_lt_zero i))).trans h)
    | false => Or.inr ⟨_, h⟩
  | m + 1, Q, hQ =>
    match search m (fun x => Q (st x m true)) (loc_st m Q hQ true),
        search m (fun x => Q (st x m false)) (loc_st m Q hQ false) with
    | Or.inl h1, Or.inl h0 => Or.inl (fun x => by
        have e : Q x = Q (st x m (x m)) := hQ _ _ (fun i _ => (st_same x m i).symm)
        rw [e]
        match hx : x m with
        | true => exact h1 x
        | false => exact h0 x)
    | Or.inr ⟨x, hx⟩, _ => Or.inr ⟨_, hx⟩
    | Or.inl _, Or.inr ⟨x, hx⟩ => Or.inr ⟨_, hx⟩

end LibAccBitSearch

#print axioms LibAccBitSearch.st_self
#print axioms LibAccBitSearch.st_ne
#print axioms LibAccBitSearch.st_same
#print axioms LibAccBitSearch.loc_st
#print axioms LibAccBitSearch.search
