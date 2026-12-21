/-
  lib/acc/AccMagQuery.lean — T46 shared library, P vs NP cell 5' route B2-1 (work/PNP_MAG.md): a satisfiability
  procedure for oracle formulas must query the oracle at 2^l points already for one oracle gate of fan-in l.
    miss         |Q| < 2^l ⇒ some string y of length l differs from every entry of Q (split Q by the first bit)
    query_lb     |Q| < 2^l ⇒ two oracles O0, O1 agree on every point of Q, the gate orc (x_0 … x_(l−1)) is never true
                 under O0 and is true for some x under O1
  So the ACC0-SAT decision of cell 3 (sat_dec) does not extend to oracle gates of fan-in N^ε by treating them as black
  boxes: the 2^(N^ε) queries are forced. This is the first exact statement of where the Williams method stops
  localizing.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMagLocal

namespace LibAccMagQuery
open Found.Pnp815 LibAccMagLocal

def beqB : List Bool → List Bool → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | a :: u, b :: v => (a == b) && beqB u v

theorem beqB_refl : ∀ u : List Bool, beqB u u = true
  | [] => rfl
  | a :: u => by show ((a == a) && beqB u u) = true; rw [beqB_refl u]; cases a <;> rfl

theorem beqB_eq : ∀ u v : List Bool, beqB u v = true → u = v
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | a :: u, b :: v, h => by
    have h' : ((a == b) && beqB u v) = true := h
    cases a <;> cases b
    · exact congrArg (false :: ·) (beqB_eq u v (by cases hh : beqB u v; rw [hh] at h'; exact nomatch h'; rfl))
    · exact nomatch h'
    · exact nomatch h'
    · exact congrArg (true :: ·) (beqB_eq u v (by cases hh : beqB u v; rw [hh] at h'; exact nomatch h'; rfl))

/-- every entry of Q differs from y. -/
def allNe (y : List Bool) : List (List Bool) → Bool
  | [] => true
  | q :: Q => !beqB y q && allNe y Q

/-- the tails of the entries of Q that start with b. -/
def tl (b : Bool) : List (List Bool) → List (List Bool)
  | [] => []
  | [] :: Q => tl b Q
  | (c :: q) :: Q => cond (c == b) (q :: tl b Q) (tl b Q)

theorem len_tl : ∀ Q : List (List Bool), (tl false Q).length + (tl true Q).length ≤ Q.length
  | [] => Nat.le_refl 0
  | [] :: Q => Nat.le_trans (len_tl Q) (Nat.le_succ _)
  | (c :: q) :: Q => by
    cases c with
    | false =>
      show (tl false Q).length + 1 + (tl true Q).length ≤ Q.length + 1
      exact Nat.le_trans (Nat.le_of_eq (Nat.add_right_comm _ _ _)) (Nat.succ_le_succ (len_tl Q))
    | true =>
      show (tl false Q).length + ((tl true Q).length + 1) ≤ Q.length + 1
      exact Nat.succ_le_succ (len_tl Q)

theorem allNe_step (b : Bool) (y : List Bool) : ∀ Q : List (List Bool), allNe y (tl b Q) = true → allNe (b :: y) Q = true
  | [], _ => rfl
  | [] :: Q, h => by show (!false && allNe (b :: y) Q) = true; exact allNe_step b y Q h
  | (c :: q) :: Q, h => by
    cases c <;> cases b
    · have h' : (!beqB y q && allNe y (tl false Q)) = true := h
      show (!beqB y q && allNe (false :: y) Q) = true
      cases hq : beqB y q
      · rw [hq] at h'; exact allNe_step false y Q h'
      · rw [hq] at h'; exact nomatch h'
    · show (!false && allNe (true :: y) Q) = true; exact allNe_step true y Q h
    · show (!false && allNe (false :: y) Q) = true; exact allNe_step false y Q h
    · have h' : (!beqB y q && allNe y (tl true Q)) = true := h
      show (!beqB y q && allNe (true :: y) Q) = true
      cases hq : beqB y q
      · rw [hq] at h'; exact allNe_step true y Q h'
      · rw [hq] at h'; exact nomatch h'

theorem lt_half (a b P : Nat) (h : a + b < P * 2) : a < P ∨ b < P :=
  match Nat.lt_or_ge a P with
  | Or.inl h1 => Or.inl h1
  | Or.inr h1 => Or.inr (match Nat.lt_or_ge b P with
    | Or.inl h2 => h2
    | Or.inr h2 => absurd h (Nat.not_lt_of_ge (Nat.le_trans (Nat.le_of_eq (by lib_nat)) (Nat.add_le_add h1 h2))))

/-- **A list of fewer than 2^l strings misses some string of length l.** -/
theorem miss : ∀ (l : Nat) (Q : List (List Bool)), Q.length < 2 ^ l → ∃ y : List Bool, y.length = l ∧ allNe y Q = true
  | 0, [], _ => ⟨[], rfl, rfl⟩
  | 0, _ :: _, h => absurd h (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.zero_le _)))
  | l + 1, Q, h =>
    match lt_half _ _ _ (Nat.lt_of_le_of_lt (len_tl Q) h) with
    | Or.inl h0 => match miss l (tl false Q) h0 with
      | ⟨y, hy, hn⟩ => ⟨false :: y, congrArg (· + 1) hy, allNe_step false y Q hn⟩
    | Or.inr h1 => match miss l (tl true Q) h1 with
      | ⟨y, hy, hn⟩ => ⟨true :: y, congrArg (· + 1) hy, allNe_step true y Q hn⟩

/-- the oracles agree on every point of Q. -/
def agreeL (O0 O1 : List Bool → Bool) : List (List Bool) → Bool
  | [] => true
  | q :: Q => (O0 q == O1 q) && agreeL O0 O1 Q

theorem agree_of_ne (y : List Bool) : ∀ Q, allNe y Q = true → agreeL (fun _ => false) (beqB y) Q = true
  | [], _ => rfl
  | q :: Q, h => by
    have h' : (!beqB y q && allNe y Q) = true := h
    show ((false == beqB y q) && agreeL (fun _ => false) (beqB y) Q) = true
    cases hq : beqB y q
    · rw [hq] at h'; exact agree_of_ne y Q h'
    · rw [hq] at h'; exact nomatch h'

def getF : List Bool → Nat → Bool
  | [], _ => false
  | b :: _, 0 => b
  | _ :: y, i + 1 => getF y i

theorem blk_shift (x : Nat → Bool) : ∀ l o, blk x (o + 1) l = blk (fun i => x (i + 1)) o l
  | 0, _ => rfl
  | l + 1, o => congrArg (x (o + 1) :: ·) (blk_shift x l (o + 1))

theorem blk_congr (x x' : Nat → Bool) (h : ∀ i, x i = x' i) : ∀ l o, blk x o l = blk x' o l
  | 0, _ => rfl
  | l + 1, o => by show x o :: blk x (o + 1) l = x' o :: blk x' (o + 1) l; rw [h o, blk_congr x x' h l (o + 1)]

theorem blk_get : ∀ y : List Bool, blk (getF y) 0 y.length = y
  | [] => rfl
  | b :: y => by
    show b :: blk (getF (b :: y)) (0 + 1) y.length = b :: y
    rw [blk_shift]
    exact congrArg (b :: ·) ((blk_congr (fun i => getF (b :: y) (i + 1)) (getF y) (fun _ => rfl) y.length 0).trans (blk_get y))

/-- **Query lower bound for one oracle gate of fan-in l.** -/
theorem query_lb (l : Nat) (Q : List (List Bool)) (hQ : Q.length < 2 ^ l) :
    ∃ O1 : List Bool → Bool, agreeL (fun _ => false) O1 Q = true ∧
      (∀ x, evO (fun _ => false) x (.orc (varsF 0 l)) = false) ∧ (∃ x, evO O1 x (.orc (varsF 0 l)) = true) :=
  match miss l Q hQ with
  | ⟨y, hy, hn⟩ => ⟨beqB y, agree_of_ne y Q hn, fun _ => rfl, ⟨getF y, by
      show beqB y (valO (beqB y) (getF y) (varsF 0 l)) = true
      rw [val_vars, ← hy, blk_get]
      exact beqB_refl y⟩⟩

end LibAccMagQuery

#print axioms LibAccMagQuery.beqB_refl
#print axioms LibAccMagQuery.beqB_eq
#print axioms LibAccMagQuery.len_tl
#print axioms LibAccMagQuery.allNe_step
#print axioms LibAccMagQuery.lt_half
#print axioms LibAccMagQuery.miss
#print axioms LibAccMagQuery.agree_of_ne
#print axioms LibAccMagQuery.blk_shift
#print axioms LibAccMagQuery.blk_congr
#print axioms LibAccMagQuery.blk_get
#print axioms LibAccMagQuery.query_lb
