/-
  HodgeChain.lean
  Hodge classes of Fermat varieties, counted by characters (T41).

  Lean 4 core plus FTAChain (Dv, nadd_assoc). Proofs are hand-written terms and rewriting;
  no omega / simp / ring / decide / norm_num / linarith. Concrete counts use `rfl`.

  The Fermat variety X_m^n : x_0^m + … + x_{n+1}^m = 0 (n = 2p even). Its primitive middle
  cohomology splits into lines V(a), one for each character a = (a_0, …, a_{n+1}) with
  1 ≤ a_i ≤ m−1 and Σ a_i ≡ 0 (mod m) (Shioda). V(a) consists of Hodge classes iff
  Σ_i ⟨t a_i⟩ = (p+1) m for every unit t mod m, ⟨x⟩ = x mod m. A character that splits into
  pairs {b, m−b} is the class of a linear subspace (Shioda, Ran).

  Proved here:
    dv_between         m ∣ s and 0 < s < 2m  ⇒  s = m
    paired_sum         a list of pairs (x, y) with 0 < x + y < 2m and m ∣ x + y has
                       Σ (x + y) = (number of pairs) · m — for every m and every length:
                       after scaling by a unit t, a paired character of X_m^{2p} has
                       Σ ⟨t a_i⟩ = (p+1) m, i.e. it is a Hodge character
    count_*            the number of characters, of Hodge characters and of paired Hodge
                       characters for (m, n) = (3,2), (4,2), (5,2), (6,2), (7,2), (3,4), (4,4),
                       (5,4) (rfl; the same numbers as NUMERIC_HODGE.txt).
                       Quartic surface: 21 characters, 19 Hodge, all paired (Picard number
                       19 + 1 = 20); sextic surface: 85 Hodge, 61 paired (lines do not
                       span; the other 24 are the standard characters of NUMERIC_HODGE.txt)
-/
import FTAChain

namespace HodgeChain
open FTAChain

/-! ## Paired characters satisfy the Hodge condition, every m, every dimension -/

theorem dv_between (m s : Nat) (h : Dv m s) (h0 : 0 < s) (h2 : s < m + m) : s = m := by
  cases h with
  | intro q hq =>
    cases q with
    | zero =>
      rw [hq, Nat.zero_mul] at h0
      exact absurd h0 (Nat.lt_irrefl 0)
    | succ q =>
      cases q with
      | zero => rw [hq, Nat.one_mul]
      | succ k =>
        have e : (k + 1 + 1) * m = k * m + (m + m) := by
          rw [Nat.succ_mul, Nat.succ_mul, nadd_assoc]
        rw [hq, e] at h2
        exact absurd (Nat.lt_of_lt_of_le h2 (Nat.le_add_left (m + m) (k * m))) (Nat.lt_irrefl _)

def pairSum : List (Nat × Nat) → Nat
  | [] => 0
  | q :: l => q.1 + q.2 + pairSum l

def GoodPairs (m : Nat) : List (Nat × Nat) → Prop
  | [] => True
  | q :: l => (Dv m (q.1 + q.2) ∧ 0 < q.1 + q.2 ∧ q.1 + q.2 < m + m) ∧ GoodPairs m l

theorem paired_sum (m : Nat) : ∀ l : List (Nat × Nat), GoodPairs m l → pairSum l = l.length * m
  | [] => fun _ => (Nat.zero_mul m).symm
  | q :: l => fun h => by
    show q.1 + q.2 + pairSum l = (l.length + 1) * m
    rw [dv_between m _ h.1.1 h.1.2.1 h.1.2.2, paired_sum m l h.2, Nat.succ_mul, nadd_comm m]

/-! ## Finite counts -/

/-- Lists of length L over 1..m−1. -/
def tuples (m : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | L + 1 => (tuples m L).flatMap (fun a => (List.range (m - 1)).map (fun x => (x + 1) :: a))

def lsum : List Nat → Nat
  | [] => 0
  | x :: l => x + lsum l

/-- Characters of X_m^n: tuples of length n + 2 with Σ a_i ≡ 0. -/
def chars (m n : Nat) : List (List Nat) :=
  (tuples m (n + 2)).filter (fun a => Nat.beq (lsum a % m) 0)

def units (m : Nat) : List Nat := (List.range m).filter (fun t => Nat.beq (Nat.gcd t m) 1)

def hodgeB (m p : Nat) (a : List Nat) : Bool :=
  (units m).all (fun t => Nat.beq (lsum (a.map (fun x => t * x % m))) ((p + 1) * m))

/-- Remove the first occurrence of x. -/
def erase1 (x : Nat) : List Nat → Option (List Nat)
  | [] => none
  | y :: l => if Nat.beq x y then some l else (erase1 x l).map (fun r => y :: r)

/-- Splits into pairs {b, m − b}. -/
def pairedB (m : Nat) : Nat → List Nat → Bool
  | 0, _ => false
  | _, [] => true
  | f + 1, b :: l => match erase1 (m - b) l with
    | some r => pairedB m f r
    | none => false

def counts (m n : Nat) : Nat × Nat × Nat :=
  let C := chars m n
  let B := C.filter (hodgeB m (n / 2))
  (C.length, B.length, (B.filter (pairedB m (n + 2))).length)

theorem count_3_2 : counts 3 2 = (6, 6, 6) := rfl
theorem count_4_2 : counts 4 2 = (21, 19, 19) := rfl
theorem count_5_2 : counts 5 2 = (52, 36, 36) := rfl
set_option maxRecDepth 100000 in
theorem count_6_2 : counts 6 2 = (105, 85, 61) := rfl
set_option maxRecDepth 100000 in
theorem count_7_2 : counts 7 2 = (186, 90, 90) := rfl
theorem count_3_4 : counts 3 4 = (22, 20, 20) := rfl
set_option maxRecDepth 100000 in
theorem count_4_4 : counts 4 4 = (183, 141, 141) := rfl
set_option maxRecDepth 100000 in
theorem count_5_4 : counts 5 4 = (820, 400, 400) := rfl

end HodgeChain

#print axioms HodgeChain.dv_between
#print axioms HodgeChain.paired_sum
#print axioms HodgeChain.count_3_2
#print axioms HodgeChain.count_4_2
#print axioms HodgeChain.count_5_2
#print axioms HodgeChain.count_6_2
#print axioms HodgeChain.count_7_2
#print axioms HodgeChain.count_3_4
#print axioms HodgeChain.count_4_4
#print axioms HodgeChain.count_5_4
