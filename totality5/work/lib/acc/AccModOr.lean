/-
  lib/acc/AccModOr.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 131: an exact depth-2 lower
  bound. If a GF(2) sum of OR gates over the first n+1 variables, plus a constant, equals AND_{n+1}, then there are at
  least 2^n OR gates (mod2_or_lb). Proof by splitting on the last variable: setting it to 1 and to 0 shows that both
  the gates that read it and the gates that do not each represent AND_n with a constant (stepW, stepO), so the count
  doubles. Matches the exact counts of round 130 (2^n − 1 with the free constant): MOD_2 over OR needs exponentially
  many gates for AND, so wall W33 lies in the MOD_6 layer, not in depth 2 over one prime.
    orS, andN, sm, Rep, st, fW, fO, pc, st_lt, st_self, orS_congr, andN_congr, orS_st, andN_st, len_split,
    xa, xb, sm_split, sm_O, sm_Wt, sm_Wf, bW, bO, stepW, stepO, mod2_or_lb
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccModFlip

namespace LibAccModOr
open LibAccModFlip

/-- OR of the variables i < k with S i. -/
def orS (S x : Nat → Bool) : Nat → Bool
  | 0 => false
  | k + 1 => (S k && x k) || orS S x k

def andN (x : Nat → Bool) : Nat → Bool
  | 0 => true
  | k + 1 => x k && andN x k

/-- GF(2) sum of the OR gates over the first k variables. -/
def sm (x : Nat → Bool) (k : Nat) : List (Nat → Bool) → Bool
  | [] => false
  | S :: l => xor (orS S x k) (sm x k l)

def Rep (k : Nat) (gs : List (Nat → Bool)) (c : Bool) : Prop := ∀ x, xor (sm x k gs) c = andN x k

def st (x : Nat → Bool) (m : Nat) (b : Bool) : Nat → Bool := fun i =>
  match Nat.beq i m with
  | true => b
  | false => x i

def fW (m : Nat) : List (Nat → Bool) → List (Nat → Bool)
  | [] => []
  | S :: l => match S m with
    | true => S :: fW m l
    | false => fW m l

def fO (m : Nat) : List (Nat → Bool) → List (Nat → Bool)
  | [] => []
  | S :: l => match S m with
    | true => fO m l
    | false => S :: fO m l

def pc : List (Nat → Bool) → Bool
  | [] => false
  | _ :: l => !pc l

theorem st_lt (x : Nat → Bool) (m : Nat) (b : Bool) (i : Nat) (h : i < m) : st x m b i = x i := by
  show (match Nat.beq i m with | true => b | false => x i) = x i
  rw [beq_lt i m h]

theorem st_self (x : Nat → Bool) (m : Nat) (b : Bool) : st x m b m = b := by
  show (match Nat.beq m m with | true => b | false => x m) = b
  rw [beq_self m]

theorem orS_congr (S x y : Nat → Bool) : ∀ k, (∀ i, i < k → x i = y i) → orS S x k = orS S y k
  | 0, _ => rfl
  | k + 1, h => by
    show ((S k && x k) || orS S x k) = ((S k && y k) || orS S y k)
    rw [h k (Nat.lt_succ_self k), orS_congr S x y k (fun i hi => h i (Nat.lt_succ_of_lt hi))]

theorem andN_congr (x y : Nat → Bool) : ∀ k, (∀ i, i < k → x i = y i) → andN x k = andN y k
  | 0, _ => rfl
  | k + 1, h => by
    show (x k && andN x k) = (y k && andN y k)
    rw [h k (Nat.lt_succ_self k), andN_congr x y k (fun i hi => h i (Nat.lt_succ_of_lt hi))]

theorem orS_st (S x : Nat → Bool) (m : Nat) (b : Bool) : orS S (st x m b) (m + 1) = ((S m && b) || orS S x m) := by
  show ((S m && st x m b m) || orS S (st x m b) m) = ((S m && b) || orS S x m)
  rw [st_self, orS_congr S (st x m b) x m (fun i hi => st_lt x m b i hi)]

theorem andN_st (x : Nat → Bool) (m : Nat) (b : Bool) : andN (st x m b) (m + 1) = (b && andN x m) := by
  show (st x m b m && andN (st x m b) m) = (b && andN x m)
  rw [st_self, andN_congr (st x m b) x m (fun i hi => st_lt x m b i hi)]

theorem len_split (m : Nat) : ∀ gs : List (Nat → Bool), (fO m gs).length + (fW m gs).length = gs.length
  | [] => rfl
  | S :: l => by
    match h : S m with
    | true =>
      have e1 : fO m (S :: l) = fO m l := by
        show (match S m with | true => fO m l | false => S :: fO m l) = fO m l
        rw [h]
      have e2 : fW m (S :: l) = S :: fW m l := by
        show (match S m with | true => S :: fW m l | false => fW m l) = S :: fW m l
        rw [h]
      rw [e1, e2]
      show (fO m l).length + ((fW m l).length + 1) = l.length + 1
      rw [← len_split m l]
      rfl
    | false =>
      have e1 : fO m (S :: l) = S :: fO m l := by
        show (match S m with | true => fO m l | false => S :: fO m l) = S :: fO m l
        rw [h]
      have e2 : fW m (S :: l) = fW m l := by
        show (match S m with | true => S :: fW m l | false => fW m l) = fW m l
        rw [h]
      rw [e1, e2]
      show ((fO m l).length + 1) + (fW m l).length = l.length + 1
      rw [← len_split m l]
      exact Nat.succ_add _ _

theorem xa (a p q : Bool) : xor a (xor p q) = xor p (xor a q) := by
  cases a <;> cases p <;> cases q <;> rfl

theorem xb (a p q : Bool) : xor a (xor p q) = xor (xor a p) q := by
  cases a <;> cases p <;> cases q <;> rfl

theorem sm_split (x : Nat → Bool) (k m : Nat) : ∀ gs, sm x k gs = xor (sm x k (fO m gs)) (sm x k (fW m gs))
  | [] => rfl
  | S :: l => by
    show xor (orS S x k) (sm x k l) = xor (sm x k (fO m (S :: l))) (sm x k (fW m (S :: l)))
    rw [sm_split x k m l]
    match h : S m with
    | true =>
      have e1 : fO m (S :: l) = fO m l := by
        show (match S m with | true => fO m l | false => S :: fO m l) = fO m l
        rw [h]
      have e2 : fW m (S :: l) = S :: fW m l := by
        show (match S m with | true => S :: fW m l | false => fW m l) = S :: fW m l
        rw [h]
      rw [e1, e2]
      exact xa _ _ _
    | false =>
      have e1 : fO m (S :: l) = S :: fO m l := by
        show (match S m with | true => fO m l | false => S :: fO m l) = S :: fO m l
        rw [h]
      have e2 : fW m (S :: l) = fW m l := by
        show (match S m with | true => S :: fW m l | false => fW m l) = fW m l
        rw [h]
      rw [e1, e2]
      exact xb _ _ _

theorem sm_O (x : Nat → Bool) (m : Nat) (b : Bool) :
    ∀ gs, sm (st x m b) (m + 1) (fO m gs) = sm x m (fO m gs)
  | [] => rfl
  | S :: l => by
    match h : S m with
    | true =>
      have e1 : fO m (S :: l) = fO m l := by
        show (match S m with | true => fO m l | false => S :: fO m l) = fO m l
        rw [h]
      rw [e1]
      exact sm_O x m b l
    | false =>
      have e1 : fO m (S :: l) = S :: fO m l := by
        show (match S m with | true => fO m l | false => S :: fO m l) = S :: fO m l
        rw [h]
      rw [e1]
      show xor (orS S (st x m b) (m + 1)) (sm (st x m b) (m + 1) (fO m l)) = xor (orS S x m) (sm x m (fO m l))
      rw [orS_st, h, sm_O x m b l]
      rfl

theorem sm_Wt (x : Nat → Bool) (m : Nat) : ∀ gs, sm (st x m true) (m + 1) (fW m gs) = pc (fW m gs)
  | [] => rfl
  | S :: l => by
    match h : S m with
    | true =>
      have e2 : fW m (S :: l) = S :: fW m l := by
        show (match S m with | true => S :: fW m l | false => fW m l) = S :: fW m l
        rw [h]
      rw [e2]
      show xor (orS S (st x m true) (m + 1)) (sm (st x m true) (m + 1) (fW m l)) = !pc (fW m l)
      rw [orS_st, h, sm_Wt x m l]
      cases pc (fW m l) <;> rfl
    | false =>
      have e2 : fW m (S :: l) = fW m l := by
        show (match S m with | true => S :: fW m l | false => fW m l) = fW m l
        rw [h]
      rw [e2]
      exact sm_Wt x m l

theorem sm_Wf (x : Nat → Bool) (m : Nat) : ∀ gs, sm (st x m false) (m + 1) (fW m gs) = sm x m (fW m gs)
  | [] => rfl
  | S :: l => by
    match h : S m with
    | true =>
      have e2 : fW m (S :: l) = S :: fW m l := by
        show (match S m with | true => S :: fW m l | false => fW m l) = S :: fW m l
        rw [h]
      rw [e2]
      show xor (orS S (st x m false) (m + 1)) (sm (st x m false) (m + 1) (fW m l)) = xor (orS S x m) (sm x m (fW m l))
      rw [orS_st, h, sm_Wf x m l]
      rfl
    | false =>
      have e2 : fW m (S :: l) = fW m l := by
        show (match S m with | true => S :: fW m l | false => fW m l) = fW m l
        rw [h]
      rw [e2]
      exact sm_Wf x m l

theorem bW (o p c w a : Bool) : xor (xor o p) c = a → xor (xor o w) c = false → xor w p = a := by
  cases o <;> cases p <;> cases c <;> cases w <;> cases a <;> decide

theorem bO (o p c a : Bool) : xor (xor o p) c = a → xor o (xor p c) = a := by
  cases o <;> cases p <;> cases c <;> cases a <;> decide

theorem stepW (m : Nat) (gs : List (Nat → Bool)) (c : Bool) (h : Rep (m + 1) gs c) : Rep m (fW m gs) (pc (fW m gs)) :=
  fun x => by
    have h1 := h (st x m true)
    have h0 := h (st x m false)
    rw [sm_split _ _ m, sm_O, sm_Wt, andN_st] at h1
    rw [sm_split _ _ m, sm_O, sm_Wf, andN_st] at h0
    exact bW _ _ _ _ _ h1 h0

theorem stepO (m : Nat) (gs : List (Nat → Bool)) (c : Bool) (h : Rep (m + 1) gs c) :
    Rep m (fO m gs) (xor (pc (fW m gs)) c) := fun x => by
  have h1 := h (st x m true)
  rw [sm_split _ _ m, sm_O, sm_Wt, andN_st] at h1
  exact bO _ _ _ _ h1

/-- **MOD_2 over OR needs 2^n gates for AND_{n+1}.** -/
theorem mod2_or_lb : ∀ n (gs : List (Nat → Bool)) (c : Bool), Rep (n + 1) gs c → 2 ^ n ≤ gs.length
  | 0, [], c, h => absurd ((h (fun _ => true)).symm.trans (h (fun _ => false))) (by decide)
  | 0, _ :: l, _, _ => Nat.succ_le_succ (Nat.zero_le l.length)
  | n + 1, gs, c, h => by
    have hO := mod2_or_lb n (fO (n + 1) gs) _ (stepO (n + 1) gs c h)
    have hW := mod2_or_lb n (fW (n + 1) gs) _ (stepW (n + 1) gs c h)
    show 2 ^ n * 2 ≤ gs.length
    rw [Nat.mul_two, ← len_split (n + 1) gs]
    exact Nat.add_le_add hO hW

end LibAccModOr

#print axioms LibAccModOr.st_lt
#print axioms LibAccModOr.st_self
#print axioms LibAccModOr.orS_congr
#print axioms LibAccModOr.andN_congr
#print axioms LibAccModOr.orS_st
#print axioms LibAccModOr.andN_st
#print axioms LibAccModOr.len_split
#print axioms LibAccModOr.xa
#print axioms LibAccModOr.xb
#print axioms LibAccModOr.sm_split
#print axioms LibAccModOr.sm_O
#print axioms LibAccModOr.sm_Wt
#print axioms LibAccModOr.sm_Wf
#print axioms LibAccModOr.bW
#print axioms LibAccModOr.bO
#print axioms LibAccModOr.stepW
#print axioms LibAccModOr.stepO
#print axioms LibAccModOr.mod2_or_lb
