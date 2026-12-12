/-
  ym/DegIdx — T27, cycle 66 (link degree, step 1): the dense degree vector entrywise.
    gt v i          the i-th entry (0 past the end)
    allLe_of_gt     (∀ i, gt v i ≤ D) ⇒ allLe v D
    gt_zadd, gt_nzv
    cntQ i P        #{q ∈ P : gt q i ≠ 0}
    gt_degV         gt (degV P) i = cntQ i P
    deg_of_cnt      (∀ i, cntQ i P ≤ D) ⇒ allLe (degV P) D
    gt_indV         gt (indV 0 L S) i = cntN i S for i < L (and 0 beyond)
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.PlaqSize

namespace DegIdx

open GKS AnimalDeg SparseDot

def gt : List Nat → Nat → Nat
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: l, i + 1 => gt l i

theorem allLe_of_gt (D : Nat) : ∀ v : List Nat, (∀ i, gt v i ≤ D) → allLe v D
  | [], _ => trivial
  | _ :: v, h => ⟨h 0, allLe_of_gt D v (fun i => h (i + 1))⟩

theorem gt_zadd : ∀ (a b : List Nat) (i : Nat), gt (zadd a b) i = gt a i + gt b i
  | [], _, _ => (Nat.zero_add _).symm
  | _ :: _, [], 0 => rfl
  | _ :: _, [], _ + 1 => rfl
  | _ :: _, _ :: _, 0 => rfl
  | _ :: a, _ :: b, i + 1 => gt_zadd a b i

theorem gt_nzv : ∀ (q : List Nat) (i : Nat), gt (nzv q) i = if gt q i = 0 then 0 else 1
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: q, i + 1 => gt_nzv q i

def cntQ (i : Nat) : List (List Nat) → Nat
  | [] => 0
  | q :: P => (if gt q i = 0 then 0 else 1) + cntQ i P

theorem gt_degV (i : Nat) : ∀ P : List (List Nat), gt (degV P) i = cntQ i P
  | [] => by cases i <;> rfl
  | q :: P => by
    show gt (zadd (nzv q) (degV P)) i = (if gt q i = 0 then 0 else 1) + cntQ i P
    rw [gt_zadd, gt_nzv, gt_degV i P]

/-- **Entrywise degree bounds give the dense degree hypothesis.** -/
theorem deg_of_cnt (P : List (List Nat)) (D : Nat) (h : ∀ i, cntQ i P ≤ D) : allLe (degV P) D :=
  allLe_of_gt D _ (fun i => by rw [gt_degV]; exact h i)

theorem gt_indV : ∀ (L k i : Nat) (S : List Nat), i + 1 ≤ L → gt (indV k L S) i = cntN (k + i) S
  | 0, _, _, _, h => nomatch h
  | L + 1, k, 0, S, _ => rfl
  | L + 1, k, i + 1, S, h => by
    show gt (indV (k + 1) L S) i = cntN (k + (i + 1)) S
    rw [gt_indV L (k + 1) i S (Nat.le_of_succ_le_succ h), show k + 1 + i = k + (i + 1) by lib_nat]

theorem gt_indV_out : ∀ (L k i : Nat) (S : List Nat), L ≤ i → gt (indV k L S) i = 0
  | 0, _, i, _, _ => by cases i <;> rfl
  | L + 1, k, 0, S, h => nomatch h
  | L + 1, k, i + 1, S, h => gt_indV_out L (k + 1) i S (Nat.le_of_succ_le_succ h)

end DegIdx

#print axioms DegIdx.gt
#print axioms DegIdx.allLe_of_gt
#print axioms DegIdx.gt_zadd
#print axioms DegIdx.gt_nzv
#print axioms DegIdx.cntQ
#print axioms DegIdx.gt_degV
#print axioms DegIdx.deg_of_cnt
#print axioms DegIdx.gt_indV
#print axioms DegIdx.gt_indV_out
