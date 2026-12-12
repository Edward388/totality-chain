/-
  ym/LoopCert — T27, cycle 60 (general R×T certificates, step 5): the R×T loop meets every certificate once.
  The loop with corner 0 :: 0 :: r in the plane of directions 0, 1:
      bottom (x :: 0 :: r, 0), top (x :: T :: r, 0) for x < R;  left (0 :: y :: r, 1), right (R :: y :: r, 1) for y < T.
    cntL, cntL_append       counting links that satisfy a predicate
    cnt_upto_eq             #{y < T : y = j} = 1 for j < T
    loop_cert               the loop has exactly one link in certificate (i, j) for i < R, j < T
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.PlaqCert

namespace LoopCert

open YMChain LatList PlaqCert

def cntL {A : Type} (p : A → Bool) : List A → Nat
  | [] => 0
  | a :: l => (if p a = true then 1 else 0) + cntL p l

theorem cntL_append {A : Type} (p : A → Bool) : ∀ a b : List A, cntL p (a ++ b) = cntL p a + cntL p b
  | [], b => (Nat.zero_add _).symm
  | x :: a, b => by
    show (if p x = true then 1 else 0) + cntL p (a ++ b) = ((if p x = true then 1 else 0) + cntL p a) + cntL p b
    rw [cntL_append p a b, Nat.add_assoc]

theorem cntL_map {A B : Type} (p : B → Bool) (f : A → B) : ∀ l : List A, cntL p (l.map f) = cntL (fun a => p (f a)) l
  | [] => rfl
  | a :: l => by
    show (if p (f a) = true then 1 else 0) + cntL p (l.map f) = (if p (f a) = true then 1 else 0) + cntL (fun a => p (f a)) l
    rw [cntL_map p f l]

theorem cntL_false {A : Type} (p : A → Bool) (h : ∀ a, p a = false) : ∀ l : List A, cntL p l = 0
  | [] => rfl
  | a :: l => by
    show (if p a = true then 1 else 0) + cntL p l = 0
    rw [h a, cntL_false p h l]; rfl

theorem cnt_upto_zero (j : Nat) : ∀ T, T ≤ j → cntL (fun y => y == j) (upto T) = 0
  | 0, _ => rfl
  | T + 1, h => by
    show cntL (fun y => y == j) (upto T ++ [T]) = 0
    rw [cntL_append, cnt_upto_zero j T (Nat.le_of_succ_le h)]
    show 0 + ((if (T == j) = true then 1 else 0) + 0) = 0
    rw [show (T == j) = false from Bool.of_not_eq_true (fun e => by have q := Box3Area.beq_nat T j e; rw [← q] at h; exact Nat.lt_irrefl T h)]
    rfl

theorem cnt_upto_eq (j : Nat) : ∀ T, j + 1 ≤ T → cntL (fun y => y == j) (upto T) = 1
  | 0, h => nomatch h
  | T + 1, h => by
    show cntL (fun y => y == j) (upto T ++ [T]) = 1
    rw [cntL_append]
    rcases AnimalSum.le_succ_cases (j + 1) T h |>.imp Nat.succ.inj id with e | e
    · rw [e, cnt_upto_zero T T (Nat.le_refl T)]
      show 0 + ((if (T == T) = true then 1 else 0) + 0) = 1
      rw [SparseDot.beq_self]; rfl
    · rw [cnt_upto_eq j T e]
      show 1 + ((if (T == j) = true then 1 else 0) + 0) = 1
      rw [show (T == j) = false from Bool.of_not_eq_true (fun c => by have q := Box3Area.beq_nat T j c; rw [q] at e; exact Nat.lt_irrefl j e)]
      rfl

def loopL (R T : Nat) (r : List Nat) : List (List Nat × Nat) :=
  ((upto R).map (fun x => (x :: 0 :: r, 0)) ++ (upto R).map (fun x => (x :: T :: r, 0))) ++
  ((upto T).map (fun y => (0 :: y :: r, 1)) ++ (upto T).map (fun y => (R :: y :: r, 1)))

/-- **The R×T loop has exactly one link in certificate (i, j), for i < R, j < T.** -/
theorem loop_cert (R T i j : Nat) (r : List Nat) (hi : i + 1 ≤ R) (hj : j + 1 ≤ T) :
    cntL (fun l => certP i j l.1 l.2) (loopL R T r) = 1 := by
  rw [loopL, cntL_append, cntL_append, cntL_append, cntL_map, cntL_map, cntL_map, cntL_map]
  have eB : cntL (fun a => certP i j (a :: 0 :: r, 0).fst (a :: 0 :: r, 0).snd) (upto R) = 0 := cntL_false _ (fun _ => rfl) _
  have eT : cntL (fun a => certP i j (a :: T :: r, 0).fst (a :: T :: r, 0).snd) (upto R) = 0 := cntL_false _ (fun _ => rfl) _
  rw [eB, eT]
  show 0 + (cntL (fun y => certP i j (0 :: y :: r) 1) (upto T) + cntL (fun y => certP i j (R :: y :: r) 1) (upto T)) = 1
  rw [Nat.zero_add]
  have eL : cntL (fun y => certP i j (0 :: y :: r) 1) (upto T) = cntL (fun y => y == j) (upto T) := by
    show cntL (fun y => (Nat.ble 0 i && (y == j))) (upto T) = _
    rfl
  have eR : cntL (fun y => certP i j (R :: y :: r) 1) (upto T) = 0 := by
    apply cntL_false
    intro y
    show (Nat.ble R i && (c0 (y :: r) == j)) = false
    rw [show Nat.ble R i = false from Bool.of_not_eq_true (fun c => Nat.lt_irrefl i (Nat.le_trans hi (Box3Area.ble_le R i c)))]
    rfl
  rw [eL, eR, cnt_upto_eq j T hj]

end LoopCert

#print axioms LoopCert.cntL
#print axioms LoopCert.cntL_append
#print axioms LoopCert.cntL_map
#print axioms LoopCert.cntL_false
#print axioms LoopCert.cnt_upto_zero
#print axioms LoopCert.cnt_upto_eq
#print axioms LoopCert.loopL
#print axioms LoopCert.loop_cert
