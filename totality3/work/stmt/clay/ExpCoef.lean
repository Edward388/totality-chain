/-
  stmt/clay/ExpCoef — T45C-b3: the t^a coefficient of an entry of exp_k(tX) (stmt/clay/GaugeGrp.expT) is
  (X^a)_ij / a! for a ≤ k and 0 for a > k (coef_expT_re, coef_expT_im).  List.range is identified with the
  recursive list rngL (range_eq, through List.range.loop), so no list lemma of the core library is used.
  Lean 4 core only, no axioms.
-/
import stmt.clay.CoefT

namespace Open.YangMillsC.ExpCoef

open LibRat Open.YangMills Open.YangMillsC Open.YangMillsC.CoefT LibRing

/-- 0, 1, ..., n - 1 -/
def rngL : Nat → List Nat
  | 0 => []
  | n + 1 => rngL n ++ [n]

theorem app_assoc {α : Type} : ∀ (a b c : List α), (a ++ b) ++ c = a ++ (b ++ c)
  | [], _, _ => rfl
  | x :: a, b, c => congrArg (List.cons x) (app_assoc a b c)

theorem app_nil {α : Type} : ∀ (a : List α), a ++ [] = a
  | [] => rfl
  | x :: a => congrArg (List.cons x) (app_nil a)

theorem loop_eq : ∀ (n : Nat) (acc : List Nat), List.range.loop n acc = rngL n ++ acc
  | 0, acc => rfl
  | n + 1, acc => by
    show List.range.loop n (n :: acc) = (rngL n ++ [n]) ++ acc
    rw [loop_eq n (n :: acc), app_assoc]; rfl

theorem range_eq (n : Nat) : List.range n = rngL n := (loop_eq n []).trans (app_nil _)

theorem map_app {α β : Type} (g : α → β) : ∀ (a b : List α), (a ++ b).map g = a.map g ++ b.map g
  | [], _ => rfl
  | x :: a, b => congrArg (List.cons (g x)) (map_app g a b)

theorem len_rep : ∀ n : Nat, (List.replicate n 0).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (len_rep n)

theorem ble_split (a : Nat) : ∀ k : Nat, Nat.ble a k = (Nat.blt a k || Nat.beq a k) := by
  induction a with
  | zero => intro k; cases k <;> rfl
  | succ a ih => intro k; cases k with
    | zero => rfl
    | succ k => exact ih k

theorem beq_symm (a : Nat) : ∀ k : Nat, Nat.beq k a = Nat.beq a k := by
  induction a with
  | zero => intro k; cases k <;> rfl
  | succ a ih => intro k; cases k with
    | zero => rfl
    | succ k => exact ih k

theorem blt_self : ∀ k : Nat, Nat.blt k k = false
  | 0 => rfl
  | k + 1 => blt_self k

/-- the terms c_n t^n for n < k -/
def ser (c : Nat → Q) (k : Nat) : MP := (rngL k).map (fun n => (c n, List.replicate n 0))

theorem coef_one (c : Q) (n a : Nat) : coefT a [(c, List.replicate n 0)] = cond (Nat.beq a n) c zeroQ := by
  show ratR.add (cond (Nat.beq (List.replicate n 0).length a) c zeroQ) ratR.zero = _
  rw [len_rep, beq_symm]
  cases Nat.beq a n with
  | true => show ratR.add c ratR.zero = c; lib_ring
  | false => show ratR.add ratR.zero ratR.zero = ratR.zero; lib_ring

/-- **the coefficients of a truncated series**: t^a has c_a when a < k, else 0 -/
theorem coef_ser (c : Nat → Q) (a : Nat) : ∀ k, coefT a (ser c k) = cond (Nat.blt a k) (c a) zeroQ
  | 0 => by show coefT a [] = cond (Nat.blt a 0) (c a) zeroQ; cases a <;> rfl
  | k + 1 => by
    show coefT a ((rngL k ++ [k]).map (fun n => (c n, List.replicate n 0))) = cond (Nat.ble a k) (c a) zeroQ
    rw [map_app]
    show coefT a (mpAdd (ser c k) [(c k, List.replicate k 0)]) = _
    rw [coefT_add, coef_ser c a k, ble_split]
    show ratR.add (cond (Nat.blt a k) (c a) zeroQ) (coefT a [(c k, List.replicate k 0)]) = _
    rw [coef_one]
    cases hb : Nat.blt a k with
    | true =>
      cases he : Nat.beq a k with
      | true =>
        rw [Nat.eq_of_beq_eq_true he, blt_self] at hb; exact Bool.noConfusion hb
      | false => show ratR.add (c a) ratR.zero = c a; lib_ring
    | false =>
      cases he : Nat.beq a k with
      | true => rw [Nat.eq_of_beq_eq_true he]; show ratR.add ratR.zero (c k) = c k; lib_ring
      | false => show ratR.add ratR.zero ratR.zero = ratR.zero; lib_ring

/-- **coefficients of exp_k(tX)**, real parts: (X^a)_ij / a! for a ≤ k, else 0 -/
theorem coef_expT_re (N : Nat) (X : LM) (k a i j : Nat) :
    coefT a (expT N X k i j).1 = cond (Nat.ble a k) (qdiv (lmPow N X a i j).1 (qN (factN a))) zeroQ := by
  show coefT a ((List.range (k + 1)).map (fun n => (qdiv (lmPow N X n i j).1 (qN (factN n)), List.replicate n 0))) = _
  rw [range_eq]
  exact coef_ser (fun n => qdiv (lmPow N X n i j).1 (qN (factN n))) a (k + 1)

/-- imaginary parts -/
theorem coef_expT_im (N : Nat) (X : LM) (k a i j : Nat) :
    coefT a (expT N X k i j).2 = cond (Nat.ble a k) (qdiv (lmPow N X a i j).2 (qN (factN a))) zeroQ := by
  show coefT a ((List.range (k + 1)).map (fun n => (qdiv (lmPow N X n i j).2 (qN (factN n)), List.replicate n 0))) = _
  rw [range_eq]
  exact coef_ser (fun n => qdiv (lmPow N X n i j).2 (qN (factN n))) a (k + 1)

end Open.YangMillsC.ExpCoef

#print axioms Open.YangMillsC.ExpCoef.app_assoc
#print axioms Open.YangMillsC.ExpCoef.app_nil
#print axioms Open.YangMillsC.ExpCoef.loop_eq
#print axioms Open.YangMillsC.ExpCoef.range_eq
#print axioms Open.YangMillsC.ExpCoef.map_app
#print axioms Open.YangMillsC.ExpCoef.len_rep
#print axioms Open.YangMillsC.ExpCoef.ble_split
#print axioms Open.YangMillsC.ExpCoef.beq_symm
#print axioms Open.YangMillsC.ExpCoef.blt_self
#print axioms Open.YangMillsC.ExpCoef.coef_one
#print axioms Open.YangMillsC.ExpCoef.coef_ser
#print axioms Open.YangMillsC.ExpCoef.coef_expT_re
#print axioms Open.YangMillsC.ExpCoef.coef_expT_im
