/-
  T330 piece 2587. found/Pnp2587 -- W53 attack (f), step f3a: F_3, characters and orthogonality.
  F3 is the field with three elements (z, o, t = 0, 1, 2). For a mask m, chi m x n = prod_{j<n, m_j and x_j} t,
  which is (-1)^{|m and x|} (chi_nz: never zero). sumC f k x sums f over the 2^k ways to change the first k
  coordinates of x. Orthogonality: if some j < n has m_j = true, the sum of chi m over the cube is zero (sum_chi).
  The AND indicator sums to one (sum_and). Hence if AND_n equals sum_i c_i chi_{m_i} on all inputs, every mask U
  that differs (below n) from all the m_i gives a contradiction (no_sparse): the U-coefficient of AND is
  chi_U(1^n), nonzero, while every chi_{m_i} is orthogonal to chi_U.
    * F3, add, mul, neg, ring lemmas, bit, sgn, chi, chi_nz, chi_congr, sgn_xor, m4, xa, chi_mul, Ext, sumC, sumC_congr,
      sumC_ext, sumC_add, sumC_mul, sumC_neg, beq_ne', upd_comm, sumC_upd, upd_self, sum_zero, upd_at, upd_ne, chi_low,
      neg_mulR, chi_flip, ext_chi, sum_chi, and_congr, lowT, blt_t, blt_f, and_false_at, sum_and_k, sum_and, evalL,
      sumC_zero, term_split, sum_evalL, and_chi, no_sparse.
  CIC dependence: none.
-/
import found.Pnp2582
namespace Found.Pnp2587
set_option autoImplicit false
open Found.Pnp2577 (upd)

inductive F3 where
  | z : F3
  | o : F3
  | t : F3

open F3

def add : F3 -> F3 -> F3
  | z, b => b
  | o, z => o
  | o, o => t
  | o, t => z
  | t, z => t
  | t, o => z
  | t, t => o

def mul : F3 -> F3 -> F3
  | z, _ => z
  | o, b => b
  | t, z => z
  | t, o => t
  | t, t => o

def neg : F3 -> F3
  | z => z
  | o => t
  | t => o

theorem add_comm (a b : F3) : add a b = add b a := by cases a <;> cases b <;> rfl
theorem add_assoc (a b c : F3) : add (add a b) c = add a (add b c) := by cases a <;> cases b <;> cases c <;> rfl
theorem mul_comm (a b : F3) : mul a b = mul b a := by cases a <;> cases b <;> rfl
theorem mul_assoc (a b c : F3) : mul (mul a b) c = mul a (mul b c) := by cases a <;> cases b <;> cases c <;> rfl
theorem distL (a b c : F3) : mul a (add b c) = add (mul a b) (mul a c) := by cases a <;> cases b <;> cases c <;> rfl
theorem distR (a b c : F3) : mul (add a b) c = add (mul a c) (mul b c) := by cases a <;> cases b <;> cases c <;> rfl
theorem zero_add (a : F3) : add z a = a := rfl
theorem add_zero (a : F3) : add a z = a := by cases a <;> rfl
theorem mul_zero (a : F3) : mul a z = z := by cases a <;> rfl
theorem zero_mul (a : F3) : mul z a = z := rfl
theorem one_mul (a : F3) : mul o a = a := rfl
theorem mul_one (a : F3) : mul a o = a := by cases a <;> rfl
theorem add_neg (a : F3) : add a (neg a) = z := by cases a <;> rfl
theorem neg_mul (a b : F3) : mul a (neg b) = neg (mul a b) := by cases a <;> cases b <;> rfl
theorem neg_add (a b : F3) : neg (add a b) = add (neg a) (neg b) := by cases a <;> cases b <;> rfl

def bit (b : Bool) : F3 := cond b o z

def sgn (b : Bool) : F3 := cond b t o

def chi (m x : Nat -> Bool) : Nat -> F3
  | 0 => o
  | n + 1 => mul (chi m x n) (sgn (m n && x n))

theorem chi_nz (m x : Nat -> Bool) : forall n : Nat, chi m x n = o \/ chi m x n = t
  | 0 => Or.inl rfl
  | n + 1 => by
    show mul (chi m x n) (sgn (m n && x n)) = o \/ mul (chi m x n) (sgn (m n && x n)) = t
    cases chi_nz m x n with
    | inl h => rw [h]; cases (m n && x n) with
      | true => exact Or.inr rfl
      | false => exact Or.inl rfl
    | inr h => rw [h]; cases (m n && x n) with
      | true => exact Or.inl rfl
      | false => exact Or.inr rfl

theorem chi_congr (m x y : Nat -> Bool) : forall n : Nat, (forall i, i < n -> x i = y i) -> chi m x n = chi m y n
  | 0, _ => rfl
  | n + 1, h => by
    show mul (chi m x n) (sgn (m n && x n)) = mul (chi m y n) (sgn (m n && y n))
    rw [chi_congr m x y n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem sgn_xor (a b : Bool) : mul (sgn a) (sgn b) = sgn (xor a b) := by cases a <;> cases b <;> rfl

theorem m4 (A B C D : F3) : mul (mul A B) (mul C D) = mul (mul A C) (mul B D) := by
  cases A <;> cases B <;> cases C <;> cases D <;> rfl

theorem xa (m u x : Bool) : xor (m && x) (u && x) = (xor m u && x) := by cases m <;> cases u <;> cases x <;> rfl

theorem chi_mul (m u x : Nat -> Bool) : forall n : Nat, mul (chi m x n) (chi u x n) = chi (fun i => xor (m i) (u i)) x n
  | 0 => rfl
  | n + 1 => by
    show mul (mul (chi m x n) (sgn (m n && x n))) (mul (chi u x n) (sgn (u n && x n))) =
      mul (chi (fun i => xor (m i) (u i)) x n) (sgn (xor (m n) (u n) && x n))
    rw [m4, chi_mul m u x n, sgn_xor, xa]

def Ext (f : (Nat -> Bool) -> F3) : Prop := forall x y, (forall i, x i = y i) -> f x = f y

def sumC (f : (Nat -> Bool) -> F3) : Nat -> (Nat -> Bool) -> F3
  | 0, x => f x
  | k + 1, x => add (sumC f k (upd x k false)) (sumC f k (upd x k true))

theorem sumC_congr (f g : (Nat -> Bool) -> F3) (h : forall y, f y = g y) : forall k x, sumC f k x = sumC g k x
  | 0, x => h x
  | k + 1, x => by
    show add (sumC f k _) (sumC f k _) = add (sumC g k _) (sumC g k _)
    rw [sumC_congr f g h k, sumC_congr f g h k]

theorem sumC_ext (f : (Nat -> Bool) -> F3) (hf : Ext f) : forall k x y, (forall i, x i = y i) -> sumC f k x = sumC f k y
  | 0, x, y, h => hf x y h
  | k + 1, x, y, h => by
    show add (sumC f k _) (sumC f k _) = add (sumC f k _) (sumC f k _)
    have e : forall b, forall i, upd x k b i = upd y k b i := fun b i => by
      show cond (Nat.beq i k) b (x i) = cond (Nat.beq i k) b (y i)
      rw [h i]
    rw [sumC_ext f hf k _ _ (e false), sumC_ext f hf k _ _ (e true)]

theorem sumC_add (f g : (Nat -> Bool) -> F3) : forall k x, sumC (fun y => add (f y) (g y)) k x = add (sumC f k x) (sumC g k x)
  | 0, _ => rfl
  | k + 1, x => by
    show add (sumC (fun y => add (f y) (g y)) k _) (sumC (fun y => add (f y) (g y)) k _) =
      add (add (sumC f k _) (sumC f k _)) (add (sumC g k _) (sumC g k _))
    rw [sumC_add f g k, sumC_add f g k]
    generalize sumC f k (upd x k false) = A
    generalize sumC f k (upd x k true) = B
    generalize sumC g k (upd x k false) = C
    generalize sumC g k (upd x k true) = D
    cases A <;> cases B <;> cases C <;> cases D <;> rfl

theorem sumC_mul (c : F3) (f : (Nat -> Bool) -> F3) : forall k x, sumC (fun y => mul c (f y)) k x = mul c (sumC f k x)
  | 0, _ => rfl
  | k + 1, x => by
    show add (sumC (fun y => mul c (f y)) k _) (sumC (fun y => mul c (f y)) k _) = mul c (add (sumC f k _) (sumC f k _))
    rw [sumC_mul c f k, sumC_mul c f k, distL]

theorem sumC_neg (f g : (Nat -> Bool) -> F3) (h : forall y, g y = neg (f y)) : forall k x, sumC g k x = neg (sumC f k x)
  | 0, x => h x
  | k + 1, x => by
    show add (sumC g k _) (sumC g k _) = neg (add (sumC f k _) (sumC f k _))
    rw [sumC_neg f g h k, sumC_neg f g h k, neg_add]

theorem beq_ne' {i k : Nat} (h : i ≠ k) : Nat.beq i k = false := by
  cases hb : Nat.beq i k with
  | false => rfl
  | true => exact absurd (LibMod.beq_true hb) h

theorem upd_comm (x : Nat -> Bool) (i j : Nat) (b c : Bool) (hij : i ≠ j) :
    forall l, upd (upd x j b) i c l = upd (upd x i c) j b l := fun l => by
  show cond (Nat.beq l i) c (cond (Nat.beq l j) b (x l)) = cond (Nat.beq l j) b (cond (Nat.beq l i) c (x l))
  cases hi : Nat.beq l i with
  | true =>
    have e := LibMod.beq_true hi
    have hj : Nat.beq l j = false := beq_ne' (fun e2 => hij (e.symm.trans e2))
    rw [hj]; rfl
  | false => cases Nat.beq l j <;> rfl

/-- sumC over the first k coordinates commutes with fixing a coordinate j >= k. -/
theorem sumC_upd (f : (Nat -> Bool) -> F3) (hf : Ext f) (j : Nat) (b : Bool) :
    forall k, k ≤ j -> forall x, sumC f k (upd x j b) = sumC (fun y => f (upd y j b)) k x
  | 0, _, _ => rfl
  | k + 1, hk, x => by
    have hkj : k ≠ j := fun e => Nat.lt_irrefl j (by rw [<- e] at hk ⊢; exact hk)
    show add (sumC f k (upd (upd x j b) k false)) (sumC f k (upd (upd x j b) k true)) =
      add (sumC (fun y => f (upd y j b)) k (upd x k false)) (sumC (fun y => f (upd y j b)) k (upd x k true))
    rw [sumC_ext f hf k _ _ (upd_comm x k j b false hkj), sumC_ext f hf k _ _ (upd_comm x k j b true hkj),
      sumC_upd f hf j b k (Nat.le_of_succ_le hk), sumC_upd f hf j b k (Nat.le_of_succ_le hk)]

theorem upd_self (x : Nat -> Bool) (j : Nat) (b c : Bool) : forall l, upd (upd x j b) j c l = upd x j c l := fun l => by
  show cond (Nat.beq l j) c (cond (Nat.beq l j) b (x l)) = cond (Nat.beq l j) c (x l)
  cases Nat.beq l j <;> rfl

/-- **A sum over the cube vanishes if flipping one coordinate negates the summand.** -/
theorem sum_zero (f : (Nat -> Bool) -> F3) (hf : Ext f) (j : Nat) (hj : forall y, f (upd y j true) = neg (f (upd y j false))) :
    forall k, j < k -> forall x, sumC f k x = z
  | 0, h, _ => absurd h (Nat.not_lt_zero j)
  | k + 1, h, x => by
    show add (sumC f k (upd x k false)) (sumC f k (upd x k true)) = z
    cases Nat.lt_or_ge j k with
    | inl l => rw [sum_zero f hf j hj k l, sum_zero f hf j hj k l]; rfl
    | inr g =>
      have e : j = k := Nat.le_antisymm (Nat.le_of_lt_succ h) g
      rw [<- e, sumC_upd f hf j false j (Nat.le_refl j), sumC_upd f hf j true j (Nat.le_refl j),
        sumC_neg (fun y => f (upd y j false)) (fun y => f (upd y j true)) hj j x, add_neg]

theorem upd_at (y : Nat -> Bool) (j : Nat) (b : Bool) : upd y j b j = b := by
  show cond (Nat.beq j j) b (y j) = b
  rw [Found.Pnp2565.beq_self]; rfl

theorem upd_ne (y : Nat -> Bool) (j i : Nat) (b : Bool) (h : i ≠ j) : upd y j b i = y i := by
  show cond (Nat.beq i j) b (y i) = y i
  rw [beq_ne' h]; rfl

theorem chi_low (m y : Nat -> Bool) (j : Nat) (b : Bool) (n : Nat) (hn : n ≤ j) : chi m (upd y j b) n = chi m y n :=
  chi_congr m _ _ n (fun i hi => upd_ne y j i b (fun e => Nat.lt_irrefl j (by rw [e] at hi; exact Nat.lt_of_lt_of_le hi hn)))

theorem neg_mulR (A S : F3) : mul (neg A) S = neg (mul A S) := by cases A <;> cases S <;> rfl

theorem chi_flip (m y : Nat -> Bool) (j : Nat) (hm : m j = true) :
    forall n, j < n -> chi m (upd y j true) n = neg (chi m (upd y j false) n)
  | 0, h => absurd h (Nat.not_lt_zero j)
  | n + 1, h => by
    show mul (chi m (upd y j true) n) (sgn (m n && upd y j true n)) = neg (mul (chi m (upd y j false) n) (sgn (m n && upd y j false n)))
    cases Nat.lt_or_ge j n with
    | inl l =>
      have hn : n ≠ j := fun e => Nat.lt_irrefl j (by rw [e] at l; exact l)
      rw [chi_flip m y j hm n l, upd_ne y j n true hn, upd_ne y j n false hn, neg_mulR]
    | inr g =>
      have e : j = n := Nat.le_antisymm (Nat.le_of_lt_succ h) g
      rw [<- e, chi_low m y j true j (Nat.le_refl j), chi_low m y j false j (Nat.le_refl j), upd_at, upd_at, hm]
      cases chi m y j <;> rfl

theorem ext_chi (m : Nat -> Bool) (n : Nat) : Ext (fun y => chi m y n) := fun x y h => chi_congr m x y n (fun i _ => h i)

/-- **Orthogonality: a nontrivial character sums to zero over the cube.** -/
theorem sum_chi (m : Nat -> Bool) (n j : Nat) (hj : j < n) (hm : m j = true) (x : Nat -> Bool) :
    sumC (fun y => chi m y n) n x = z :=
  sum_zero (fun y => chi m y n) (ext_chi m n) j (fun y => chi_flip m y j hm n hj) n hj x

theorem and_congr (x y : Nat -> Bool) : forall n : Nat, (forall i, i < n -> x i = y i) -> LibAccDagAnd.andB x n = LibAccDagAnd.andB y n
  | 0, _ => rfl
  | n + 1, h => by
    show (LibAccDagAnd.andB x n && x n) = (LibAccDagAnd.andB y n && y n)
    rw [and_congr x y n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

def lowT (x : Nat -> Bool) (k : Nat) (i : Nat) : Bool := cond (Nat.blt i k) true (x i)

theorem blt_t {i k : Nat} (h : i < k) : Nat.blt i k = true := Found.Pnp2577.blt_lt i k h

theorem blt_f {i k : Nat} (h : k ≤ i) : Nat.blt i k = false := by
  cases hb : Nat.blt i k with
  | false => rfl
  | true => exact absurd (Nat.le_of_ble_eq_true hb) (Nat.not_le_of_lt (Nat.lt_succ_of_le h))

theorem and_false_at (x : Nat -> Bool) (n j : Nat) (hj : j < n) (hx : x j = false) : LibAccDagAnd.andB x n = false := by
  cases ha : LibAccDagAnd.andB x n with
  | false => rfl
  | true => rw [Found.Pnp2582.and_agree x n ha j hj] at hx; exact Bool.noConfusion hx

theorem sum_and_k (n : Nat) : forall k, k ≤ n -> forall x, sumC (fun y => bit (LibAccDagAnd.andB y n)) k x = bit (LibAccDagAnd.andB (lowT x k) n)
  | 0, _, x => by
    show bit (LibAccDagAnd.andB x n) = bit (LibAccDagAnd.andB (lowT x 0) n)
    rw [and_congr x (lowT x 0) n (fun i _ => rfl)]
  | k + 1, hk, x => by
    show add (sumC _ k (upd x k false)) (sumC _ k (upd x k true)) = _
    rw [sum_and_k n k (Nat.le_of_succ_le hk), sum_and_k n k (Nat.le_of_succ_le hk)]
    have h0 : LibAccDagAnd.andB (lowT (upd x k false) k) n = false := and_false_at _ n k hk (by
      show cond (Nat.blt k k) true (upd x k false k) = false
      rw [blt_f (Nat.le_refl k), upd_at]; rfl)
    have h1 : LibAccDagAnd.andB (lowT (upd x k true) k) n = LibAccDagAnd.andB (lowT x (k + 1)) n :=
      and_congr _ _ n (fun i _ => by
        show cond (Nat.blt i k) true (upd x k true i) = cond (Nat.blt i (k + 1)) true (x i)
        cases Nat.lt_or_ge i k with
        | inl l => rw [blt_t l, blt_t (Nat.lt_succ_of_lt l)]; rfl
        | inr g =>
          rw [blt_f g]
          cases Found.Pnp2566.le_cases k i g with
          | inl e => rw [e, upd_at, blt_t (Nat.lt_succ_self i)]; rfl
          | inr l =>
            have hik : i ≠ k := fun e => Nat.lt_irrefl k (by rw [e] at l; exact l)
            rw [upd_ne x k i true hik, blt_f (Nat.succ_le_of_lt l)])
    rw [h0, h1]; rfl

/-- **The AND indicator sums to one over the cube.** -/
theorem sum_and (n : Nat) (x : Nat -> Bool) : sumC (fun y => bit (LibAccDagAnd.andB y n)) n x = o := by
  rw [sum_and_k n n (Nat.le_refl n) x, and_congr (lowT x n) (fun _ => true) n (fun i hi => by
    show cond (Nat.blt i n) true (x i) = true
    rw [blt_t hi]; rfl), Found.Pnp2582.and_one n]
  rfl

def evalL (n : Nat) : List (F3 × (Nat -> Bool)) -> (Nat -> Bool) -> F3
  | [], _ => z
  | p :: M, y => add (mul p.1 (chi p.2 y n)) (evalL n M y)

theorem sumC_zero : forall k x, sumC (fun _ => z) k x = z
  | 0, _ => rfl
  | k + 1, x => by
    show add (sumC (fun _ => z) k _) (sumC (fun _ => z) k _) = z
    rw [sumC_zero k, sumC_zero k]; rfl

theorem term_split (c : F3) (m U y : Nat -> Bool) (n : Nat) (E : F3) :
    mul (add (mul c (chi m y n)) E) (chi U y n) = add (mul c (chi (fun i => xor (m i) (U i)) y n)) (mul E (chi U y n)) := by
  rw [distR, mul_assoc, chi_mul]

theorem sum_evalL (n : Nat) (U x : Nat -> Bool) : forall M : List (F3 × (Nat -> Bool)),
    (forall p, List.Mem p M -> exists j, j < n /\ xor (p.2 j) (U j) = true) ->
    sumC (fun y => mul (evalL n M y) (chi U y n)) n x = z
  | [], _ => by
    rw [sumC_congr (fun y => mul (evalL n [] y) (chi U y n)) (fun _ => z) (fun y => rfl) n x]
    exact sumC_zero n x
  | p :: M, hM => by
    rw [sumC_congr (fun y => mul (evalL n (p :: M) y) (chi U y n)) (fun y => add (mul p.1 (chi (fun i => xor (p.2 i) (U i)) y n)) (mul (evalL n M y) (chi U y n)))
      (fun y => term_split p.1 p.2 U y n (evalL n M y)) n x, sumC_add, sumC_mul,
      sum_evalL n U x M (fun q hq => hM q (List.Mem.tail _ hq))]
    obtain ⟨j, hj, hx⟩ := hM p (List.Mem.head _)
    rw [sum_chi (fun i => xor (p.2 i) (U i)) n j hj hx x, mul_zero]
    rfl

theorem and_chi (n : Nat) (U y : Nat -> Bool) :
    mul (bit (LibAccDagAnd.andB y n)) (chi U y n) = mul (chi U (fun _ => true) n) (bit (LibAccDagAnd.andB y n)) := by
  cases ha : LibAccDagAnd.andB y n with
  | false => show z = mul (chi U (fun _ => true) n) z; rw [mul_zero]
  | true =>
    rw [chi_congr U y (fun _ => true) n (fun i hi => Found.Pnp2582.and_agree y n ha i hi)]
    show chi U (fun _ => true) n = mul (chi U (fun _ => true) n) o
    rw [mul_one]

/-- **AND_n is not a combination of characters that all differ from chi_U.** -/
theorem no_sparse (n : Nat) (M : List (F3 × (Nat -> Bool))) (hA : forall y, bit (LibAccDagAnd.andB y n) = evalL n M y)
    (U : Nat -> Bool) (hU : forall p, List.Mem p M -> exists j, j < n /\ xor (p.2 j) (U j) = true) : False := by
  have h1 := sum_evalL n U (fun _ => false) M hU
  rw [<- sumC_congr (fun y => mul (bit (LibAccDagAnd.andB y n)) (chi U y n)) _ (fun y => by rw [hA y]) n (fun _ => false),
    sumC_congr _ _ (and_chi n U) n (fun _ => false), sumC_mul, sum_and, mul_one] at h1
  cases chi_nz U (fun _ => true) n with
  | inl h => rw [h] at h1; exact F3.noConfusion h1
  | inr h => rw [h] at h1; exact F3.noConfusion h1

end Found.Pnp2587

#print axioms Found.Pnp2587.add_comm
#print axioms Found.Pnp2587.add_assoc
#print axioms Found.Pnp2587.mul_comm
#print axioms Found.Pnp2587.mul_assoc
#print axioms Found.Pnp2587.distL
#print axioms Found.Pnp2587.distR
#print axioms Found.Pnp2587.zero_add
#print axioms Found.Pnp2587.add_zero
#print axioms Found.Pnp2587.mul_zero
#print axioms Found.Pnp2587.zero_mul
#print axioms Found.Pnp2587.one_mul
#print axioms Found.Pnp2587.mul_one
#print axioms Found.Pnp2587.add_neg
#print axioms Found.Pnp2587.neg_mul
#print axioms Found.Pnp2587.neg_add
#print axioms Found.Pnp2587.chi_nz
#print axioms Found.Pnp2587.chi_congr
#print axioms Found.Pnp2587.sgn_xor
#print axioms Found.Pnp2587.m4
#print axioms Found.Pnp2587.xa
#print axioms Found.Pnp2587.chi_mul
#print axioms Found.Pnp2587.sumC_congr
#print axioms Found.Pnp2587.sumC_ext
#print axioms Found.Pnp2587.sumC_add
#print axioms Found.Pnp2587.sumC_mul
#print axioms Found.Pnp2587.sumC_neg
#print axioms Found.Pnp2587.beq_ne'
#print axioms Found.Pnp2587.upd_comm
#print axioms Found.Pnp2587.sumC_upd
#print axioms Found.Pnp2587.upd_self
#print axioms Found.Pnp2587.sum_zero
#print axioms Found.Pnp2587.upd_at
#print axioms Found.Pnp2587.upd_ne
#print axioms Found.Pnp2587.chi_low
#print axioms Found.Pnp2587.neg_mulR
#print axioms Found.Pnp2587.chi_flip
#print axioms Found.Pnp2587.ext_chi
#print axioms Found.Pnp2587.sum_chi
#print axioms Found.Pnp2587.and_congr
#print axioms Found.Pnp2587.blt_t
#print axioms Found.Pnp2587.blt_f
#print axioms Found.Pnp2587.and_false_at
#print axioms Found.Pnp2587.sum_and_k
#print axioms Found.Pnp2587.sum_and
#print axioms Found.Pnp2587.sumC_zero
#print axioms Found.Pnp2587.term_split
#print axioms Found.Pnp2587.sum_evalL
#print axioms Found.Pnp2587.and_chi
#print axioms Found.Pnp2587.no_sparse
