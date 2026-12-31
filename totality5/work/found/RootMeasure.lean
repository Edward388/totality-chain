/-
  T320. found/RootMeasure — measure and probability as a root of the chain.

  From the chain: subsets are maps into the truth values (Omega, link 19);
  the decidable ones are maps into the two-valued point (FundAll, Part D);
  sums are FundAll's running sum `runsum` (the "do it n times" addition of
  OneMove link 21-22), restated here for Nat. Nothing is imported.

    * sigma-algebra: a family of predicates closed under complement and
      countable union (stated on Prop-valued sets);
    * measure: a weight per point, mu(A) = running sum of the weights on A
      (on a finite horizon N), with finite additivity;
    * integral: running sum of weight * value;
    * monotone convergence: if f_k increases to g pointwise, the integrals
      of f_k reach the integral of g;
    * probability space: total weight T > 0, P(A) = mu(A) / T as the pair
      (mu A, T); P(everything) = 1 and P(A) + P(not A) = 1.

  The link to the entropy chain (Ent.v) is the probability vector: a
  probability space here gives the weights the entropy chain reads.
  CIC dependence: none.
-/

namespace Found.RootMeasure

/-- FundAll's running sum, for Nat. -/
def runsum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => runsum f n + f n

theorem runsum_congr (f g : Nat → Nat) (h : forall n, f n = g n) :
    forall N, runsum f N = runsum g N
  | 0 => rfl
  | N + 1 => by
      show runsum f N + f N = runsum g N + g N
      rw [runsum_congr f g h N, h N]

theorem runsum_add (f g : Nat → Nat) :
    forall N, runsum (fun n => f n + g n) N = runsum f N + runsum g N
  | 0 => rfl
  | N + 1 => by
      show runsum (fun n => f n + g n) N + (f N + g N) = (runsum f N + f N) + (runsum g N + g N)
      rw [runsum_add f g N, Nat.add_assoc, Nat.add_assoc, Nat.add_left_comm (f N) (runsum g N) (g N)]

/-! ## Sigma-algebras (on the truth values) -/

/-- A sigma-algebra on `X`: a family of sets containing everything, closed under
complement and countable union. -/
structure SigmaAlg (X : Type) where
  mem : (X → Prop) → Prop
  univ : mem (fun _ => True)
  compl : forall A, mem A → mem (fun x => A x → False)
  union : forall A : Nat → X → Prop, (forall k, mem (A k)) → mem (fun x => Exists fun k => A k x)

/-- Every set: the largest sigma-algebra. -/
def powerSet (X : Type) : SigmaAlg X where
  mem := fun _ => True
  univ := True.intro
  compl := fun _ _ => True.intro
  union := fun _ _ => True.intro

/-! ## Measure and integral (decidable sets, finite horizon) -/

/-- A decidable set: a map into the two-valued point. -/
abbrev BSet := Nat → Bool

def ind (A : BSet) (n : Nat) : Nat :=
  match A n with
  | true => 1
  | false => 0

/-- The measure with weights `w`, on the points below `N`. -/
def meas (w : Nat → Nat) (N : Nat) (A : BSet) : Nat :=
  runsum (fun n => w n * ind A n) N

/-- The integral of `f` with weights `w`, on the points below `N`. -/
def integral (w f : Nat → Nat) (N : Nat) : Nat :=
  runsum (fun n => w n * f n) N

def bunion (A B : BSet) : BSet := fun n => A n || B n
def binter (A B : BSet) : BSet := fun n => A n && B n
def bcompl (A : BSet) : BSet := fun n => !(A n)
def buniv : BSet := fun _ => true
def bempty : BSet := fun _ => false

theorem meas_empty (w : Nat → Nat) (N : Nat) : meas w N bempty = 0 := by
  have h : forall n, w n * ind bempty n = 0 := fun n => Nat.mul_zero (w n)
  show runsum (fun n => w n * ind bempty n) N = 0
  rw [runsum_congr _ (fun _ => 0) h N]
  induction N with
  | zero => rfl
  | succ k ih => show runsum (fun _ => 0) k + 0 = 0; rw [Nat.add_zero, ih]

/-- Pointwise: one point counted in union and intersection as in A and B. -/
theorem ind_union_inter (A B : BSet) (n : Nat) :
    ind (bunion A B) n + ind (binter A B) n = ind A n + ind B n := by
  unfold ind bunion binter
  cases A n <;> cases B n <;> rfl

/-- Finite additivity: mu(A union B) + mu(A inter B) = mu(A) + mu(B). -/
theorem meas_union_inter (w : Nat → Nat) (N : Nat) (A B : BSet) :
    meas w N (bunion A B) + meas w N (binter A B) = meas w N A + meas w N B := by
  unfold meas
  rw [← runsum_add, ← runsum_add]
  apply runsum_congr
  intro n
  show w n * ind (bunion A B) n + w n * ind (binter A B) n = w n * ind A n + w n * ind B n
  rw [← Nat.mul_add, ← Nat.mul_add, ind_union_inter]

/-- The measure of a set is the integral of its indicator. -/
theorem meas_integral (w : Nat → Nat) (N : Nat) (A : BSet) :
    meas w N A = integral w (ind A) N := rfl

/-! ## Monotone convergence -/

/-- If `f k n` agrees with `g n` from some stage on, at every point, the integrals agree
from some stage on (finite horizon). -/
theorem integral_eventually (w g : Nat → Nat) (f : Nat → Nat → Nat)
    (conv : forall n, Exists fun K => forall k, K <= k → f k n = g n) :
    forall N, Exists fun K => forall k, K <= k → integral w (f k) N = integral w g N
  | 0 => Exists.intro 0 (fun _ _ => rfl)
  | N + 1 =>
      match integral_eventually w g f conv N, conv N with
      | Exists.intro K1 h1, Exists.intro K2 h2 =>
        Exists.intro (K1 + K2) (fun k hk => by
          show integral w (f k) N + w N * f k N = integral w g N + w N * g N
          rw [h1 k (Nat.le_trans (Nat.le_add_right K1 K2) hk),
              h2 k (Nat.le_trans (Nat.le_add_left K2 K1) hk)])

/-- Antisymmetry of the order, by hand (every case written out). -/
theorem le_antisymm' : forall (a b : Nat), a <= b → b <= a → a = b
  | 0, 0, _, _ => rfl
  | 0, b + 1, _, h => absurd h (Nat.not_succ_le_zero b)
  | a + 1, 0, h, _ => absurd h (Nat.not_succ_le_zero a)
  | a + 1, b + 1, h1, h2 =>
      congrArg Nat.succ (le_antisymm' a b (Nat.le_of_succ_le_succ h1) (Nat.le_of_succ_le_succ h2))

/-- Monotone convergence: `f k` increases with `k`, stays below `g`, and reaches `g`
at every point; then the integrals of `f k` reach the integral of `g`. -/
theorem monotone_convergence (w g : Nat → Nat) (f : Nat → Nat → Nat)
    (mono : forall k n, f k n <= f (k + 1) n)
    (below : forall k n, f k n <= g n)
    (reach : forall n, Exists fun k => f k n = g n) :
    forall N, Exists fun K => forall k, K <= k → integral w (f k) N = integral w g N := by
  apply integral_eventually
  intro n
  match reach n with
  | Exists.intro k0 hk0 =>
    refine Exists.intro k0 (fun k hk => ?_)
    have up : f k0 n <= f k n := by
      induction hk with
      | refl => exact Nat.le_refl _
      | step _ ih => exact Nat.le_trans ih (mono _ n)
    have ge : g n <= f k n := Eq.subst (motive := fun x => x <= f k n) hk0 up
    exact le_antisymm' (f k n) (g n) (below k n) ge

/-! ## Probability spaces -/

/-- A probability space on the points below `N`: weights with positive total. -/
structure ProbSpace where
  w : Nat → Nat
  N : Nat
  pos : 0 < meas w N buniv

/-- P(A), as the pair (mu A, total). -/
def prob (P : ProbSpace) (A : BSet) : Nat × Nat := (meas P.w P.N A, meas P.w P.N buniv)

/-- P(everything) = 1: numerator equals denominator. -/
theorem prob_univ (P : ProbSpace) : (prob P buniv).1 = (prob P buniv).2 := rfl

theorem ind_compl (A : BSet) (n : Nat) : ind A n + ind (bcompl A) n = ind buniv n := by
  unfold ind bcompl buniv
  cases A n <;> rfl

/-- P(A) + P(not A) = 1. -/
theorem prob_compl (P : ProbSpace) (A : BSet) :
    (prob P A).1 + (prob P (bcompl A)).1 = (prob P A).2 := by
  show meas P.w P.N A + meas P.w P.N (bcompl A) = meas P.w P.N buniv
  unfold meas
  rw [← runsum_add]
  apply runsum_congr
  intro n
  show P.w n * ind A n + P.w n * ind (bcompl A) n = P.w n * ind buniv n
  rw [← Nat.mul_add, ind_compl]

/-- A fair coin on the points 0, 1. -/
def coin : ProbSpace := ProbSpace.mk (fun _ => 1) 2 (Nat.zero_lt_succ 1)

theorem coin_half : prob coin (fun n => n == 0) = (1, 2) := rfl

end Found.RootMeasure

#print axioms Found.RootMeasure.runsum_add
#print axioms Found.RootMeasure.meas_empty
#print axioms Found.RootMeasure.meas_union_inter
#print axioms Found.RootMeasure.meas_integral
#print axioms Found.RootMeasure.integral_eventually
#print axioms Found.RootMeasure.le_antisymm'
#print axioms Found.RootMeasure.monotone_convergence
#print axioms Found.RootMeasure.prob_univ
#print axioms Found.RootMeasure.prob_compl
#print axioms Found.RootMeasure.coin_half
#print axioms Found.RootMeasure.runsum_congr
#print axioms Found.RootMeasure.ind_union_inter
#print axioms Found.RootMeasure.ind_compl
