/-
  lib/acc/AccSymAnd.lean — T46 shared library, ACC0 groundwork (P vs NP step 3): a SYM∘AND circuit evaluated on
  every input by one zeta transform.
    cntL n mons x        Σ_(M ∈ mons) [M ⊆ x]  (the number of AND gates true at x; repeated masks count again)
    multF mons T         the multiplicity of the mask T in mons
    sumR_delta           Σ_(T < N) δ(T, M) h T = h M for M < N
    zeta_count           all masks below 2^n  ⇒  zetaR n (multF mons) x = cntL n mons x
    valsL n mons g       [g (zetaR n (multF mons) x) | x = 0 … 2^n − 1]  (bit i of x = variable i)
    valsL_spec           entry x of valsL is g (cntL n mons x), for x < 2^n
    lenB_valsL           valsL has 2^n entries
  The table of all zeta values costs n·2^(n−1) additions (lib/acc/AccZeta addZ_eq).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccZeta

namespace LibAccSymAnd
open LibMod LibInt LibAccMultilin LibAccZeta

/-- the number of AND gates (masks) true at x. -/
def cntL (n x : Nat) : List Nat → Int
  | [] => 0
  | M :: ms => ind (subB n M x) + cntL n x ms

/-- δ(T, M). -/
def dl (M T : Nat) : Int :=
  match Nat.beq T M with
  | true => 1
  | false => 0

def multF : List Nat → Nat → Int
  | [], _ => 0
  | M :: ms, T => dl M T + multF ms T

theorem beq_false_of_lt {a b : Nat} (h : a < b) : Nat.beq a b = false := by
  cases e : Nat.beq a b with
  | false => rfl
  | true => exact absurd (beq_true e ▸ h) (Nat.lt_irrefl b)

theorem beq_false_of_gt {a b : Nat} (h : b < a) : Nat.beq a b = false := by
  cases e : Nat.beq a b with
  | false => rfl
  | true => exact absurd (beq_true e ▸ h) (Nat.lt_irrefl a)

theorem sumR_delta_zero (M : Nat) (h : Nat → Int) : ∀ N, N ≤ M → sumR N (fun T => dl M T * h T) = 0
  | 0, _ => rfl
  | N + 1, hN => by
    show sumR N (fun T => dl M T * h T) + dl M N * h N = 0
    rw [sumR_delta_zero M h N (Nat.le_of_succ_le hN)]
    unfold dl; rw [beq_false_of_lt hN]; show (0 : Int) + 0 * h N = 0; lib_int

/-- **Σ_(T < N) δ(T, M) h T = h M.** -/
theorem sumR_delta (M : Nat) (h : Nat → Int) : ∀ N, M < N → sumR N (fun T => dl M T * h T) = h M
  | 0, hN => absurd hN (Nat.not_lt_zero M)
  | N + 1, hN => by
    show sumR N (fun T => dl M T * h T) + dl M N * h N = h M
    match Nat.lt_or_ge M N with
    | Or.inl hl =>
      rw [sumR_delta M h N hl]; unfold dl; rw [beq_false_of_gt hl]
      show h M + 0 * h N = h M; generalize h M = a; generalize h N = b; lib_int
    | Or.inr hg =>
      have e : M = N := Nat.le_antisymm (Nat.le_of_lt_succ hN) hg
      rw [sumR_delta_zero M h N hg]; unfold dl; rw [e, beq_self]
      show (0 : Int) + 1 * h N = h N; generalize h N = b; lib_int

/-- every mask is below the bound. -/
def AllLt (B : Nat) : List Nat → Prop
  | [] => True
  | M :: ms => M < B ∧ AllLt B ms

theorem zeta_sum (n x : Nat) : ∀ ms : List Nat, AllLt (p2 n) ms →
    sumR (p2 n) (fun T => multF ms T * ind (subB n T x)) = cntL n x ms
  | [], _ => by
    show sumR (p2 n) (fun T => 0 * ind (subB n T x)) = 0
    have e := sumR_mul 0 (fun T => ind (subB n T x)) (p2 n)
    exact e.trans (by generalize sumR (p2 n) (fun T => ind (subB n T x)) = a; lib_int)
  | M :: ms, h => by
    have e := sumR_congr (fun T => multF (M :: ms) T * ind (subB n T x))
      (fun T => dl M T * ind (subB n T x) + multF ms T * ind (subB n T x)) (fun T => by
        show (dl M T + multF ms T) * ind (subB n T x) = _
        generalize dl M T = a; generalize multF ms T = b; generalize ind (subB n T x) = c; lib_int) (p2 n)
    rw [e, sumR_add, sumR_delta M _ (p2 n) h.1, zeta_sum n x ms h.2]; rfl

/-- **One zeta transform gives every count.** -/
theorem zeta_count (n x : Nat) (ms : List Nat) (h : AllLt (p2 n) ms) : zetaR n (multF ms) x = cntL n x ms :=
  (zetaR_spec n (multF ms) x).trans (zeta_sum n x ms h)

/-- [h 0, …, h (N − 1)]. -/
def buildL (h : Nat → Bool) : Nat → List Bool
  | 0 => []
  | N + 1 => buildL h N ++ [h N]

def nthB : List Bool → Nat → Bool
  | [], _ => false
  | a :: l, x => match x with
    | 0 => a
    | x + 1 => nthB l x

def lenB : List Bool → Nat
  | [] => 0
  | _ :: l => lenB l + 1

theorem lenB_app (r : List Bool) : ∀ l : List Bool, lenB (l ++ r) = lenB l + lenB r
  | [] => (Nat.zero_add _).symm
  | _ :: l => by show lenB (l ++ r) + 1 = lenB l + 1 + lenB r; rw [lenB_app r l]; lib_nat

theorem lenB_build (h : Nat → Bool) : ∀ N, lenB (buildL h N) = N
  | 0 => rfl
  | N + 1 => by show lenB (buildL h N ++ [h N]) = N + 1; rw [lenB_app, lenB_build h N]; rfl

theorem nthB_app_lt (r : List Bool) : ∀ (l : List Bool) x, x < lenB l → nthB (l ++ r) x = nthB l x
  | [], x, hx => absurd hx (Nat.not_lt_zero x)
  | _ :: _, 0, _ => rfl
  | _ :: l, x + 1, hx => nthB_app_lt r l x (Nat.lt_of_succ_lt_succ hx)

theorem nthB_app_len (a : Bool) : ∀ l : List Bool, nthB (l ++ [a]) (lenB l) = a
  | [] => rfl
  | _ :: l => nthB_app_len a l

theorem nthB_build (h : Nat → Bool) : ∀ N x, x < N → nthB (buildL h N) x = h x
  | 0, x, hx => absurd hx (Nat.not_lt_zero x)
  | N + 1, x, hx => by
    show nthB (buildL h N ++ [h N]) x = h x
    match Nat.lt_or_ge x N with
    | Or.inl hl => rw [nthB_app_lt _ _ x (by rw [lenB_build]; exact hl), nthB_build h N x hl]
    | Or.inr hg =>
      have e : x = N := Nat.le_antisymm (Nat.le_of_lt_succ hx) hg
      rw [e]; have := nthB_app_len (h N) (buildL h N); rw [lenB_build] at this; exact this

/-- the SYM∘AND values at x = 0 … 2^n − 1 from one zeta transform. -/
def valsL (n : Nat) (ms : List Nat) (g : Int → Bool) : List Bool :=
  buildL (fun x => g (zetaR n (multF ms) x)) (p2 n)

theorem lenB_valsL (n : Nat) (ms : List Nat) (g : Int → Bool) : lenB (valsL n ms g) = p2 n := lenB_build _ _

/-- **Entry x of valsL is g of the number of AND gates true at x.** -/
theorem valsL_spec (n : Nat) (ms : List Nat) (g : Int → Bool) (h : AllLt (p2 n) ms) (x : Nat) (hx : x < p2 n) :
    nthB (valsL n ms g) x = g (cntL n x ms) := by
  unfold valsL; rw [nthB_build _ _ x hx, zeta_count n x ms h]

end LibAccSymAnd

#print axioms LibAccSymAnd.cntL
#print axioms LibAccSymAnd.dl
#print axioms LibAccSymAnd.multF
#print axioms LibAccSymAnd.beq_false_of_lt
#print axioms LibAccSymAnd.beq_false_of_gt
#print axioms LibAccSymAnd.sumR_delta_zero
#print axioms LibAccSymAnd.sumR_delta
#print axioms LibAccSymAnd.AllLt
#print axioms LibAccSymAnd.zeta_sum
#print axioms LibAccSymAnd.zeta_count
#print axioms LibAccSymAnd.buildL
#print axioms LibAccSymAnd.nthB
#print axioms LibAccSymAnd.lenB
#print axioms LibAccSymAnd.lenB_app
#print axioms LibAccSymAnd.lenB_build
#print axioms LibAccSymAnd.nthB_app_lt
#print axioms LibAccSymAnd.nthB_app_len
#print axioms LibAccSymAnd.nthB_build
#print axioms LibAccSymAnd.valsL
#print axioms LibAccSymAnd.lenB_valsL
#print axioms LibAccSymAnd.valsL_spec
