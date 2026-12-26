/-
  ym/GaussLoss — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 6): the loss of one Gaussian mode under the doubling of
  the time, exactly, and a bound which can be summed over the modes of a three-dimensional box.
  For a mode of mass m on a periodic chain of T sites the transfer matrix has trace 2 + m and determinant 1.  Here
    cs m n   is the trace of its n-th power (c_0 = 2, c_1 = 2 + m, c_{n+2} = (2+m) c_{n+1} − c_n),  dt m n = cs m n − 2
  (that dt m T is the determinant of the quadratic form of the chain is the usual formula; it is not proved in this file).
    cs_dbl    c_{2n} = c_n² − 2
    dt_dbl    **dt(2n) = dt(n) (dt(n) + 4)**, so the squared Gaussian loss dt(2T)/dt(T)² of one mode is 1 + 4/dt(T)
    dt_low    dt(n) ≥ n² m for m ≥ 0
    dt_four   **dt(2n) ≥ (n² m)²**: with m ~ |k|²/a² and n ~ a the excess 4/dt is of order 1/|k|⁴, summable over the modes k of a
              three-dimensional box with a bound independent of a (this sum is not done here)
    many      for a list of modes with 4 ≤ e_k dt_k(T):  ∏ dt_k(2T) ≤ (∏ dt_k(T))² ∏ (1 + e_k)
  The zero mode m = 0 has dt = 0 and is excluded: it is the flat direction.
  Over every ordered commutative ring, no division.  Lean 4 core only, no axioms.
-/
import ym.RectStokes

namespace GaussLoss

open YMChain QBinom UVRec
open SU2Char (cN)

variable {R : Type} (K : DetChain.CRing R)

def tw : R := K.add K.one K.one
def fo : R := K.add (tw K) (tw K)

/-- the traces of the powers, x = 2 + m -/
def ch (x : R) : Nat → R
  | 0 => tw K
  | 1 => x
  | n + 2 => K.add (K.mul x (ch x (n + 1))) (K.neg (ch x n))

theorem ch_inv (x : R) : ∀ n, K.add (K.add (K.mul (ch K x n) (ch K x n)) (K.mul (ch K x (n + 1)) (ch K x (n + 1)))) (K.neg (K.mul x (K.mul (ch K x n) (ch K x (n + 1))))) =
    K.add (fo K) (K.neg (K.mul x x))
  | 0 => by
    show K.add (K.add (K.mul (tw K) (tw K)) (K.mul x x)) (K.neg (K.mul x (K.mul (tw K) x))) = _
    unfold fo tw
    lib_ring
  | n + 1 => by
    rw [← ch_inv x n]
    show K.add (K.add (K.mul (ch K x (n + 1)) (ch K x (n + 1))) (K.mul (K.add (K.mul x (ch K x (n + 1))) (K.neg (ch K x n))) (K.add (K.mul x (ch K x (n + 1))) (K.neg (ch K x n)))))
      (K.neg (K.mul x (K.mul (ch K x (n + 1)) (K.add (K.mul x (ch K x (n + 1))) (K.neg (ch K x n)))))) = _
    generalize ch K x (n + 1) = b
    generalize ch K x n = a
    lib_ring

theorem ch_dbl (x : R) : ∀ n, ch K x (n + n) = K.add (K.mul (ch K x n) (ch K x n)) (K.neg (tw K)) ∧
    ch K x (n + n + 1) = K.add (K.mul (ch K x n) (ch K x (n + 1))) (K.neg x)
  | 0 => by
    constructor
    · show tw K = K.add (K.mul (tw K) (tw K)) (K.neg (tw K))
      unfold tw
      lib_ring
    · show x = K.add (K.mul (tw K) x) (K.neg x)
      unfold tw
      lib_ring
  | n + 1 => by
    obtain ⟨h1, h2⟩ := ch_dbl x n
    have e : ch K x (n + n + 2) = K.add (K.mul (ch K x (n + 1)) (ch K x (n + 1))) (K.neg (tw K)) := by
      show K.add (K.mul x (ch K x (n + n + 1))) (K.neg (ch K x (n + n))) = _
      rw [h1, h2]
      have i := ch_inv K x n
      generalize ch K x (n + 1) = b at i ⊢
      generalize ch K x n = a at i ⊢
      have s : K.add (K.mul x (K.add (K.mul a b) (K.neg x))) (K.neg (K.add (K.mul a a) (K.neg (tw K)))) =
          K.add (K.add (K.add (K.mul b b) (K.neg (tw K))) (K.add (fo K) (K.neg (K.mul x x))))
            (K.neg (K.add (K.add (K.mul a a) (K.mul b b)) (K.neg (K.mul x (K.mul a b))))) := by
        unfold fo tw
        lib_ring
      rw [s, i]
      generalize K.add (fo K) (K.neg (K.mul x x)) = u
      generalize K.neg (tw K) = v
      lib_ring
    have q : n + 1 + (n + 1) = n + n + 2 := by lib_nat
    rw [q]
    refine ⟨e, ?_⟩
    show K.add (K.mul x (ch K x (n + n + 2))) (K.neg (ch K x (n + n + 1))) = K.add (K.mul (ch K x (n + 1)) (K.add (K.mul x (ch K x (n + 1))) (K.neg (ch K x n)))) (K.neg x)
    rw [e, h2]
    generalize ch K x (n + 1) = b
    generalize ch K x n = a
    unfold tw
    lib_ring

/-- the mode of mass m -/
def cs (m : R) (n : Nat) : R := ch K (K.add (tw K) m) n
def dt (m : R) (n : Nat) : R := K.add (cs K m n) (K.neg (tw K))

theorem cs_dbl (m : R) (n : Nat) : cs K m (n + n) = K.add (K.mul (cs K m n) (cs K m n)) (K.neg (tw K)) := (ch_dbl K _ n).1

/-- **the doubling of the time, exactly** -/
theorem dt_dbl (m : R) (n : Nat) : dt K m (n + n) = K.mul (dt K m n) (K.add (dt K m n) (fo K)) := by
  unfold dt
  rw [cs_dbl]
  generalize cs K m n = a
  unfold fo tw
  lib_ring

variable (O : ORing K)

theorem low_aux (h1 : O.le K.zero K.one) (m : R) (hm : O.le K.zero m) : ∀ n,
    O.le K.zero (K.add (dt K m n) (K.neg (K.mul (K.mul (cN K n) (cN K n)) m))) ∧
    O.le K.zero (K.add (K.add (cs K m (n + 1)) (K.neg (cs K m n))) (K.neg (K.mul (K.add K.one (K.add (cN K n) (cN K n))) m)))
  | 0 => by
    constructor
    · have e : K.add (dt K m 0) (K.neg (K.mul (K.mul (cN K 0) (cN K 0)) m)) = K.zero := by
        show K.add (K.add (tw K) (K.neg (tw K))) (K.neg (K.mul (K.mul K.zero K.zero) m)) = K.zero
        generalize tw K = t
        lib_ring
      rw [e]
      exact O.le_refl _
    · have e : K.add (K.add (cs K m 1) (K.neg (cs K m 0))) (K.neg (K.mul (K.add K.one (K.add (cN K 0) (cN K 0))) m)) = K.zero := by
        show K.add (K.add (K.add (tw K) m) (K.neg (tw K))) (K.neg (K.mul (K.add K.one (K.add K.zero K.zero)) m)) = K.zero
        generalize tw K = t
        lib_ring
      rw [e]
      exact O.le_refl _
  | n + 1 => by
    obtain ⟨a, b⟩ := low_aux h1 m hm n
    have c : O.le K.zero (K.add (dt K m (n + 1)) (K.neg (K.mul (K.mul (cN K (n + 1)) (cN K (n + 1))) m))) := by
      have s := nn_add K O _ _ a b
      have e : K.add (K.add (dt K m n) (K.neg (K.mul (K.mul (cN K n) (cN K n)) m)))
          (K.add (K.add (cs K m (n + 1)) (K.neg (cs K m n))) (K.neg (K.mul (K.add K.one (K.add (cN K n) (cN K n))) m))) =
          K.add (dt K m (n + 1)) (K.neg (K.mul (K.mul (cN K (n + 1)) (cN K (n + 1))) m)) := by
        show _ = K.add (dt K m (n + 1)) (K.neg (K.mul (K.mul (K.add K.one (cN K n)) (K.add K.one (cN K n))) m))
        unfold dt
        generalize cs K m (n + 1) = p
        generalize cs K m n = q
        generalize cN K n = r
        generalize tw K = t
        lib_ring
      rw [e] at s
      exact s
    refine ⟨c, ?_⟩
    have N := SU2CharExp.cN_nn K O h1 (n + 1)
    have d := O.mul_nonneg _ _ hm (nn_add K O _ _ c (O.mul_nonneg _ _ (O.mul_nonneg _ _ N N) hm))
    have s := nn_add K O _ _ b d
    have e : K.add (K.add (K.add (cs K m (n + 1)) (K.neg (cs K m n))) (K.neg (K.mul (K.add K.one (K.add (cN K n) (cN K n))) m)))
        (K.mul m (K.add (K.add (dt K m (n + 1)) (K.neg (K.mul (K.mul (cN K (n + 1)) (cN K (n + 1))) m))) (K.mul (K.mul (cN K (n + 1)) (cN K (n + 1))) m))) =
        K.add (K.add (cs K m (n + 1 + 1)) (K.neg (cs K m (n + 1)))) (K.neg (K.mul (K.add K.one (K.add (cN K (n + 1)) (cN K (n + 1)))) m)) := by
      show _ = K.add (K.add (K.add (K.mul (K.add (tw K) m) (cs K m (n + 1))) (K.neg (cs K m n))) (K.neg (cs K m (n + 1))))
        (K.neg (K.mul (K.add K.one (K.add (K.add K.one (cN K n)) (K.add K.one (cN K n)))) m))
      unfold dt
      generalize cN K (n + 1) = w
      generalize cs K m (n + 1) = p
      generalize cs K m n = q
      generalize cN K n = r
      unfold tw
      lib_ring
    rw [e] at s
    exact s

/-- **the quadratic lower bound** -/
theorem dt_low (h1 : O.le K.zero K.one) (m : R) (hm : O.le K.zero m) (n : Nat) : O.le (K.mul (K.mul (cN K n) (cN K n)) m) (dt K m n) :=
  of_cert K O _ _ _ (low_aux K O h1 m hm n).1 rfl

theorem dt_nn (h1 : O.le K.zero K.one) (m : R) (hm : O.le K.zero m) (n : Nat) : O.le K.zero (dt K m n) :=
  O.le_trans _ _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 n) (SU2CharExp.cN_nn K O h1 n)) hm) (dt_low K O h1 m hm n)

/-- **the quartic lower bound** -/
theorem dt_four (h1 : O.le K.zero K.one) (m : R) (hm : O.le K.zero m) (n : Nat) :
    O.le (K.mul (K.mul (K.mul (cN K n) (cN K n)) m) (K.mul (K.mul (cN K n) (cN K n)) m)) (dt K m (n + n)) := by
  rw [dt_dbl]
  have l := to_sub K O _ _ (dt_low K O h1 m hm n)
  have b := O.mul_nonneg _ _ (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 n) (SU2CharExp.cN_nn K O h1 n)) hm
  have d := dt_nn K O h1 m hm n
  have f : O.le K.zero (fo K) := nn_add K O _ _ (nn_add K O _ _ h1 h1) (nn_add K O _ _ h1 h1)
  generalize K.mul (K.mul (cN K n) (cN K n)) m = u at l b ⊢
  generalize dt K m n = v at l d ⊢
  exact of_cert K O _ _ _ (nn_add K O _ _ (O.mul_nonneg _ _ l (nn_add K O _ _ d b)) (O.mul_nonneg _ _ d f)) (by lib_ring)

/-! ## many modes -/

/-- the product of f over a list -/
def pr {A : Type} (f : A → R) : List A → R
  | [] => K.one
  | a :: l => K.mul (f a) (pr f l)

theorem pr_nn {A : Type} (h1 : O.le K.zero K.one) (f : A → R) : ∀ l : List A, (∀ a, a ∈ l → O.le K.zero (f a)) → O.le K.zero (pr K f l)
  | [], _ => h1
  | a :: l, h => O.mul_nonneg _ _ (h a (List.Mem.head _)) (pr_nn h1 f l (fun b hb => h b (List.Mem.tail _ hb)))

/-- **the loss of many modes**: a mode is a pair (m, e) of a mass and a bound of its excess -/
theorem many (h1 : O.le K.zero K.one) (T : Nat) : ∀ l : List (R × R), (∀ a, a ∈ l → O.le K.zero a.1 ∧ O.le (fo K) (K.mul a.2 (dt K a.1 T))) →
    O.le (pr K (fun a => dt K a.1 (T + T)) l) (K.mul (K.mul (pr K (fun a => dt K a.1 T) l) (pr K (fun a => dt K a.1 T) l)) (pr K (fun a => K.add K.one a.2) l))
  | [], _ => of_cert K O _ _ _ (O.le_refl K.zero) (by
    show K.add (K.mul (K.mul K.one K.one) K.one) (K.neg K.one) = K.zero
    lib_ring)
  | a :: l, h => by
    have i := to_sub K O _ _ (many h1 T l (fun b hb => h b (List.Mem.tail _ hb)))
    obtain ⟨m0, he⟩ := h a (List.Mem.head _)
    have d := dt_nn K O h1 a.1 m0 T
    have p := pr_nn K O h1 (fun a : R × R => dt K a.1 (T + T)) l (fun b hb => dt_nn K O h1 b.1 (h b (List.Mem.tail _ hb)).1 (T + T))
    have f : O.le K.zero (fo K) := nn_add K O _ _ (nn_add K O _ _ h1 h1) (nn_add K O _ _ h1 h1)
    have g := to_sub K O _ _ he
    -- the factor of the mode a on the right side is nonnegative
    have r := O.mul_nonneg _ _ d (nn_add K O _ _ d (nn_add K O _ _ g f))
    show O.le (K.mul (dt K a.1 (T + T)) (pr K (fun a : R × R => dt K a.1 (T + T)) l))
      (K.mul (K.mul (K.mul (dt K a.1 T) (pr K (fun a : R × R => dt K a.1 T) l)) (K.mul (dt K a.1 T) (pr K (fun a : R × R => dt K a.1 T) l)))
        (K.mul (K.add K.one a.2) (pr K (fun a : R × R => K.add K.one a.2) l)))
    rw [dt_dbl]
    generalize pr K (fun a : R × R => dt K a.1 (T + T)) l = X at i p ⊢
    generalize pr K (fun a : R × R => dt K a.1 T) l = Y at i ⊢
    generalize pr K (fun a : R × R => K.add K.one a.2) l = Z at i ⊢
    generalize dt K a.1 T = v at d g r ⊢
    generalize a.2 = e at g r ⊢
    generalize fo K = w at g r ⊢
    exact of_cert K O _ _ _ (nn_add K O _ _ (O.mul_nonneg _ _ r i) (O.mul_nonneg _ _ (O.mul_nonneg _ _ d g) p)) (by lib_ring)

end GaussLoss

#print axioms GaussLoss.cs_dbl
#print axioms GaussLoss.dt_dbl
#print axioms GaussLoss.dt_low
#print axioms GaussLoss.dt_four
#print axioms GaussLoss.many
