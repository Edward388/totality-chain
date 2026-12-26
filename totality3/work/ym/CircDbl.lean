/-
  ym/CircDbl — T45, CL1-b3, step 3, first part: the free operator on a circle, periodic or with one sign change, when the circle is doubled.
  One direction of the lattice Laplacian, with t = 2 + m where m collects the other directions: solutions of f(x+2) = t f(x+1) − f(x).
  T n is the trace of the n-th power of the transfer matrix; P n = T n − 2 belongs to the periodic circle with n sites, A n = T n + 2 to
  the circle with one sign change.
    fold       f(x+2n) + f(x) = T n · f(x+n) for every solution f
    T_dbl      T(2n) = T(n)² − 2
    P_dbl      **P(2n) = P(n) A(n)**,   A_dbl: A(2n) = T(n)²
    mode       a solution with f(x+n) = s f(x), s² = 1, satisfies (T n − 2 s) f(x) = 0
    P_low      **P(n) ≥ m n²** for m ≥ 0
    no_mode    for m > 0 and n ≥ 1 neither circle has a solution other than 0
    ratio_dec  **A(2n) P(n) ≤ A(n) P(2n)**: the quotient A / P does not grow when the circle is doubled
  Status: P and A are defined by the trace.  That they are the determinants of the circle operators is not proved in this file, only the
  statement on the solutions (mode, no_mode).
  Lean 4 core only, no axioms.
-/
import ym.UVRec
import ym.QuatUnit
import ym.SU2CharExp
import ym.B2Box
import ym.R2aAbs

namespace CircDbl

open YMChain UVRec
open SU2Char (cN cN_add)

variable {R : Type} (K : DetChain.CRing R)

def two : R := K.add K.one K.one

/-- the trace of the n-th power of the transfer matrix -/
def T (t : R) : Nat → R
  | 0 => two K
  | 1 => t
  | n + 2 => K.add (K.mul t (T t (n + 1))) (K.neg (T t n))

def P (t : R) (n : Nat) : R := K.add (T K t n) (K.neg (two K))
def A (t : R) (n : Nat) : R := K.add (T K t n) (two K)

/-- a solution on the line -/
def Sol (t : R) (f : Nat → R) : Prop := ∀ x, f (x + 2) = K.add (K.mul t (f (x + 1))) (K.neg (f x))

theorem T_sol (t : R) : Sol K t (T K t) := fun _ => rfl

theorem fold (t : R) (f : Nat → R) (h : Sol K t f) : ∀ n, (∀ x, K.add (f (x + n + n)) (f x) = K.mul (T K t n) (f (x + n))) ∧
    (∀ x, K.add (f (x + (n + 1) + (n + 1))) (f x) = K.mul (T K t (n + 1)) (f (x + (n + 1))))
  | 0 => ⟨fun x => by
      show K.add (f x) (f x) = K.mul (K.add K.one K.one) (f x)
      generalize f x = a
      lib_ring, fun x => by
      show K.add (f (x + 2)) (f x) = K.mul t (f (x + 1))
      rw [h x]
      generalize f x = a
      generalize f (x + 1) = b
      lib_ring⟩
  | n + 1 => by
    obtain ⟨h0, h1⟩ := fold t f h n
    refine ⟨h1, fun x => ?_⟩
    have a := h1 (x + 1)
    have b := h0 (x + 2)
    have i1 : x + 1 + (n + 1) + (n + 1) = x + (n + n + 2) + 1 := by lib_nat
    have i2 : x + 1 + (n + 1) = x + (n + 1 + 1) := by lib_nat
    have i3 : x + 2 + n + n = x + (n + n + 2) := by lib_nat
    have i4 : x + 2 + n = x + (n + 1 + 1) := by lib_nat
    have i5 : x + (n + 1 + 1) + (n + 1 + 1) = x + (n + n + 2) + 2 := by lib_nat
    rw [i1, i2] at a
    rw [i3, i4] at b
    have c := h (x + (n + n + 2))
    have d := h x
    rw [i5, c]
    show _ = K.mul (K.add (K.mul t (T K t (n + 1))) (K.neg (T K t n))) (f (x + (n + 1 + 1)))
    have e : K.mul (K.add (K.mul t (T K t (n + 1))) (K.neg (T K t n))) (f (x + (n + 1 + 1)))
        = K.add (K.mul t (K.mul (T K t (n + 1)) (f (x + (n + 1 + 1))))) (K.neg (K.mul (T K t n) (f (x + (n + 1 + 1))))) := by
      generalize T K t (n + 1) = u
      generalize T K t n = v
      generalize f (x + (n + 1 + 1)) = w
      lib_ring
    rw [e, ← a, ← b, d]
    generalize f (x + (n + n + 2) + 1) = p
    generalize f (x + (n + n + 2)) = q
    generalize f (x + 1) = r
    generalize f x = s
    lib_ring

theorem T_dbl (t : R) (n : Nat) : T K t (n + n) = K.add (K.mul (T K t n) (T K t n)) (K.neg (two K)) := by
  have h := (fold K t _ (T_sol K t) n).1 0
  rw [Nat.zero_add] at h
  rw [← h]
  show _ = K.add (K.add (T K t (n + n)) (two K)) (K.neg (two K))
  generalize T K t (n + n) = a
  unfold two
  lib_ring

/-- **the periodic circle doubled is the periodic circle times the circle with a sign** -/
theorem P_dbl (t : R) (n : Nat) : P K t (n + n) = K.mul (P K t n) (A K t n) := by
  unfold P A
  rw [T_dbl]
  generalize T K t n = a
  unfold two
  lib_ring

theorem A_dbl (t : R) (n : Nat) : A K t (n + n) = K.mul (T K t n) (T K t n) := by
  unfold A
  rw [T_dbl]
  generalize T K t n = a
  unfold two
  lib_ring

/-- **modes of the circle** -/
theorem mode (t s : R) (hs : K.mul s s = K.one) (f : Nat → R) (h : Sol K t f) (n : Nat) (hf : ∀ x, f (x + n) = K.mul s (f x)) (x : Nat) :
    K.mul (K.add (T K t n) (K.neg (K.mul (two K) s))) (f x) = K.zero := by
  have a := (fold K t f h n).1 x
  rw [hf (x + n), hf x] at a
  have b : K.mul s (K.mul s (f x)) = f x := by
    rw [← K.mul_assoc, hs, K.one_mul]
  rw [b] at a
  have c : K.mul (T K t n) (f x) = K.mul s (K.mul (T K t n) (K.mul s (f x))) := by
    refine Eq.trans (b := K.mul (K.mul s s) (K.mul (T K t n) (f x))) ?_ ?_
    · rw [hs, K.one_mul]
    · generalize T K t n = u
      generalize f x = w
      lib_ring
  have d : K.mul (K.add (T K t n) (K.neg (K.mul (two K) s))) (f x) = K.add (K.mul (T K t n) (f x)) (K.neg (K.mul (K.mul (two K) s) (f x))) := by
    generalize T K t n = u
    generalize f x = w
    generalize K.mul (two K) s = v
    lib_ring
  rw [d, c, ← a]
  generalize f x = w
  unfold two
  lib_ring

/-! ## growth -/

variable (O : ORing K) (h1 : O.le K.zero K.one)

include h1 in
theorem low (m : R) (hm : O.le K.zero m) : ∀ n, O.le (K.mul (cN K (n * n)) m) (P K (K.add (two K) m) n) ∧
    O.le (K.mul (cN K (n + n + 1)) m) (K.add (T K (K.add (two K) m) (n + 1)) (K.neg (T K (K.add (two K) m) n)))
  | 0 => ⟨by
      refine of_cert K O _ _ _ (O.le_refl K.zero) ?_
      show K.add (K.add (two K) (K.neg (two K))) (K.neg (K.mul K.zero m)) = K.zero
      unfold two
      lib_ring, by
      refine of_cert K O _ _ _ (O.le_refl K.zero) ?_
      show K.add (K.add (K.add (two K) m) (K.neg (two K))) (K.neg (K.mul (K.add K.one K.zero) m)) = K.zero
      unfold two
      lib_ring⟩
  | n + 1 => by
    obtain ⟨a, b⟩ := low m hm n
    have a' := to_sub K O _ _ a
    have b' := to_sub K O _ _ b
    have q : O.le (K.mul (cN K ((n + 1) * (n + 1))) m) (P K (K.add (two K) m) (n + 1)) := by
      have e : (n + 1) * (n + 1) = n * n + (n + n + 1) := by lib_nat
      refine of_cert K O _ _ _ (nn_add K O _ _ a' b') ?_
      rw [e, cN_add]
      unfold P
      generalize T K (K.add (two K) m) (n + 1) = u
      generalize T K (K.add (two K) m) n = v
      generalize cN K (n * n) = c
      generalize cN K (n + n + 1) = d
      lib_ring
    refine ⟨q, ?_⟩
    have p0 : O.le K.zero (P K (K.add (two K) m) (n + 1)) := O.le_trans _ _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 _) hm) q
    have e : n + 1 + (n + 1) + 1 = n + n + 1 + 2 := by lib_nat
    refine of_cert K O _ _ _ (nn_add K O _ _ b' (O.mul_nonneg _ _ hm p0)) ?_
    rw [e, cN_add K (n + n + 1) 2, show cN K 2 = K.add K.one (K.add K.one K.zero) from rfl]
    show K.add (K.add (K.add (K.mul (K.add (two K) m) (T K (K.add (two K) m) (n + 1))) (K.neg (T K (K.add (two K) m) n))) (K.neg (T K (K.add (two K) m) (n + 1)))) _ = _
    unfold P
    generalize T K (K.add (two K) m) (n + 1) = u
    generalize T K (K.add (two K) m) n = v
    generalize cN K (n + n + 1) = d
    unfold two
    lib_ring

include h1 in
/-- **quadratic growth** -/
theorem P_low (m : R) (hm : O.le K.zero m) (n : Nat) : O.le (K.mul (cN K (n * n)) m) (P K (K.add (two K) m) n) := (low K O h1 m hm n).1

include h1 in
theorem P_nn (m : R) (hm : O.le K.zero m) (n : Nat) : O.le K.zero (P K (K.add (two K) m) n) :=
  O.le_trans _ _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 _) hm) (P_low K O h1 m hm n)

include h1 in
/-- **no modes**: s = 1 is the periodic circle, s = −1 the circle with one sign change -/
theorem no_mode (hne : K.one ≠ K.zero) (m : R) (hm : Pos K O m) (n : Nat) (hn : 1 ≤ n) (s : R) (hs : s = K.one ∨ s = K.neg K.one)
    (f : Nat → R) (h : Sol K (K.add (two K) m) f) (hf : ∀ x, f (x + n) = K.mul s (f x)) (x : Nat) : f x = K.zero := by
  have p : O.le m (P K (K.add (two K) m) n) := by
    refine O.le_trans _ _ _ ?_ (P_low K O h1 m hm.1 n)
    cases n with
    | zero => exact absurd hn (Nat.not_succ_le_zero 0)
    | succ j =>
      have e : (j + 1) * (j + 1) = j * j + j + j + 1 := by lib_nat
      refine of_cert K O _ _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 (j * j + j + j)) hm.1) ?_
      rw [e]
      show K.add (K.mul (K.add K.one (cN K (j * j + j + j))) m) (K.neg m) = _
      generalize cN K (j * j + j + j) = c
      lib_ring
  have ss : K.mul s s = K.one := by
    cases hs with
    | inl e => rw [e]; exact K.one_mul _
    | inr e => rw [e]; lib_ring
  have q : O.le m (K.add (T K (K.add (two K) m) n) (K.neg (K.mul (two K) s))) := by
    cases hs with
    | inl e =>
      refine O.le_trans _ _ _ p (R2aAbs.leq K O _ _ ?_)
      rw [e]
      unfold P
      generalize T K (K.add (two K) m) n = u
      lib_ring
    | inr e =>
      refine O.le_trans _ _ _ p (of_cert K O _ _ _ (nn_add K O _ _ (nn_add K O _ _ h1 h1) (nn_add K O _ _ h1 h1)) ?_)
      rw [e]
      unfold P
      generalize T K (K.add (two K) m) n = u
      unfold two
      lib_ring
  have z := mode K _ s ss f h n hf x
  refine O.pos_mul_eq_zero _ _ (O.le_trans _ _ _ hm.1 q) (fun e => ?_) z
  rw [e] at q
  exact hm.2 (O.le_antisymm _ _ q hm.1)

include h1 in
/-- **the quotient A / P does not grow under doubling** -/
theorem ratio_dec (m : R) (hm : O.le K.zero m) (n : Nat) :
    O.le (K.mul (A K (K.add (two K) m) (n + n)) (P K (K.add (two K) m) n)) (K.mul (A K (K.add (two K) m) n) (P K (K.add (two K) m) (n + n))) := by
  have p := P_nn K O h1 m hm n
  have th : O.le K.zero (K.add (two K) K.one) := nn_add K O _ _ (nn_add K O _ _ h1 h1) h1
  have fr : O.le K.zero (K.mul (two K) (two K)) := O.mul_nonneg _ _ (nn_add K O _ _ h1 h1) (nn_add K O _ _ h1 h1)
  refine of_cert K O _ _ _ (O.mul_nonneg _ _ fr (O.mul_nonneg _ _ p (nn_add K O _ _ p th))) ?_
  rw [P_dbl, A_dbl]
  unfold P A
  generalize T K (K.add (two K) m) n = u
  unfold two
  lib_ring

end CircDbl

#print axioms CircDbl.fold
#print axioms CircDbl.T_dbl
#print axioms CircDbl.P_dbl
#print axioms CircDbl.A_dbl
#print axioms CircDbl.mode
#print axioms CircDbl.P_low
#print axioms CircDbl.no_mode
#print axioms CircDbl.ratio_dec
