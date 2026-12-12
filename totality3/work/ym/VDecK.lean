/-
  ym/VDecK — T45, G56e-4b5f (a), pair route (4b5f-6e, step e9): power decay of every order (generalizes GTail):
      Pp          partial binomial sums of (1+x)^m:  Pp m j = Σ_{i ≤ j} C(m,i) x^i   (Pascal recursion)
      pp_diff     Pp m (j+1) = Pp m j + Ch m (j+1)·x^{j+1}                 (Ch = TrDiff.Ch)
      pp_le       0 ≤ x  ⇒  Pp m j ≤ (1+x)^m
      dec         0 ≤ x ≤ 1  ⇒  (1−x)^m·Pp m j ≤ 1
      dec_term    0 ≤ x ≤ 1  ⇒  (1−x)^m·(C(m,j)·x^j) ≤ 1
  (used for the theta error Z^{2N+1}·poly(N) and the Boole end terms at a far window N).
  Lean 4 core only, no axioms.
-/
import ym.TrDiff
import ym.VHPart
import ym.VThetaLo

namespace VDecK

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- partial binomial sums of (1+x)^m -/
def Pp (x : R) : Nat → Nat → R
  | 0 => fun _ => K.one
  | n + 1 => fun k => match k with
    | 0 => K.one
    | k + 1 => K.add (Pp x n (k + 1)) (K.mul x (Pp x n k))

theorem pp_zero (x : R) (n : Nat) : Pp K x n 0 = K.one := by
  cases n with
  | zero => rfl
  | succ n => rfl

theorem pp_succ (x : R) (n k : Nat) : Pp K x (n + 1) (k + 1) = K.add (Pp K x n (k + 1)) (K.mul x (Pp K x n k)) := rfl

theorem pp_diff (x : R) : ∀ n k, Pp K x n (k + 1)
    = K.add (Pp K x n k) (K.mul (TrDiff.Ch K n (k + 1)) (pwR K x (k + 1)))
  | 0, k => by
    show K.one = K.add K.one (K.mul K.zero (pwR K x (k + 1)))
    generalize pwR K x (k + 1) = p
    lib_ring
  | n + 1, 0 => by
    have ih := pp_diff x n 0
    rw [pp_succ, ih, pp_zero, pp_zero, TrDiff.ch_succ, TrDiff.ch_zero]
    have e2 : pwR K x (0 + 1) = K.mul K.one x := rfl
    rw [e2]
    generalize TrDiff.Ch K n (0 + 1) = c
    lib_ring
  | n + 1, k + 1 => by
    have ih1 := pp_diff x n (k + 1)
    have ih0 := pp_diff x n k
    rw [pp_succ, pp_succ, ih1, TrDiff.ch_succ, ih0]
    have e2 : pwR K x (k + 1 + 1) = K.mul (pwR K x (k + 1)) x := rfl
    rw [e2]
    generalize Pp K x n k = t
    generalize TrDiff.Ch K n (k + 1 + 1) = c2
    generalize TrDiff.Ch K n (k + 1) = c1
    generalize pwR K x (k + 1) = p
    lib_ring

theorem nn_add (a b : R) (ha : O.le K.zero a) (hb : O.le K.zero b) : O.le K.zero (K.add a b) :=
  O.le_trans _ _ _ (R2aAbs.leq K O K.zero (K.add K.zero K.zero) (by lib_ring)) (O.add_le_add _ _ _ _ ha hb)

theorem ch_nn (h1 : O.le K.zero K.one) : ∀ n k, O.le K.zero (TrDiff.Ch K n k)
  | 0, 0 => by show O.le K.zero K.one; exact h1
  | 0, _ + 1 => by show O.le K.zero K.zero; exact O.le_refl _
  | _ + 1, 0 => by show O.le K.zero K.one; exact h1
  | n + 1, k + 1 => by
    rw [TrDiff.ch_succ]
    exact nn_add K O _ _ (ch_nn h1 n (k + 1)) (ch_nn h1 n k)

theorem pw_nn (h1 : O.le K.zero K.one) (x : R) (hx0 : O.le K.zero x) : ∀ j, O.le K.zero (pwR K x j)
  | 0 => by show O.le K.zero K.one; exact h1
  | j + 1 => by
    show O.le K.zero (K.mul (pwR K x j) x)
    exact O.mul_nonneg _ _ (pw_nn h1 x hx0 j) hx0

theorem pw_le1 (h1 : O.le K.zero K.one) (p : R) (hp0 : O.le K.zero p) (hp1 : O.le p K.one) : ∀ m, O.le (pwR K p m) K.one
  | 0 => by show O.le K.one K.one; exact O.le_refl _
  | m + 1 => by
    show O.le (K.mul (pwR K p m) p) K.one
    have a := O.mul_le_mul_right _ _ p (pw_le1 h1 p hp0 hp1 m) hp0
    exact O.le_trans _ _ _ a (O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring)) hp1)

theorem one_le_pw (h1 : O.le K.zero K.one) (x : R) (hx0 : O.le K.zero x) : ∀ m, O.le K.one (pwR K (K.add K.one x) m)
  | 0 => by show O.le K.one K.one; exact O.le_refl _
  | m + 1 => by
    show O.le K.one (K.mul (pwR K (K.add K.one x) m) (K.add K.one x))
    have x1 : O.le K.zero (K.add K.one x) := nn_add K O _ _ h1 hx0
    have a := O.mul_le_mul_right _ _ (K.add K.one x) (one_le_pw h1 x hx0 m) x1
    have b : O.le K.one (K.add K.one x) :=
      O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring)) (O.add_le_add _ _ _ _ (O.le_refl K.one) hx0)
    exact O.le_trans _ _ _ b (O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring)) a)

theorem pp_le (h1 : O.le K.zero K.one) (x : R) (hx0 : O.le K.zero x) : ∀ n k, O.le (Pp K x n k) (pwR K (K.add K.one x) n)
  | 0, _ => by show O.le K.one K.one; exact O.le_refl _
  | n + 1, 0 => by
    rw [pp_zero]
    exact one_le_pw K O h1 x hx0 (n + 1)
  | n + 1, k + 1 => by
    rw [pp_succ]
    have e : pwR K (K.add K.one x) (n + 1) = K.mul (pwR K (K.add K.one x) n) (K.add K.one x) := rfl
    rw [e]
    have s := O.add_le_add _ _ _ _ (pp_le h1 x hx0 n (k + 1)) (O.mul_le_mul_right _ _ x (pp_le h1 x hx0 n k) hx0)
    refine O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) (O.le_trans _ _ _ s (R2aAbs.leq K O _ _ ?_))
    · generalize Pp K x n (k + 1) = a
      generalize Pp K x n k = b
      lib_ring
    · generalize pwR K (K.add K.one x) n = p
      lib_ring

theorem pw_mul (a b : R) : ∀ m, K.mul (pwR K a m) (pwR K b m) = pwR K (K.mul a b) m
  | 0 => by show K.mul K.one K.one = K.one; lib_ring
  | m + 1 => by
    show K.mul (K.mul (pwR K a m) a) (K.mul (pwR K b m) b) = K.mul (pwR K (K.mul a b) m) (K.mul a b)
    rw [← pw_mul a b m]
    generalize pwR K a m = p
    generalize pwR K b m = q
    lib_ring

/-- **(1 − x)^m · Pp m j ≤ 1** -/
theorem dec (h1 : O.le K.zero K.one) (x : R) (hx0 : O.le K.zero x) (hx1 : O.le x K.one) (n k : Nat) :
    O.le (K.mul (pwR K (K.add K.one (K.neg x)) n) (Pp K x n k)) K.one := by
  have y0 := VHPart.le_sub K O K.one x hx1
  have m := O.mul_le_mul_right _ _ (pwR K (K.add K.one (K.neg x)) n) (pp_le K O h1 x hx0 n k) (pw_nn K O h1 _ y0 n)
  have p0 : O.le K.zero (K.mul (K.add K.one x) (K.add K.one (K.neg x))) :=
    O.mul_nonneg _ _ (nn_add K O _ _ h1 hx0) y0
  have p1 : O.le (K.mul (K.add K.one x) (K.add K.one (K.neg x))) K.one := by
    apply VThetaLo.le_of_sub_nn K O
    exact O.le_trans _ _ _ (O.mul_nonneg _ _ hx0 hx0) (R2aAbs.leq K O _ _ (by lib_ring))
  have q := pw_le1 K O h1 _ p0 p1 n
  rw [← pw_mul] at q
  exact O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring)) (O.le_trans _ _ _ m q)

theorem pp_nn (h1 : O.le K.zero K.one) (x : R) (hx0 : O.le K.zero x) : ∀ n k, O.le K.zero (Pp K x n k)
  | 0, _ => by show O.le K.zero K.one; exact h1
  | _ + 1, 0 => by show O.le K.zero K.one; exact h1
  | n + 1, k + 1 => by
    rw [pp_succ]
    exact nn_add K O _ _ (pp_nn h1 x hx0 n (k + 1)) (O.mul_nonneg _ _ hx0 (pp_nn h1 x hx0 n k))

theorem term_le (h1 : O.le K.zero K.one) (x : R) (hx0 : O.le K.zero x) (n : Nat) :
    ∀ j, O.le (K.mul (TrDiff.Ch K n j) (pwR K x j)) (Pp K x n j)
  | 0 => by
    rw [TrDiff.ch_zero, pp_zero]
    exact R2aAbs.leq K O _ _ (by show K.mul K.one K.one = K.one; lib_ring)
  | j + 1 => by
    rw [pp_diff]
    have s := O.add_le_add _ _ _ _ (pp_nn K O h1 x hx0 n j) (O.le_refl (K.mul (TrDiff.Ch K n (j + 1)) (pwR K x (j + 1))))
    exact O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring)) s

/-- **(1 − x)^m · C(m,j)·x^j ≤ 1** -/
theorem dec_term (h1 : O.le K.zero K.one) (x : R) (hx0 : O.le K.zero x) (hx1 : O.le x K.one) (n j : Nat) :
    O.le (K.mul (pwR K (K.add K.one (K.neg x)) n) (K.mul (TrDiff.Ch K n j) (pwR K x j))) K.one := by
  have y0 := VHPart.le_sub K O K.one x hx1
  have a := O.mul_le_mul_right _ _ (pwR K (K.add K.one (K.neg x)) n) (term_le K O h1 x hx0 n j) (pw_nn K O h1 _ y0 n)
  have b := dec K O h1 x hx0 hx1 n j
  exact O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring)) (O.le_trans _ _ _ a (O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring)) b))

end VDecK

#print axioms VDecK.pp_zero
#print axioms VDecK.pp_succ
#print axioms VDecK.pp_diff
#print axioms VDecK.nn_add
#print axioms VDecK.ch_nn
#print axioms VDecK.pw_nn
#print axioms VDecK.pw_le1
#print axioms VDecK.one_le_pw
#print axioms VDecK.pp_le
#print axioms VDecK.pw_mul
#print axioms VDecK.dec
#print axioms VDecK.pp_nn
#print axioms VDecK.term_le
#print axioms VDecK.dec_term
