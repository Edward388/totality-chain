/-
  ym/VDecay2 — T45, W-pos single-ball route (W2): Gaussian-type decay of Z^n = (1 − x)^n in polynomial form.
      tri n = n(n−1)/2  (tri 0 = 0, tri (n+1) = tri n + n)
      bin_lo   0 ≤ x  ⇒  1 + n·x + tri(n)·x² ≤ (1 + x)^n
      pw_le1   0 ≤ c ≤ 1  ⇒  0 ≤ c^n ≤ 1
      decay    0 ≤ x ≤ 1  ⇒  (1 − x)^n·(1 + n·x + tri(n)·x²) ≤ 1          ((1 − x)^n(1 + x)^n = (1 − x²)^n ≤ 1)
  Lean 4 core only, no axioms.
-/
import ym.B2Box
import ym.R2aAbs

namespace VDecay2

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def tri : Nat → Nat
  | 0 => 0
  | n + 1 => tri n + n

theorem cN_succ' (N : Nat) : cN K (N + 1) = K.add (cN K N) K.one := by
  unfold SU2Char.cN
  show K.add K.one _ = _
  lib_ring

/-- the lower binomial bound of order two -/
theorem bin_lo (h1 : O.le K.zero K.one) (x : R) (hx : O.le K.zero x) : ∀ n,
    O.le (K.add (K.add K.one (K.mul (cN K n) x)) (K.mul (cN K (tri n)) (K.mul x x))) (pwR K (K.add K.one x) n)
  | 0 => by
    show O.le (K.add (K.add K.one (K.mul (cN K 0) x)) (K.mul (cN K 0) (K.mul x x))) K.one
    apply R2aAbs.leq K O
    unfold SU2Char.cN
    show K.add (K.add K.one (K.mul K.zero x)) (K.mul K.zero (K.mul x x)) = K.one
    lib_ring
  | n + 1 => by
    have ih := bin_lo h1 x hx n
    have hx1 : O.le K.zero (K.add K.one x) :=
      O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring)) (O.add_le_add _ _ _ _ h1 hx)
    have m := O.mul_le_mul_right _ _ (K.add K.one x) ih hx1
    have c3 : O.le K.zero (K.mul (cN K (tri n)) (K.mul x (K.mul x x))) :=
      O.mul_nonneg _ _ (B2Box.cN_nn K O h1 _) (O.mul_nonneg _ _ hx (O.mul_nonneg _ _ hx hx))
    show O.le _ (K.mul (pwR K (K.add K.one x) n) (K.add K.one x))
    refine O.le_trans _ _ _ ?_ m
    have s := O.add_le_add _ _ _ _ (O.le_refl (K.add (K.add K.one (K.mul (cN K (n + 1)) x)) (K.mul (cN K (tri (n + 1))) (K.mul x x)))) c3
    refine O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring)) (O.le_trans _ _ _ s (R2aAbs.leq K O _ _ ?_))
    show K.add (K.add (K.add K.one (K.mul (cN K (n + 1)) x)) (K.mul (cN K (tri n + n)) (K.mul x x)))
        (K.mul (cN K (tri n)) (K.mul x (K.mul x x)))
      = K.mul (K.add (K.add K.one (K.mul (cN K n) x)) (K.mul (cN K (tri n)) (K.mul x x))) (K.add K.one x)
    rw [cN_succ' K n, SU2Char.cN_add K (tri n) n]
    generalize cN K n = c
    generalize cN K (tri n) = t
    lib_ring

theorem pw_le1 (h1 : O.le K.zero K.one) (c : R) (h0 : O.le K.zero c) (hc : O.le c K.one) : ∀ n,
    O.le K.zero (pwR K c n) ∧ O.le (pwR K c n) K.one
  | 0 => ⟨h1, O.le_refl _⟩
  | n + 1 => by
    have ih := pw_le1 h1 c h0 hc n
    refine ⟨O.mul_nonneg _ _ ih.1 h0, ?_⟩
    show O.le (K.mul (pwR K c n) c) K.one
    have s1 := O.mul_le_mul_right _ _ c ih.2 h0
    exact O.le_trans _ _ _ s1 (O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring)) hc)

theorem pwR_mul' (a b : R) : ∀ n, pwR K (K.mul a b) n = K.mul (pwR K a n) (pwR K b n)
  | 0 => by show K.one = K.mul K.one K.one; lib_ring
  | n + 1 => by
    show K.mul (pwR K (K.mul a b) n) (K.mul a b) = K.mul (K.mul (pwR K a n) a) (K.mul (pwR K b n) b)
    rw [pwR_mul' a b n]
    generalize pwR K a n = p
    generalize pwR K b n = q
    lib_ring

/-- **the decay bound** -/
theorem decay (h1 : O.le K.zero K.one) (x : R) (hx0 : O.le K.zero x) (hx1 : O.le x K.one) (n : Nat) :
    O.le (K.mul (pwR K (K.add K.one (K.neg x)) n) (K.add (K.add K.one (K.mul (cN K n) x)) (K.mul (cN K (tri n)) (K.mul x x))))
      K.one := by
  have hz : O.le K.zero (K.add K.one (K.neg x)) :=
    O.le_trans _ _ _ (R2aAbs.leq K O K.zero (K.add x (K.neg x)) (by lib_ring)) (O.add_le_add _ _ _ _ hx1 (O.le_refl (K.neg x)))
  have hz1 : O.le (K.add K.one (K.neg x)) K.one :=
    O.le_trans _ _ _ (O.add_le_add _ _ _ _ (O.le_refl K.one) (R2aAbs.negle K O _ _ hx0)) (R2aAbs.leq K O _ _ (by lib_ring))
  have pz := pw_le1 K O h1 _ hz hz1 n
  have b := bin_lo K O h1 x hx0 n
  have m := O.mul_le_mul_right _ _ (pwR K (K.add K.one (K.neg x)) n) b pz.1
  -- (1 + x)^n (1 − x)^n = (1 − x²)^n ≤ 1
  have hq0 : O.le K.zero (K.add K.one (K.neg (K.mul x x))) := by
    have xx : O.le (K.mul x x) (K.mul K.one K.one) :=
      O.le_trans _ _ _ (O.mul_le_mul_right _ _ x hx1 hx0) (O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring))
        (O.mul_le_mul_right _ _ K.one hx1 h1))
    have s := O.add_le_add _ _ _ _ xx (O.le_refl (K.neg (K.mul x x)))
    exact O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring)) (O.le_trans _ _ _ s (R2aAbs.leq K O _ _ (by lib_ring)))
  have hq1 : O.le (K.add K.one (K.neg (K.mul x x))) K.one := by
    have s := O.add_le_add _ _ _ _ (O.le_refl K.one) (R2aAbs.negle K O _ _ (O.mul_nonneg _ _ hx0 hx0))
    exact O.le_trans _ _ _ s (R2aAbs.leq K O _ _ (by lib_ring))
  have pq := (pw_le1 K O h1 _ hq0 hq1 n).2
  have e : K.mul (pwR K (K.add K.one x) n) (pwR K (K.add K.one (K.neg x)) n) = pwR K (K.add K.one (K.neg (K.mul x x))) n := by
    rw [← pwR_mul' K]
    have e2 : K.mul (K.add K.one x) (K.add K.one (K.neg x)) = K.add K.one (K.neg (K.mul x x)) := by lib_ring
    rw [e2]
  rw [e] at m
  exact O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring)) (O.le_trans _ _ _ m pq)

end VDecay2

#print axioms VDecay2.cN_succ'
#print axioms VDecay2.bin_lo
#print axioms VDecay2.pw_le1
#print axioms VDecay2.pwR_mul'
#print axioms VDecay2.decay
