/-
  ym/ThetaLow — T45, G78m route (f), part 4a: an elementary lower bound for ϑ₃.
    bern     0 ≤ y ≤ 1:  y^m ≥ 1 − m (1 − y)
    tU_low   g m ≤ g c for c ≤ K  ⇒  (2K + 1) g m ≤ U_K(g)
    tU_mono  g ≥ 0  ⇒  U_K(g) ≤ U_{K+n}(g)
    th3_low  K ≤ N:  (2K + 1)(1 − K²(1 − y)) ≤ U_N(y^{c²}) = ϑ₃⁽ᴺ⁾(y)
  With K²(1 − y) ≤ 1/2 this gives ϑ₃⁽ᴺ⁾(y) ≥ K + 1/2 ~ (1 − y)^{−1/2}/√2.
  Lean 4 core only, no axioms.
-/
import ym.ThetaDup5
import ym.SU2CharExp

namespace ThetaLow

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem le_of_sub (a b : R) (h : O.le K.zero (K.add b (K.neg a))) : O.le a b := by
  have := O.add_le_add _ _ _ _ (O.le_refl a) h
  rw [DetChain.add_zero', show K.add a (K.add b (K.neg a)) = b by lib_ring] at this
  exact this

/-- **Bernoulli**: y^m ≥ 1 − m(1 − y) for 0 ≤ y ≤ 1 -/
theorem bern (h1 : O.le K.zero K.one) (y : R) (hy0 : O.le K.zero y) (hy1 : O.le y K.one) :
    ∀ m, O.le (K.add K.one (K.neg (K.mul (cN K m) (K.add K.one (K.neg y))))) (pwR K y m)
  | 0 => by
    show O.le (K.add K.one (K.neg (K.mul K.zero (K.add K.one (K.neg y))))) K.one
    rw [show K.add K.one (K.neg (K.mul K.zero (K.add K.one (K.neg y)))) = K.one by lib_ring]
    exact O.le_refl _
  | m + 1 => by
    have ih := bern h1 y hy0 hy1 m
    have a := O.mul_le_mul_right _ _ _ ih hy0
    have he : O.le K.zero (K.add K.one (K.neg y)) := AltSum.le_sub K O _ _ hy1
    have hq : O.le K.zero (K.mul (cN K m) (K.mul (K.add K.one (K.neg y)) (K.add K.one (K.neg y)))) :=
      O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 m) (O.mul_nonneg _ _ he he)
    have b : O.le (K.add K.one (K.neg (K.mul (cN K (m + 1)) (K.add K.one (K.neg y)))))
        (K.mul (K.add K.one (K.neg (K.mul (cN K m) (K.add K.one (K.neg y))))) y) := by
      apply le_of_sub K O
      have e : K.add (K.mul (K.add K.one (K.neg (K.mul (cN K m) (K.add K.one (K.neg y))))) y)
            (K.neg (K.add K.one (K.neg (K.mul (cN K (m + 1)) (K.add K.one (K.neg y))))))
          = K.mul (cN K m) (K.mul (K.add K.one (K.neg y)) (K.add K.one (K.neg y))) := by
        show K.add (K.mul (K.add K.one (K.neg (K.mul (cN K m) (K.add K.one (K.neg y))))) y)
            (K.neg (K.add K.one (K.neg (K.mul (K.add K.one (cN K m)) (K.add K.one (K.neg y)))))) = _
        generalize cN K m = c
        lib_ring
      rw [e]
      exact hq
    exact O.le_trans _ _ _ b a

/-- **(2K + 1) g m ≤ U_K(g)** when g m ≤ g c for c ≤ K -/
theorem tU_low (g : Nat → R) (m : Nat) : ∀ k, (∀ c, c ≤ k → O.le (g m) (g c)) →
    O.le (K.mul (cN K (2 * k + 1)) (g m)) (AltDiff.tU K g k)
  | 0, h => by
    show O.le (K.mul (K.add K.one K.zero) (g m)) (g 0)
    rw [show K.mul (K.add K.one K.zero) (g m) = g m by lib_ring]
    exact h 0 (Nat.le_refl 0)
  | k + 1, h => by
    have ih := tU_low g m k (fun c hc => h c (Nat.le_succ_of_le hc))
    have hl := h (k + 1) (Nat.le_refl _)
    have hs := O.add_le_add _ _ _ _ ih (O.add_le_add _ _ _ _ hl hl)
    have ec : cN K (2 * (k + 1) + 1) = K.add (cN K (2 * k + 1)) (K.add K.one (K.add K.one K.zero)) := by
      rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by lib_nat, cN_add]
      rfl
    show O.le (K.mul (cN K (2 * (k + 1) + 1)) (g m)) (K.add (AltDiff.tU K g k) (K.mul (AltDiff.two K) (g (k + 1))))
    have e1 : K.mul (K.add (cN K (2 * k + 1)) (K.add K.one (K.add K.one K.zero))) (g m)
        = K.add (K.mul (cN K (2 * k + 1)) (g m)) (K.add (g m) (g m)) := by
      generalize cN K (2 * k + 1) = C
      lib_ring
    have e2 : K.mul (AltDiff.two K) (g (k + 1)) = K.add (g (k + 1)) (g (k + 1)) := by
      unfold AltDiff.two; lib_ring
    rw [ec, e1, e2]
    exact hs

/-- U_K(g) ≤ U_{K+n}(g) for g ≥ 0 -/
theorem tU_mono (h1 : O.le K.zero K.one) (g : Nat → R) (hg : ∀ c, O.le K.zero (g c)) (k : Nat) :
    ∀ n, O.le (AltDiff.tU K g k) (AltDiff.tU K g (k + n))
  | 0 => O.le_refl _
  | n + 1 => by
    have ih := tU_mono h1 g hg k n
    show O.le (AltDiff.tU K g k) (K.add (AltDiff.tU K g (k + n)) (K.mul (AltDiff.two K) (g (k + n + 1))))
    have hp : O.le K.zero (K.mul (AltDiff.two K) (g (k + n + 1))) :=
      O.mul_nonneg _ _ (ThetaDup5.two_nn K O h1) (hg _)
    have := O.add_le_add _ _ _ _ ih hp
    rw [DetChain.add_zero'] at this
    exact this

/-- **ϑ₃ lower bound**: K ≤ N ⇒ (2K + 1)(1 − K²(1 − y)) ≤ U_N(y^{c²}) -/
theorem th3_low (h1 : O.le K.zero K.one) (y : R) (hy0 : O.le K.zero y) (hy1 : O.le y K.one) (k N : Nat) (hk : k ≤ N) :
    O.le (K.mul (cN K (2 * k + 1)) (K.add K.one (K.neg (K.mul (cN K (k * k)) (K.add K.one (K.neg y))))))
      (AltDiff.tU K (fun c => pwR K y (c * c)) N) := by
  have b := bern K O h1 y hy0 hy1 (k * k)
  have s1 : O.le (K.mul (cN K (2 * k + 1)) (K.add K.one (K.neg (K.mul (cN K (k * k)) (K.add K.one (K.neg y))))))
      (K.mul (cN K (2 * k + 1)) (pwR K y (k * k))) := by
    rw [K.mul_comm (cN K (2 * k + 1)), K.mul_comm (cN K (2 * k + 1))]
    exact O.mul_le_mul_right _ _ _ b (SU2CharExp.cN_nn K O h1 _)
  have s2 := tU_low K O (fun c => pwR K y (c * c)) k k
    (fun c hc => ConeBound.pw_anti K O h1 y hy0 hy1 _ _ (Nat.mul_le_mul hc hc))
  match ThetaDup2.le_ex k N hk with
  | ⟨n, hn⟩ =>
    have s3 := tU_mono K O h1 (fun c => pwR K y (c * c)) (fun c => ThetaDup5.pw_nn K O y hy0 h1 _) k n
    rw [← hn] at s3
    exact O.le_trans _ _ _ s1 (O.le_trans _ _ _ s2 s3)

end ThetaLow

#print axioms ThetaLow.le_of_sub
#print axioms ThetaLow.bern
#print axioms ThetaLow.tU_low
#print axioms ThetaLow.tU_mono
#print axioms ThetaLow.th3_low
