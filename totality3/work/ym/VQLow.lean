/-
  ym/VQLow — T45, G56e-4b5f (a), large L: the lower bound for Q = Z^{L²} used by the α_L head certificate.
      bern_low   0 ≤ Z ≤ 1  ⇒  1 − n(1 − Z) ≤ Z^n                (Bernoulli)
      pw_mono    0 ≤ a ≤ b  ⇒  a^k ≤ b^k
      pw_pow     (Z^a)^b = Z^{a·b}
      q_low      0 ≤ Z ≤ 1, 0 ≤ 1 − L(1 − Z)  ⇒  (1 − L(1 − Z))^L ≤ Z^{L·L}
  Lean 4 core only, no axioms.
-/
import ym.R2aAbs
import ym.SU2CharExp

namespace VQLow

open YMChain SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem bern_low (h1 : O.le K.zero K.one) (Z : R) (hZ0 : O.le K.zero Z) (hZ1 : O.le Z K.one) : ∀ n,
    O.le (K.add K.one (K.neg (K.mul (cN K n) (K.add K.one (K.neg Z))))) (LibRing.pw K Z n)
  | 0 => by
    show O.le (K.add K.one (K.neg (K.mul K.zero (K.add K.one (K.neg Z))))) K.one
    exact R2aAbs.leq K O _ _ (by lib_ring)
  | n + 1 => by
    have ih := bern_low h1 Z hZ0 hZ1 n
    have hy : O.le K.zero (K.add K.one (K.neg Z)) :=
      O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring : K.zero = K.add Z (K.neg Z)))
        (O.add_le_add _ _ _ _ hZ1 (O.le_refl _))
    have sq : O.le K.zero (K.mul (cN K n) (K.mul (K.add K.one (K.neg Z)) (K.add K.one (K.neg Z)))) :=
      O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 n) (O.mul_nonneg _ _ hy hy)
    have m := O.mul_le_mul_right _ _ Z ih hZ0
    show O.le (K.add K.one (K.neg (K.mul (K.add K.one (cN K n)) (K.add K.one (K.neg Z))))) (K.mul (LibRing.pw K Z n) Z)
    refine O.le_trans _ _ _ ?_ m
    have s := O.add_le_add _ _ _ _
      (O.le_refl (K.add K.one (K.neg (K.mul (K.add K.one (cN K n)) (K.add K.one (K.neg Z)))))) sq
    generalize cN K n = c at s ⊢
    exact O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring)) (O.le_trans _ _ _ s (R2aAbs.leq K O _ _ (by lib_ring)))

theorem pw_mono (a b : R) (ha : O.le K.zero a) (hab : O.le a b) (h1 : O.le K.zero K.one) : ∀ k,
    O.le (LibRing.pw K a k) (LibRing.pw K b k) ∧ O.le K.zero (LibRing.pw K a k)
  | 0 => ⟨O.le_refl _, h1⟩
  | k + 1 => by
    have ih := pw_mono a b ha hab h1 k
    have hb : O.le K.zero b := O.le_trans _ _ _ ha hab
    have hpb : O.le K.zero (LibRing.pw K b k) := O.le_trans _ _ _ ih.2 ih.1
    refine ⟨?_, O.mul_nonneg _ _ ih.2 ha⟩
    show O.le (K.mul (LibRing.pw K a k) a) (K.mul (LibRing.pw K b k) b)
    have s1 := O.mul_le_mul_right _ _ a ih.1 ha
    have s2 := O.mul_le_mul_right _ _ (LibRing.pw K b k) hab hpb
    exact O.le_trans _ _ _ s1 (O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring)) (O.le_trans _ _ _ s2 (R2aAbs.leq K O _ _ (by lib_ring))))

theorem pw_add (x : R) (a : Nat) : ∀ b, LibRing.pw K x (a + b) = K.mul (LibRing.pw K x a) (LibRing.pw K x b)
  | 0 => by
    show LibRing.pw K x a = K.mul (LibRing.pw K x a) K.one
    generalize LibRing.pw K x a = p; lib_ring
  | b + 1 => by
    show K.mul (LibRing.pw K x (a + b)) x = K.mul (LibRing.pw K x a) (K.mul (LibRing.pw K x b) x)
    rw [pw_add x a b]
    generalize LibRing.pw K x a = p; generalize LibRing.pw K x b = q; lib_ring

theorem pw_pow (x : R) (a : Nat) : ∀ b, LibRing.pw K (LibRing.pw K x a) b = LibRing.pw K x (a * b)
  | 0 => rfl
  | b + 1 => by
    show K.mul (LibRing.pw K (LibRing.pw K x a) b) (LibRing.pw K x a) = LibRing.pw K x (a * b + a)
    rw [pw_pow x a b, pw_add K x (a * b) a]

theorem q_low (h1 : O.le K.zero K.one) (Z : R) (hZ0 : O.le K.zero Z) (hZ1 : O.le Z K.one) (L : Nat)
    (hb : O.le K.zero (K.add K.one (K.neg (K.mul (cN K L) (K.add K.one (K.neg Z)))))) :
    O.le (LibRing.pw K (K.add K.one (K.neg (K.mul (cN K L) (K.add K.one (K.neg Z))))) L) (LibRing.pw K Z (L * L)) := by
  rw [← pw_pow K Z L L]
  exact (pw_mono K O _ _ hb (bern_low K O h1 Z hZ0 hZ1 L) h1 L).1

end VQLow

#print axioms VQLow.bern_low
#print axioms VQLow.pw_mono
#print axioms VQLow.pw_add
#print axioms VQLow.pw_pow
#print axioms VQLow.q_low
