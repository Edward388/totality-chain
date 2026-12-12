/-
  ym/VHx0 — T45, G56e-4b5f (a), large L, pair route (4b5f-6e, step e2): the x = 0 cell of the h-part inequality.
  With G_k = Σ_{i<k} Z^i and 0 ≤ Z ≤ 1:
      geo_split   G_{a+b} = G_a + Z^a·G_b
      geo_le      G_k ≤ k
      geo_ge      k·Z^k ≤ G_k
      bracket     (2n+2)·Z^{n+2}·G_n ≤ n·G_{2n+2}
      shift_cmp   (n+d)·Z^{n+d}·G_n ≤ n·Z^n·G_{n+d}   (x ≥ 0 cells: n = 2L+3, n+d = 4M+4)
  (n = 2L+3 gives (4L+8)Z^{2L+5}G_{2L+3} ≤ (2L+3)G_{4L+8}, i.e. g ≥ 0 after the factor (1 − Z)·p.)
  Lean 4 core only, no axioms.
-/
import ym.VQLow
import ym.BinAlt

namespace VHx0

open YMChain SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- G_k = Σ_{i<k} Z^i -/
def G (Z : R) : Nat → R
  | 0 => K.zero
  | k + 1 => K.add (G Z k) (LibRing.pw K Z k)

theorem geo_split (Z : R) (a : Nat) : ∀ b, G K Z (a + b) = K.add (G K Z a) (K.mul (LibRing.pw K Z a) (G K Z b))
  | 0 => by show G K Z a = K.add (G K Z a) (K.mul (LibRing.pw K Z a) K.zero); generalize G K Z a = g; lib_ring
  | b + 1 => by
    show K.add (G K Z (a + b)) (LibRing.pw K Z (a + b))
      = K.add (G K Z a) (K.mul (LibRing.pw K Z a) (K.add (G K Z b) (LibRing.pw K Z b)))
    rw [geo_split Z a b, VQLow.pw_add K Z a b]
    generalize G K Z a = g; generalize G K Z b = h; generalize LibRing.pw K Z a = p; generalize LibRing.pw K Z b = q
    lib_ring

/-- 0 ≤ Z^k ≤ 1 -/
theorem pw_unit (h1 : O.le K.zero K.one) (Z : R) (hZ0 : O.le K.zero Z) (hZ1 : O.le Z K.one) : ∀ k,
    O.le K.zero (LibRing.pw K Z k) ∧ O.le (LibRing.pw K Z k) K.one
  | 0 => ⟨h1, O.le_refl _⟩
  | k + 1 => by
    have ih := pw_unit h1 Z hZ0 hZ1 k
    refine ⟨O.mul_nonneg _ _ ih.1 hZ0, ?_⟩
    show O.le (K.mul (LibRing.pw K Z k) Z) K.one
    have s := O.mul_le_mul_right _ _ Z ih.2 hZ0
    exact O.le_trans _ _ _ s (O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring)) hZ1)

/-- Z^{k+1} ≤ Z^k -/
theorem pw_dec (h1 : O.le K.zero K.one) (Z : R) (hZ0 : O.le K.zero Z) (hZ1 : O.le Z K.one) (k : Nat) :
    O.le (LibRing.pw K Z (k + 1)) (LibRing.pw K Z k) := by
  show O.le (K.mul (LibRing.pw K Z k) Z) (LibRing.pw K Z k)
  have s := O.mul_le_mul_right _ _ (LibRing.pw K Z k) hZ1 (pw_unit K O h1 Z hZ0 hZ1 k).1
  exact O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring)) (O.le_trans _ _ _ s (R2aAbs.leq K O _ _ (by lib_ring)))

/-- Z^m ≤ Z^k for k ≤ m -/
theorem pw_anti (h1 : O.le K.zero K.one) (Z : R) (hZ0 : O.le K.zero Z) (hZ1 : O.le Z K.one) (k : Nat) : ∀ d,
    O.le (LibRing.pw K Z (k + d)) (LibRing.pw K Z k)
  | 0 => O.le_refl _
  | d + 1 => O.le_trans _ _ _ (pw_dec K O h1 Z hZ0 hZ1 (k + d)) (pw_anti h1 Z hZ0 hZ1 k d)

theorem geo_le (h1 : O.le K.zero K.one) (Z : R) (hZ0 : O.le K.zero Z) (hZ1 : O.le Z K.one) : ∀ k,
    O.le (G K Z k) (cN K k)
  | 0 => O.le_refl _
  | k + 1 => by
    show O.le (K.add (G K Z k) (LibRing.pw K Z k)) (cN K (k + 1))
    rw [BinAlt.cN_succ]
    exact O.add_le_add _ _ _ _ (geo_le h1 Z hZ0 hZ1 k) (pw_unit K O h1 Z hZ0 hZ1 k).2

/-- k·Z^m ≤ G_k for k ≤ m, stated with m = k + d -/
theorem geo_ge (h1 : O.le K.zero K.one) (Z : R) (hZ0 : O.le K.zero Z) (hZ1 : O.le Z K.one) (d : Nat) : ∀ k,
    O.le (K.mul (cN K k) (LibRing.pw K Z (k + d))) (G K Z k)
  | 0 => R2aAbs.leq K O _ _ (by show K.mul K.zero (LibRing.pw K Z (0 + d)) = K.zero; generalize LibRing.pw K Z (0 + d) = p; lib_ring)
  | k + 1 => by
    show O.le (K.mul (cN K (k + 1)) (LibRing.pw K Z (k + 1 + d))) (K.add (G K Z k) (LibRing.pw K Z k))
    rw [BinAlt.cN_succ]
    have ih := geo_ge h1 Z hZ0 hZ1 d k
    have a1 : O.le (LibRing.pw K Z (k + 1 + d)) (LibRing.pw K Z (k + d)) := by
      rw [show k + 1 + d = k + d + 1 by lib_nat]; exact pw_dec K O h1 Z hZ0 hZ1 (k + d)
    have a2 : O.le (LibRing.pw K Z (k + 1 + d)) (LibRing.pw K Z k) := by
      rw [show k + 1 + d = k + (1 + d) by lib_nat]; exact pw_anti K O h1 Z hZ0 hZ1 k (1 + d)
    have m1 := O.mul_le_mul_right _ _ (cN K k) a1 (SU2CharExp.cN_nn K O h1 k)
    have c1 : O.le (K.mul (cN K k) (LibRing.pw K Z (k + 1 + d))) (G K Z k) :=
      O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring))
        (O.le_trans _ _ _ m1 (O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring)) ih))
    exact O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring)) (O.add_le_add _ _ _ _ c1 a2)

theorem bracket (h1 : O.le K.zero K.one) (Z : R) (hZ0 : O.le K.zero Z) (hZ1 : O.le Z K.one) (n : Nat) :
    O.le (K.mul (cN K (2 * n + 2)) (K.mul (LibRing.pw K Z (n + 2)) (G K Z n)))
      (K.mul (cN K n) (G K Z (2 * n + 2))) := by
  -- G_{2n+2} = G_{n+2} + Z^{n+2} G_n ;  2n+2 = n + (n+2)
  rw [show 2 * n + 2 = (n + 2) + n by lib_nat, geo_split K Z (n + 2) n, SU2Char.cN_add K (n + 2) n]
  have gl := geo_le K O h1 Z hZ0 hZ1 n
  have gg : O.le (K.mul (cN K (n + 2)) (LibRing.pw K Z (n + 2))) (G K Z (n + 2)) := geo_ge K O h1 Z hZ0 hZ1 0 (n + 2)
  have pz := (pw_unit K O h1 Z hZ0 hZ1 (n + 2)).1
  -- (n+2) Z^{n+2} G_n ≤ (n+2) Z^{n+2} · n ≤ n · G_{n+2}
  have t1 := O.mul_le_mul_right _ _ (K.mul (cN K (n + 2)) (LibRing.pw K Z (n + 2))) gl
    (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 (n + 2)) pz)
  have t2 := O.mul_le_mul_right _ _ (cN K n) gg (SU2CharExp.cN_nn K O h1 n)
  have s := O.add_le_add _ _ _ _ (O.le_trans _ _ _ t1 (O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring)) t2))
    (O.le_refl (K.mul (cN K n) (K.mul (LibRing.pw K Z (n + 2)) (G K Z n))))
  exact O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring)) (O.le_trans _ _ _ s (R2aAbs.leq K O _ _ (by lib_ring)))

/-- (n+d)·Z^{n+d}·G_n ≤ n·Z^n·G_{n+d}  (both sides end at exponent 2n+d; the right one is spread lower) -/
theorem shift_cmp (h1 : O.le K.zero K.one) (Z : R) (hZ0 : O.le K.zero Z) (hZ1 : O.le Z K.one) (n d : Nat) :
    O.le (K.mul (cN K (n + d)) (K.mul (LibRing.pw K Z (n + d)) (G K Z n)))
      (K.mul (cN K n) (K.mul (LibRing.pw K Z n) (G K Z (n + d)))) := by
  have e : G K Z (n + d) = G K Z (d + n) := by rw [show n + d = d + n by lib_nat]
  rw [e, geo_split K Z d n, SU2Char.cN_add K n d, VQLow.pw_add K Z n d]
  have gl := geo_le K O h1 Z hZ0 hZ1 n
  have gg : O.le (K.mul (cN K d) (LibRing.pw K Z d)) (G K Z d) := geo_ge K O h1 Z hZ0 hZ1 0 d
  have pn := (pw_unit K O h1 Z hZ0 hZ1 n).1
  have pd := (pw_unit K O h1 Z hZ0 hZ1 d).1
  -- n·Z^n·G_{d+n} = n·Z^n·G_d + n·Z^n·Z^d·G_n ;  d·Z^n Z^d·G_n ≤ d·Z^n Z^d·n ≤ n·Z^n·G_d
  have t1 := O.mul_le_mul_right _ _ (K.mul (cN K d) (K.mul (LibRing.pw K Z n) (LibRing.pw K Z d))) gl
    (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 d) (O.mul_nonneg _ _ pn pd))
  have t2 := O.mul_le_mul_right _ _ (K.mul (cN K n) (LibRing.pw K Z n)) gg
    (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 n) pn)
  have s := O.add_le_add _ _ _ _ (O.le_trans _ _ _ t1 (O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring)) t2))
    (O.le_refl (K.mul (cN K n) (K.mul (K.mul (LibRing.pw K Z n) (LibRing.pw K Z d)) (G K Z n))))
  exact O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring)) (O.le_trans _ _ _ s (R2aAbs.leq K O _ _ (by lib_ring)))

end VHx0

#print axioms VHx0.geo_split
#print axioms VHx0.pw_unit
#print axioms VHx0.pw_dec
#print axioms VHx0.pw_anti
#print axioms VHx0.geo_le
#print axioms VHx0.geo_ge
#print axioms VHx0.bracket
#print axioms VHx0.shift_cmp
