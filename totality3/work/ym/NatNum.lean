/-
  ym/NatNum — T45, CL1-b3 (Band0, region of BandP, step 47m-15fh): **the inequalities of natural numbers which ym/ZlNum leaves open**.
  W and E are at most 2^t, t ≤ W, b ≤ n ≤ W, and d = k₄ = 400 t n, k₂ = W^4, S₀ = W^3, K = E^4 W^13, KK = the number of the classes for kn = K.
    s0_n    d + 2 ≤ W^3
    kk_n    KK ≤ 2^(16 (17 t + 2))
    ab_n    ((E^12 W^4 d + 2)²)^b ≤ 2^(40 t b)
    n20, n4, nG   **the three conditions of ym/ZlNum.zl**
    g_n     the number of the grid points in one direction is at most 2^(60 t)
  BandP, Band0 and T45 stay open.  Natural numbers.  Lean 4 core only, no axioms.
-/
import ym.WidNum
import ym.GridKey

namespace NatNum

open WidNum (pos pwa)

theorem two (n : Nat) : 1 ≤ 2 ^ n := pos 2 (by decide) n

theorem up (a b : Nat) (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul (Nat.le_refl _) (by decide : 1 ≤ 2)))

theorem mb (a b : Nat) (h : a ≤ b) : ∀ n, a ^ n ≤ b ^ n
  | 0 => Nat.le_refl _
  | n + 1 => Nat.mul_le_mul (mb a b h n) h

theorem pp (a : Nat) : ∀ n, (2 ^ a) ^ n = 2 ^ (a * n)
  | 0 => rfl
  | n + 1 => by
    show (2 ^ a) ^ n * 2 ^ a = 2 ^ (a * n + a)
    rw [pp a n, pwa]

theorem le_p {x a : Nat} (h : x ≤ 2 ^ a) (n : Nat) : x ^ n ≤ 2 ^ (a * n) := Nat.le_trans (mb _ _ h n) (Nat.le_of_eq (pp a n))

theorem ml {x y a b : Nat} (h : x ≤ 2 ^ a) (k : y ≤ 2 ^ b) : x * y ≤ 2 ^ (a + b) := Nat.le_trans (Nat.mul_le_mul h k) (Nat.le_of_eq (pwa 2 a b).symm)

theorem ad2 (x a : Nat) (h : x ≤ 2 ^ a) : x + 2 ≤ 2 ^ (a + 2) := by
  have t := two a
  show x + 2 ≤ 2 ^ a * 2 * 2
  refine Nat.le_trans (Nat.add_le_add h (Nat.mul_le_mul (Nat.le_refl 2) t)) ?_
  refine Nat.le_trans (Nat.le_add_right _ (2 ^ a)) (Nat.le_of_eq ?_)
  generalize 2 ^ a = p
  lib_nat

/-- the number of the classes -/
theorem pr_e (M b : Nat) : ∀ a, GridKey.pr M a b = M * a + b
  | 0 => by
    show b = M * 0 + b
    lib_nat
  | a + 1 => by
    show M + GridKey.pr M a b = M * (a + 1) + b
    rw [pr_e M b a]
    lib_nat

theorem sz_e (M : Nat) : ∀ n, GridKey.sz M n = M ^ n
  | 0 => rfl
  | n + 1 => by
    show GridKey.pr M (GridKey.sz M n) 0 = M ^ n * M
    rw [pr_e, sz_e M n]
    generalize M ^ n = p
    lib_nat

theorem ds (a b c : Nat) : a * c + b * c = (a + b) * c := by lib_nat

section
variable (W E t n b : Nat) (hW : 65536 ≤ W) (h1 : W ≤ 2 ^ t) (h2 : E ≤ 2 ^ t) (t1 : 16 ≤ t) (ht : t ≤ W) (hn : n ≤ W) (hb : b ≤ n) (b1 : 1 ≤ b)

include hW ht hn in
theorem s0_n : 400 * (t * n) + 2 ≤ W ^ 3 := by
  have W1 : 1 ≤ W := Nat.le_trans (by decide) hW
  have a := Nat.mul_le_mul (Nat.le_refl 400) (Nat.mul_le_mul ht hn)
  have c := Nat.mul_le_mul (Nat.le_refl 2) (Nat.mul_le_mul W1 W1)
  refine Nat.le_trans (Nat.add_le_add a c) ?_
  rw [show 400 * (W * W) + 2 * (W * W) = (400 + 2) * (W * W) from ds 400 2 (W * W)]
  refine Nat.le_trans (Nat.mul_le_mul (Nat.le_trans (by decide : 400 + 2 ≤ 65536) hW) (Nat.le_refl (W * W))) (Nat.le_of_eq ?_)
  show W * (W * W) = 1 * W * W * W
  lib_nat

include h1 h2 in
theorem k_n : E ^ 4 * W ^ 13 ≤ 2 ^ (17 * t) := by
  refine Nat.le_trans (ml (le_p h2 4) (le_p h1 13)) (Nat.le_of_eq (congrArg _ ?_))
  lib_nat

include h1 h2 in
theorem kk_n : GridKey.sz (GridKey.sz (E ^ 4 * W ^ 13 + E ^ 4 * W ^ 13 + 1) 4) 4 ≤ 2 ^ ((17 * t + 2) * 4 * 4) := by
  have k := k_n W E t h1 h2
  rw [sz_e, sz_e]
  refine le_p (le_p ?_ 4) 4
  generalize E ^ 4 * W ^ 13 = x at k ⊢
  have p := two (17 * t)
  show _ ≤ 2 ^ (17 * t) * 2 * 2
  refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add k k) p) (Nat.le_trans (Nat.le_add_right _ (2 ^ (17 * t))) (Nat.le_of_eq ?_))
  generalize 2 ^ (17 * t) = q
  lib_nat

include hW h1 h2 t1 ht hn in
theorem a_n : (E ^ 12 * W ^ 4 * (400 * (t * n)) + 2) * (E ^ 12 * W ^ 4 * (400 * (t * n)) + 2) ≤ 2 ^ (40 * t) := by
  have s := Nat.le_trans (Nat.le_add_right _ 2) (Nat.le_trans (s0_n W t n hW ht hn) (le_p h1 3))
  have a := ad2 _ _ (ml (ml (le_p h2 12) (le_p h1 4)) s)
  have e : t * 12 + t * 4 + t * 3 + 2 ≤ 20 * t := Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (by decide) t1) _) (Nat.le_of_eq (by lib_nat))
  have c := Nat.le_trans a (up _ _ e)
  refine Nat.le_trans (ml c c) (Nat.le_of_eq (congrArg _ ?_))
  lib_nat

include hW h1 h2 t1 ht hn in
theorem ab_n : ((E ^ 12 * W ^ 4 * (400 * (t * n)) + 2) * (E ^ 12 * W ^ 4 * (400 * (t * n)) + 2)) ^ b ≤ 2 ^ (40 * t * b) := le_p (a_n W E t n hW h1 h2 t1 ht hn) b

theorem tb (k t n b : Nat) (hb : b ≤ n) : k * t * b ≤ k * (t * n) := by
  refine Nat.le_trans (Nat.mul_le_mul (Nat.le_refl (k * t)) hb) (Nat.le_of_eq ?_)
  lib_nat

include t1 hb b1 in
theorem one_t : t ≤ t * n ∧ 16 ≤ t * n ∧ b ≤ t * n := by
  have n1 := Nat.le_trans b1 hb
  have x : t ≤ t * n := Nat.le_trans (Nat.le_of_eq (Nat.mul_one t).symm) (Nat.mul_le_mul (Nat.le_refl t) n1)
  refine ⟨x, Nat.le_trans t1 x, Nat.le_trans hb ?_⟩
  exact Nat.le_trans (Nat.le_of_eq (Nat.one_mul n).symm) (Nat.mul_le_mul (Nat.le_trans (by decide) t1) (Nat.le_refl n))

include hW h1 h2 t1 ht hn hb b1 in
/-- **the first condition** -/
theorem n20 : 20 * (GridKey.sz (GridKey.sz (E ^ 4 * W ^ 13 + E ^ 4 * W ^ 13 + 1) 4) 4 * 2 ^ b * ((E ^ 12 * W ^ 4 * (400 * (t * n)) + 2) * (E ^ 12 * W ^ 4 * (400 * (t * n)) + 2)) ^ b) ≤ 2 ^ (400 * (t * n)) := by
  obtain ⟨x1, x2, x3⟩ := one_t t n b t1 hb b1
  refine Nat.le_trans (ml (by decide : 20 ≤ 2 ^ 5) (ml (ml (kk_n W E t h1 h2) (Nat.le_refl _)) (ab_n W E t n b hW h1 h2 t1 ht hn))) (up _ _ ?_)
  have q := tb 40 t n b hb
  have x4 : (17 * t + 2) * 4 * 4 ≤ 272 * (t * n) + 32 := Nat.le_trans (Nat.le_of_eq (by lib_nat : (17 * t + 2) * 4 * 4 = 272 * t + 32)) (Nat.add_le_add_right (Nat.mul_le_mul (Nat.le_refl 272) x1) 32)
  refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add x4 x3) q) 5) ?_
  generalize t * n = m at x2 ⊢
  have y := Nat.mul_le_mul (Nat.le_refl 87) (Nat.le_trans (by decide : 1 ≤ 16) x2)
  refine Nat.le_trans (Nat.le_trans (Nat.le_of_eq (by lib_nat : 5 + (272 * m + 32 + m + 40 * m) = 313 * m + 37)) (Nat.add_le_add_left (Nat.le_trans (by decide : 37 ≤ 87 * 1) y) _)) (Nat.le_of_eq ?_)
  lib_nat

include hW h1 h2 t1 ht hn hb b1 in
/-- **the second condition** -/
theorem n4 : 2 * ((E ^ 12 * W ^ 4 * (400 * (t * n)) + 2) * (E ^ 12 * W ^ 4 * (400 * (t * n)) + 2)) ^ b ≤ 2 ^ (400 * (t * n)) := by
  obtain ⟨x1, x2, x3⟩ := one_t t n b t1 hb b1
  refine Nat.le_trans (ml (by decide : 2 ≤ 2 ^ 1) (ab_n W E t n b hW h1 h2 t1 ht hn)) (up _ _ ?_)
  have q := tb 40 t n b hb
  generalize t * n = m at x2 q ⊢
  have y := Nat.mul_le_mul (Nat.le_refl 360) (Nat.le_trans (by decide : 1 ≤ 16) x2)
  refine Nat.le_trans (Nat.add_le_add (Nat.le_trans (by decide : 1 ≤ 360 * 1) y) q) (Nat.le_of_eq ?_)
  lib_nat

include hW t1 ht hn hb b1 in
/-- **the third condition** -/
theorem nG (G : Nat) (hG : G ≤ 2 ^ (60 * t)) : 2 * (2 ^ (400 * (t * n)) * G ^ (b + b + b)) ≤ 2 ^ (W ^ 4) := by
  obtain ⟨x1, x2, x3⟩ := one_t t n b t1 hb b1
  have W1 : 1 ≤ W := Nat.le_trans (by decide) hW
  refine Nat.le_trans (ml (by decide : 2 ≤ 2 ^ 1) (ml (Nat.le_refl _) (le_p hG (b + b + b)))) (up _ _ ?_)
  have q := tb 60 t n b hb
  have s := s0_n W t n hW ht hn
  have w : W ^ 3 * 2 ≤ W ^ 4 := Nat.mul_le_mul (Nat.le_refl (W ^ 3)) (Nat.le_trans (by decide) hW)
  refine Nat.le_trans ?_ (Nat.le_trans (Nat.mul_le_mul s (Nat.le_refl 2)) w)
  have e : 60 * t * (b + b + b) = 60 * t * b + 60 * t * b + 60 * t * b := by lib_nat
  rw [e]
  generalize t * n = m at q ⊢
  refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add q q) q) _) 1) ?_
  refine Nat.le_trans (Nat.le_add_right _ (220 * m + 3)) (Nat.le_of_eq ?_)
  lib_nat

include hW h1 h2 t1 in
/-- the points of the grid in one direction, for a grid of 3 · 48 W^j (r + 2) points -/
theorem g_n (j r : Nat) (hj : j ≤ 11) (hr : r + 2 ≤ E ^ 2 * W ^ 40) : 48 * W ^ j * (r + 2) + 48 * W ^ j * (r + 2) + 48 * W ^ j * (r + 2) ≤ 2 ^ (60 * t) := by
  have a : W ^ j ≤ 2 ^ (t * 11) := Nat.le_trans (le_p h1 j) (up _ _ (Nat.mul_le_mul (Nat.le_refl t) hj))
  have c := Nat.le_trans hr (ml (le_p h2 2) (le_p h1 40))
  have q := ml (by decide : 144 ≤ 2 ^ 8) (ml a c)
  have e : 48 * W ^ j * (r + 2) + 48 * W ^ j * (r + 2) + 48 * W ^ j * (r + 2) = (48 + 48 + 48) * (W ^ j * (r + 2)) := by
    generalize W ^ j = x
    generalize r + 2 = y
    generalize 48 = k
    lib_nat
  rw [e]
  refine Nat.le_trans q (up _ _ ?_)
  refine Nat.le_trans (Nat.add_le_add_right (Nat.le_trans (by decide : 8 ≤ 7 * 16) (Nat.mul_le_mul (Nat.le_refl 7) t1)) _) (Nat.le_of_eq ?_)
  lib_nat
end

end NatNum
#print axioms NatNum.two
#print axioms NatNum.up
#print axioms NatNum.mb
#print axioms NatNum.pp
#print axioms NatNum.le_p
#print axioms NatNum.ml
#print axioms NatNum.ad2
#print axioms NatNum.pr_e
#print axioms NatNum.sz_e
#print axioms NatNum.s0_n
#print axioms NatNum.k_n
#print axioms NatNum.kk_n
#print axioms NatNum.a_n
#print axioms NatNum.ab_n
#print axioms NatNum.tb
#print axioms NatNum.one_t
#print axioms NatNum.n20
#print axioms NatNum.n4
#print axioms NatNum.nG
#print axioms NatNum.g_n
#print axioms NatNum.ds
