/-
  ym/CubChar — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 34e): the numbers of the one link condition in closed form.
  The character of a cube times the character X_2 is one character, because sin 3Nθ / sin 3θ times sin 3θ / sin θ is sin 3Nθ / sin θ.
  So for a weight A = X_2 C the integrals against X_n(g³) are single coefficients of C, and no tail is left:
    c3        X_n(g³) X_2(g) = X_{3n+2}(g)
    p2        X_2 X_{n+2} = X_{n+4} + X_{n+2} + X_n
    cc        ∫ A(g) X_n(g³) = ∫ C X_{3n+2}
    cub_ok    **if ∫ C X_n = (n + 1) k_n with k_n ≥ 0 which does not increase, then 0 ≤ ∫ A(g) X_n(g³) ≤ ∫ A(g) X_n(g) for every n**
    one       **so OneCub holds, for every degree E, when the autocorrelation of χ is X_2 C with such a C**
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.ChiConv
import lib.NatLe

namespace CubChar

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open GaussSum CellLoss GroupMv PairCube CubeMono PolyInv SliceGp LinkInv PolyMap PolyLoss PosCube ChiExp ChiConv
open HaarChi (two)

/-- the trace of the cube -/
def zz (y : Q) : Q := ratR.add (ratR.mul y (ratR.mul y y)) (ratR.neg (ratR.add y (ratR.add y y)))

theorem ch_s (y : Q) (n : Nat) : Ch (n + 2) y = ratR.add (ratR.mul y (Ch (n + 1) y)) (ratR.neg (Ch n y)) := by
  rw [← ch2 y n]
  generalize Ch (n + 2) y = a
  generalize Ch n y = b
  lib_ring

/-- three steps at once -/
theorem ch6 (y : Q) (n : Nat) : Ch (n + 6) y = ratR.add (ratR.mul (zz y) (Ch (n + 3) y)) (ratR.neg (Ch n y)) := by
  rw [ch_s y (n + 4), ch_s y (n + 3), ch_s y (n + 2), ch_s y (n + 1), ch_s y n]
  generalize Ch (n + 1) y = a
  generalize Ch n y = b
  unfold zz
  lib_ring

/-- **the character of the cube** -/
theorem c3y (y : Q) : ∀ n, ratR.mul (Ch n (zz y)) (Ch 2 y) = Ch (3 * n + 2) y ∧ ratR.mul (Ch (n + 1) (zz y)) (Ch 2 y) = Ch (3 * n + 5) y
  | 0 => ⟨by
      rw [ch0, ratR.one_mul], by
      show ratR.mul (Ch 1 (zz y)) (Ch 2 y) = Ch 5 y
      rw [ch1, ch_s y 3, ch_s y 2, ch_s y 1, ch_s y 0, ch1, ch0]
      unfold zz
      lib_ring⟩
  | n + 1 => by
    obtain ⟨a, b⟩ := c3y y n
    refine ⟨b, ?_⟩
    show ratR.mul (Ch (n + 2) (zz y)) (Ch 2 y) = Ch (3 * n + 2 + 6) y
    rw [ch6 y (3 * n + 2), show 3 * n + 2 + 3 = 3 * n + 5 from rfl, ← a, ← b, ch_s (zz y) n]
    generalize Ch (n + 1) (zz y) = p
    generalize Ch n (zz y) = q
    generalize Ch 2 y = r
    generalize zz y = z
    lib_ring

/-- **the product with X_2** -/
theorem p2y (y : Q) (n : Nat) : ratR.mul (Ch 2 y) (Ch (n + 2) y) = ratR.add (Ch (n + 4) y) (ratR.add (Ch (n + 2) y) (Ch n y)) := by
  rw [ch_s y (n + 2), ch_s y (n + 1), ch_s y n, ch_s y 0, ch1, ch0]
  generalize Ch (n + 1) y = a
  generalize Ch n y = b
  lib_ring
theorem p21 (y : Q) : ratR.mul (Ch 2 y) (Ch 1 y) = ratR.add (Ch 3 y) (Ch 1 y) := by
  rw [ch_s y 1, ch_s y 0, ch1, ch0]
  lib_ring

/-- the real part of the cube -/
theorem re_cu (u : Un ratR) : ratR.mul two (cu u).1.w = zz (ratR.mul two u.1.w) := by
  obtain ⟨⟨a, ⟨b, c, d⟩⟩, h⟩ := u
  have h' : ratR.add (ratR.mul a a) (ratR.add (ratR.add (ratR.mul b b) (ratR.mul c c)) (ratR.mul d d)) = ratR.one := h
  show ratR.mul two (TwistGap.qm ratR ⟨a, ⟨b, c, d⟩⟩ (TwistGap.qm ratR ⟨a, ⟨b, c, d⟩⟩ ⟨a, ⟨b, c, d⟩⟩)).w = zz (ratR.mul two a)
  simp only [TwistGap.qm, TwistGap.dot, TwistGap.ad, TwistGap.sc, TwistGap.cr]
  have e : ratR.add (ratR.add (ratR.mul b b) (ratR.mul c c)) (ratR.mul d d) = ratR.add ratR.one (ratR.neg (ratR.mul a a)) := by
    rw [← h']
    lib_ring
  have f : zz (ratR.mul two a) = ratR.mul two (ratR.add (ratR.mul a (ratR.mul a a)) (ratR.neg (ratR.mul (ratR.add a (ratR.add a a)) (ratR.add ratR.one (ratR.neg (ratR.mul a a)))))) := by
    unfold zz two
    lib_ring
  rw [f, ← e]
  unfold two
  lib_ring

theorem c3 (n : Nat) (u : Un ratR) : ratR.mul (X 2 u) (X n (cu u)) = X (3 * n + 2) u := by
  unfold X
  rw [re_cu, ratR.mul_comm]
  exact (c3y _ n).1

section
variable (w : Un ratR → Q) (l : List (Un ratR)) (C : Un ratR → Q)

/-- the coefficient of C -/
def cf (n : Nat) : Q := I ratR w l (fun u => ratR.mul (C u) (X n u))

/-- **the cubed weight** -/
theorem cc (n : Nat) : I ratR w l (fun g => ratR.mul (ratR.mul (X 2 g) (C g)) (X n (cu g))) = cf w l C (3 * n + 2) := by
  refine I_cg ratR w l _ _ (fun g => ?_)
  rw [← c3]
  generalize X 2 g = x
  generalize X n (cu g) = y
  lib_ring

theorem cb2 (n : Nat) : I ratR w l (fun g => ratR.mul (ratR.mul (X 2 g) (C g)) (X (n + 2) g)) = ratR.add (cf w l C (n + 4)) (ratR.add (cf w l C (n + 2)) (cf w l C n)) := by
  unfold cf
  rw [← I_ad, ← I_ad]
  refine I_cg ratR w l _ _ (fun g => ?_)
  have e : ratR.mul (X 2 g) (X (n + 2) g) = ratR.add (X (n + 4) g) (ratR.add (X (n + 2) g) (X n g)) := p2y _ n
  refine Eq.trans (b := ratR.mul (C g) (ratR.mul (X 2 g) (X (n + 2) g))) (by
    generalize X 2 g = x
    generalize X (n + 2) g = y
    lib_ring) ?_
  rw [e]
  generalize X (n + 4) g = x
  generalize X (n + 2) g = y
  generalize X n g = z
  lib_ring
theorem cb1 : I ratR w l (fun g => ratR.mul (ratR.mul (X 2 g) (C g)) (X 1 g)) = ratR.add (cf w l C 3) (cf w l C 1) := by
  unfold cf
  rw [← I_ad]
  refine I_cg ratR w l _ _ (fun g => ?_)
  have e : ratR.mul (X 2 g) (X 1 g) = ratR.add (X 3 g) (X 1 g) := p21 _
  refine Eq.trans (b := ratR.mul (C g) (ratR.mul (X 2 g) (X 1 g))) (by
    generalize X 2 g = x
    generalize X 1 g = y
    lib_ring) ?_
  rw [e]
  generalize X 3 g = x
  generalize X 1 g = z
  lib_ring
theorem cb0 : I ratR w l (fun g => ratR.mul (ratR.mul (X 2 g) (C g)) (X 0 g)) = cf w l C 2 := by
  refine I_cg ratR w l _ _ (fun g => ?_)
  rw [show X 0 g = ratR.one from ch0 _]
  generalize X 2 g = x
  lib_ring

/-- the coefficients up to N divided by the dimensions are ≥ 0 and do not increase -/
def Dec (N : Nat) (k : Nat → Q) : Prop := (∀ n, n ≤ N → cf w l C n = ratR.mul (nn n) (k n)) ∧ (∀ n, ratO.le ratR.zero (k n)) ∧ ∀ n, ratO.le (k (n + 1)) (k n)

theorem dec_le (k : Nat → Q) (h : ∀ n, ratO.le (k (n + 1)) (k n)) (n : Nat) : ∀ m, ratO.le (k (n + m)) (k n)
  | 0 => ratO.le_refl _
  | m + 1 => ratO.le_trans _ _ _ (h (n + m)) (dec_le k h n m)

theorem nn_ad (a b : Nat) : SU2Char.cN ratR (a + b) = ratR.add (SU2Char.cN ratR a) (SU2Char.cN ratR b) := SU2Char.cN_add ratR a b

/-- **the numbers of the one link condition** -/
theorem cub_ok (N : Nat) (k : Nat → Q) (h : Dec w l C N k) : ∀ n, 3 * n + 2 ≤ N → ratO.le ratR.zero (I ratR w l (fun g => ratR.mul (ratR.mul (X 2 g) (C g)) (X n (cu g)))) ∧
    ratO.le (I ratR w l (fun g => ratR.mul (ratR.mul (X 2 g) (C g)) (X n (cu g)))) (I ratR w l (fun g => ratR.mul (ratR.mul (X 2 g) (C g)) (X n g))) := fun n hn => by
  obtain ⟨e, p, d⟩ := h
  rw [cc]
  refine ⟨by
    rw [e _ hn]
    exact ratO.mul_nonneg _ _ (nn0 _) (p _), ?_⟩
  match n with
  | 0 =>
    rw [cb0]
    exact ratO.le_refl _
  | 1 =>
    rw [cb1]
    show ratO.le (cf w l C 5) _
    rw [e 5 hn, e 3 (Nat.le_trans (by decide) hn), e 1 (Nat.le_trans (by decide) hn)]
    have a := ratO.mul_nonneg _ _ (nn0 3) (UVRec.to_sub ratR ratO _ _ (dec_le k d 3 2))
    have b := ratO.mul_nonneg _ _ (nn0 1) (UVRec.to_sub ratR ratO _ _ (dec_le k d 1 4))
    refine UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ a b) ?_
    have q : nn 5 = ratR.add (nn 3) (nn 1) := nn_ad 4 2
    show ratR.add (ratR.add (ratR.mul (nn 3) (k 3)) (ratR.mul (nn 1) (k 1))) (ratR.neg (ratR.mul (nn 5) (k 5))) = ratR.add (ratR.mul (nn 3) (ratR.add (k 3) (ratR.neg (k 5)))) (ratR.mul (nn 1) (ratR.add (k 1) (ratR.neg (k 5))))
    rw [q]
    generalize nn 3 = x
    generalize nn 1 = y
    generalize k 5 = u
    lib_ring
  | m + 2 =>
    rw [cb2, e _ hn, e (m + 4) (Nat.le_trans (by lib_nat_le) hn), e (m + 2) (Nat.le_trans (by lib_nat_le) hn), e m (Nat.le_trans (by lib_nat_le) hn)]
    have i1 : 3 * (m + 2) + 2 = m + 4 + (2 * m + 4) := by lib_nat
    have i2 : 3 * (m + 2) + 2 = m + 2 + (2 * m + 6) := by lib_nat
    have i3 : 3 * (m + 2) + 2 = m + (2 * m + 8) := by lib_nat
    have d1 := dec_le k d (m + 4) (2 * m + 4)
    have d2 := dec_le k d (m + 2) (2 * m + 6)
    have d3 := dec_le k d m (2 * m + 8)
    rw [← i1] at d1
    rw [← i2] at d2
    rw [← i3] at d3
    have q : nn (3 * (m + 2) + 2) = ratR.add (nn (m + 4)) (ratR.add (nn (m + 2)) (nn m)) := by
      unfold nn
      rw [← nn_ad, ← nn_ad]
      exact congrArg (SU2Char.cN ratR) (by lib_nat)
    rw [q]
    generalize k (3 * (m + 2) + 2) = u at d1 d2 d3 ⊢
    have a := ratO.mul_nonneg _ _ (nn0 (m + 4)) (UVRec.to_sub ratR ratO _ _ d1)
    have b := ratO.mul_nonneg _ _ (nn0 (m + 2)) (UVRec.to_sub ratR ratO _ _ d2)
    have c := ratO.mul_nonneg _ _ (nn0 m) (UVRec.to_sub ratR ratO _ _ d3)
    refine UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ a (UVRec.nn_add ratR ratO _ _ b c)) ?_
    generalize nn (m + 4) = x
    generalize nn (m + 2) = y
    generalize nn m = z
    generalize k (m + 4) = r
    generalize k (m + 2) = s
    generalize k m = t
    lib_ring

/-- **OneCub in every degree** -/
theorem one (D : Nat) (w1 : sm ratR w l = ratR.one) (hq : ∀ f, Pd D f → Ri ratR (unG ratR) w l f ∧ Li ratR (unG ratR) w l f) (hx : Exa w l D)
    (χ : Nat → Un ratR → Q) (a E i : Nat) (hD : a + E * 3 ≤ D) (ha : a * 2 ≤ D) (pχ : Pd a (χ i)) (hc : ∀ h g, χ i (cj h g) = χ i g)
    (hA : ∀ g, au ratR (unG ratR) w l (χ i) g = ratR.mul (X 2 g) (C g)) (k : Nat → Q) (h : Dec w l C (3 * E + 2) k) : OneCub w l χ E i := by
  refine one_cub w l D w1 hq hx χ a E i hD ha pχ hc (fun n hn => ?_)
  have e1 := I_cg ratR w l (fun g => ratR.mul (au ratR (unG ratR) w l (χ i) g) (X n (cu g))) _ (fun g => congrArg (fun t => ratR.mul t (X n (cu g))) (hA g))
  have e2 := I_cg ratR w l (fun g => ratR.mul (au ratR (unG ratR) w l (χ i) g) (X n g)) _ (fun g => congrArg (fun t => ratR.mul t (X n g)) (hA g))
  rw [e1, e2]
  exact cub_ok w l C _ k h n (Nat.add_le_add_right (Nat.mul_le_mul_left 3 hn) 2)
end

end CubChar

#print axioms CubChar.ch6
#print axioms CubChar.c3y
#print axioms CubChar.p2y
#print axioms CubChar.re_cu
#print axioms CubChar.c3
#print axioms CubChar.cc
#print axioms CubChar.cub_ok
#print axioms CubChar.one
