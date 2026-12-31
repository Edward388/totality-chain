/-
  ym/BoxNum — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 45b): the numbers of ym/BoxLoss can be chosen.
  S a natural number above the bound of the action, T = 2 k + 2 the number of steps, n the number of links, z = S + T + n.
    θ = 1/(26 z), τ = θ², d = T + 5, κ = 1 + 1/(4 T), K₀ = 4^(2 S), M + 7 = 237952 z³.
    npow      16 (M+8)³ Y u^(M+7) ≤ (u+1)^(M+7) for u = 2704 z², Y = 4 T (n+1) 4^(12 S)
    loss      **(tr W^T)² ≤ 4 (48 (M+8)³)^n Σ_p Σ_q W^T(p,q)²**: no hypothesis on numbers is left
  The bound is a polynomial in S, T and n for a fixed number of links; the power grows with the number of links.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.BoxLoss
import ym.Bridge2D
import ym.StartSmall
import ym.SlabLoss
import ym.SideBg

namespace BoxNum

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec TwistGap SheetSum RectStokes GaussSum CellLoss PathShift PathMean TwoLoop CellPair GroupMv PairCube CubeMono PolyInv SliceGp LinkInv PolyMap PushPoly PolyLoss GaugeAct GaugeMid
open LinkIntegral (pwR)
open CellMean (pk)
open TrunStep SliceLoss SliceEnd BoxLoss
open SU2Char (cN)
open CellPick (cn_nn cn_le)

/-! ## powers of natural numbers -/

theorem pa (a m : Nat) : ∀ n, a ^ (m + n) = a ^ m * a ^ n
  | 0 => by
    show a ^ m = a ^ m * 1
    generalize a ^ m = x
    lib_nat
  | n + 1 => by
    show a ^ (m + n) * a = a ^ m * (a ^ n * a)
    rw [pa a m n]
    generalize a ^ m = x
    generalize a ^ n = y
    lib_nat
theorem pm (a m : Nat) : ∀ n, a ^ (m * n) = (a ^ m) ^ n
  | 0 => rfl
  | n + 1 => by
    show a ^ (m * n + m) = (a ^ m) ^ n * a ^ m
    rw [pa, pm a m n]
theorem pmo (a b : Nat) (h : a ≤ b) : ∀ n, a ^ n ≤ b ^ n
  | 0 => Nat.le_refl 1
  | n + 1 => Nat.mul_le_mul (pmo a b h n) h
theorem pup (a : Nat) (h : 1 ≤ a) (m : Nat) : ∀ n, a ^ m ≤ a ^ (m + n)
  | 0 => Nat.le_refl _
  | n + 1 => Nat.le_trans (pup a h m n) (Nat.le_mul_of_pos_right _ h)
theorem lt2 : ∀ z, z + 1 ≤ 2 ^ z
  | 0 => Nat.le_refl 1
  | z + 1 => by
    show z + 1 + 1 ≤ 2 ^ z * 2
    have h := lt2 z
    generalize 2 ^ z = w at h ⊢
    exact Nat.le_trans (by lib_nat_le) (Nat.mul_le_mul_right 2 h)
theorem pmu (a b : Nat) : ∀ n, (a * b) ^ n = a ^ n * b ^ n
  | 0 => rfl
  | n + 1 => by
    show (a * b) ^ n * (a * b) = a ^ n * a * (b ^ n * b)
    rw [pmu a b n]
    generalize a ^ n = x
    generalize b ^ n = y
    lib_nat
theorem pow2 (a b : Nat) (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := by
  obtain ⟨c, e⟩ := ConcHalf.le_ex a b h
  rw [e]
  exact pup 2 (by decide) a c
theorem ge1 (a : Nat) (h : 1 ≤ a) : ∀ n, 1 ≤ a ^ n
  | 0 => Nat.le_refl 1
  | n + 1 => Nat.mul_le_mul (ge1 a h n) h

/-- **2 u^u ≤ (u+1)^u** -/
theorem dbl (m : Nat) : 2 * (m + 1) ^ (m + 1) ≤ (m + 1 + 1) ^ (m + 1) := by
  refine Nat.le_trans (Nat.le_of_eq ?_) (Bridge2D.bernoulli (m + 1) 1 m)
  show 2 * ((m + 1) ^ m * (m + 1)) = (m + 1) ^ m * (m + 1) + (m + 1) * 1 * (m + 1) ^ m
  generalize (m + 1) ^ m = x
  lib_nat
theorem dblj (m j : Nat) : 2 ^ j * (m + 1) ^ ((m + 1) * j) ≤ (m + 1 + 1) ^ ((m + 1) * j) := by
  rw [pm, pm, ← pmu]
  exact pmo _ _ (dbl m) j

theorem mM (z : Nat) : 2704 * 88 * (z * (z * z)) = 2704 * (z * z) * (88 * z) := by
  generalize (2704 : Nat) = c
  generalize (88 : Nat) = d
  lib_nat
theorem sc1 (c x : Nat) (h : 1 ≤ x) : c * x + 1 ≤ (c + 1) * x :=
  Nat.le_trans (Nat.add_le_add_left h _) (Nat.le_of_eq (by lib_nat))

/-- 16 (M+8)³ Y in powers of w = 2^z -/
theorem wpow (w a b c e : Nat) (w4 : 4 ≤ w) (h1 : a ≤ w ^ 12) (h2 : b ≤ w) (h3 : c ≤ w) (h4 : e ≤ w ^ 24) : 16 * (a * (a * a)) * (4 * b * c * e) ≤ w ^ 88 := by
  have a2 : 16 ≤ w ^ 2 := pmo 4 _ w4 2
  refine Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul a2 (Nat.mul_le_mul h1 (Nat.mul_le_mul h1 h1))) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul w4 h2) h3) h4)) ?_
  have t3 : w * w * w = w ^ 3 := by
    show w * w * w = 1 * w * w * w
    lib_nat
  rw [t3, ← pa, ← pa, ← pa, ← pa, ← pa]
  exact pup w (Nat.le_trans (by decide) w4) 65 23

/-- **the number of factors which beats the crude bound** -/
theorem npow (S T n z m M : Nat) (hz : z = S + T + n) (hT : 2 ≤ T) (hu : m + 1 = 2704 * (z * z)) (hM : M + 7 = 2704 * 88 * (z * (z * z))) :
    16 * ((M + 8) * ((M + 8) * (M + 8))) * (4 * T * (n + 1) * 4 ^ (12 * S)) * (m + 1) ^ (M + 7) ≤ (m + 1 + 1) ^ (M + 7) := by
  have e : M + 7 = (m + 1) * (88 * z) := by rw [hu, hM, mM]
  have hS : S ≤ z := by
    rw [hz]
    exact Nat.le_trans (Nat.le_add_right S T) (Nat.le_add_right _ n)
  have hTz : T ≤ z := by
    rw [hz]
    exact Nat.le_trans (Nat.le_add_left T S) (Nat.le_add_right _ n)
  have hn : n ≤ z := by
    rw [hz]
    exact Nat.le_add_left n _
  have z2 : 2 ≤ z := Nat.le_trans hT hTz
  have z1 : 1 ≤ z := Nat.le_trans (by decide) z2
  have w4 : 4 ≤ 2 ^ z := pow2 2 z z2
  have zw : z ≤ 2 ^ z := Nat.le_trans (Nat.le_succ z) (lt2 z)
  have a1 : M + 8 ≤ (2 ^ z) ^ 12 := by
    have b1 : M + 7 + 1 ≤ 262144 * (z * (z * z)) := by
      rw [hM]
      exact Nat.le_trans (sc1 (2704 * 88) _ (Nat.mul_le_mul z1 (Nat.mul_le_mul z1 z1))) (Nat.mul_le_mul_right _ (by decide))
    have b2 : 262144 ≤ (2 ^ z) ^ 9 := Nat.le_trans (show 262144 ≤ 4 ^ 9 by decide) (pmo 4 _ w4 9)
    refine Nat.le_trans b1 (Nat.le_trans (Nat.mul_le_mul b2 (Nat.mul_le_mul zw (Nat.mul_le_mul zw zw))) (Nat.le_of_eq ?_))
    generalize 2 ^ z = w
    have t3 : w * (w * w) = w ^ 3 := by
      show w * (w * w) = 1 * w * w * w
      lib_nat
    rw [t3, ← pa]
  have a3 : 4 ^ (12 * S) ≤ (2 ^ z) ^ 24 := by
    have f : 4 ^ (12 * S) = (2 ^ S) ^ 24 := by
      show (2 ^ 2) ^ (12 * S) = _
      rw [← pm 2 2, ← pm 2 S]
      exact congrArg (fun q => 2 ^ q) (by lib_nat)
    rw [f]
    exact pmo _ _ (pow2 S z hS) 24
  have key := wpow (2 ^ z) (M + 8) T (n + 1) (4 ^ (12 * S)) w4 a1 (Nat.le_trans hTz zw) (Nat.le_trans (Nat.succ_le_succ hn) (lt2 z)) a3
  rw [← pm 2 z 88, show z * 88 = 88 * z by
    generalize (88 : Nat) = d
    lib_nat] at key
  rw [e]
  exact Nat.le_trans (Nat.mul_le_mul_right _ key) (dblj m (88 * z))

/-! ## inverses -/

theorem c1 : cN ratR 1 = ratR.one := by
  show ratR.add ratR.one ratR.zero = ratR.one
  lib_ring
theorem cpos (m : Nat) (h : 1 ≤ m) : YMChain.Pos ratR ratO (cN ratR m) := by
  have a := cn_le 1 m h
  rw [c1] at a
  exact HomPos.pos_ge _ a
/-- comparison after multiplication by a natural number -/
theorem byN (m : Nat) (h : 1 ≤ m) (x y : Q) (g : ratO.le (ratR.mul (cN ratR m) x) (ratR.mul (cN ratR m) y)) : ratO.le x y := by
  have p := cpos m h
  refine ratO.pos_cancel _ _ (cN ratR m) p.1 p.2 ?_
  rw [ratR.mul_comm x, ratR.mul_comm y]
  exact g

/-! ## the exponential -/

theorem ex1 (N : Nat) : ratO.le (ExpGain.ex N ratR.one) (cN ratR 4) := by
  have a := ExpGain.ex_tail ratR.one one_nn 1 (R2aAbs.leq ratR ratO _ _ (by
    show _ = ratR.add ratR.one (ratR.add ratR.one ratR.zero)
    lib_ring)) N
  have b := TrunStep.ex_up ratR.one one_nn N 1
  rw [ExpGain.ex_one] at a
  rw [Nat.add_comm N 1] at b
  refine ratO.le_trans _ _ _ b (ratO.le_trans _ _ _ a (R2aAbs.leq ratR ratO _ _ ?_))
  show _ = ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.zero)))
  lib_ring
theorem pw_c (m : Nat) : ∀ n, pwR ratR (cN ratR m) n = cN ratR (m ^ n)
  | 0 => c1.symm
  | n + 1 => by
    show ratR.mul (pwR ratR (cN ratR m) n) (cN ratR m) = cN ratR (m ^ n * m)
    rw [pw_c m n, SU2CharExp.cN_mul ratR (m ^ n) m]
/-- E_N(s) ≤ 4^s -/
theorem exS (N s : Nat) : ratO.le (ExpGain.ex N (cN ratR s)) (cN ratR (4 ^ s)) := by
  rw [← pw_c]
  exact SlabLoss.e_pow _ N (ex1 N) s

/-- the condition on κ = 1 + w c with w ≥ 3, w c ≤ 1, G c ≥ 1 -/
theorem kap (G c w e : Q) (G0 : ratO.le ratR.zero G) (c0 : ratO.le ratR.zero c) (e0 : ratO.le ratR.zero e) (hw : ratO.le (cN ratR 3) w) (hc : ratO.le (ratR.mul w c) ratR.one)
    (hg : ratO.le ratR.one (ratR.mul G c)) (he : ratO.le (ratR.mul (ratR.add ratR.one (ratR.neg c)) e) ratR.one) :
    ratO.le (ratR.mul (ratR.add ratR.one G) e) (ratR.mul G (ratR.add ratR.one (ratR.mul w c))) := by
  have w0 := ratO.le_trans _ _ _ (cn_nn 3) hw
  have w3 := to_sub ratR ratO _ _ hw
  have g1 := to_sub ratR ratO _ _ hg
  have k0 := nn_add ratR ratO _ _ one_nn (ratO.mul_nonneg _ _ w0 c0)
  have p1 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ G0 k0) (to_sub ratR ratO _ _ he)
  have p2 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ G0 c0) (to_sub ratR ratO _ _ hc)
  have p3 := ratO.mul_nonneg _ _ g1 (nn_add ratR ratO _ _ w3 one_nn)
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ p1 (ratO.mul_nonneg _ _ e0 (nn_add ratR ratO _ _ p2 (nn_add ratR ratO _ _ p3 w3)))) ?_
  show _ = ratR.add (ratR.mul (ratR.mul G (ratR.add ratR.one (ratR.mul w c))) (ratR.add ratR.one (ratR.neg (ratR.mul (ratR.add ratR.one (ratR.neg c)) e))))
    (ratR.mul e (ratR.add (ratR.mul (ratR.mul G c) (ratR.add ratR.one (ratR.neg (ratR.mul w c))))
      (ratR.add (ratR.mul (ratR.add (ratR.mul G c) (ratR.neg ratR.one)) (ratR.add (ratR.add w (ratR.neg (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.zero))))) ratR.one))
        (ratR.add w (ratR.neg (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.zero))))))))
  lib_ring

/-! ## the numbers of the far points -/

/-- the powers of q -/
theorem pwq (q x y f : Q) (h : ratR.mul x q = ratR.mul f y) : ∀ m, ratR.mul (HaarChi.pw x m) (HaarChi.pw q m) = ratR.mul (HaarChi.pw f m) (HaarChi.pw y m)
  | 0 => rfl
  | m + 1 => by
    show ratR.mul (ratR.mul x (HaarChi.pw x m)) (ratR.mul q (HaarChi.pw q m)) = ratR.mul (ratR.mul f (HaarChi.pw f m)) (ratR.mul y (HaarChi.pw y m))
    have i := pwq q x y f h m
    have e1 : ratR.mul (ratR.mul x (HaarChi.pw x m)) (ratR.mul q (HaarChi.pw q m)) = ratR.mul (ratR.mul x q) (ratR.mul (HaarChi.pw x m) (HaarChi.pw q m)) := by
      generalize HaarChi.pw x m = a
      generalize HaarChi.pw q m = b
      lib_ring
    rw [e1, i, h]
    generalize HaarChi.pw f m = a
    generalize HaarChi.pw y m = b
    lib_ring
theorem pwn (m : Nat) : ∀ n, HaarChi.pw (cN ratR m) n = cN ratR (m ^ n)
  | 0 => c1.symm
  | n + 1 => by
    show ratR.mul (cN ratR m) (HaarChi.pw (cN ratR m) n) = cN ratR (m ^ n * m)
    rw [pwn m n, SU2CharExp.cN_mul ratR (m ^ n) m, ratR.mul_comm]

theorem four (J : Nat) (A C V : Nat) (h : 16 * C * A ≤ V) : 56 * C * (4 ^ (J + 2) * A) ≤ V * (168 * 4 ^ J) := by
  refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.mul_le_mul h (Nat.mul_le_mul_right (4 ^ J) (show 56 ≤ 168 by decide)))
  show 56 * C * (4 ^ J * 4 * 4 * A) = 16 * C * A * (56 * 4 ^ J)
  generalize 4 ^ J = x
  generalize (56 : Nat) = y
  lib_nat

/-- the condition on η = 1/Y -/
theorem eta (M m Y : Nat) (C : Nat) (q y : Q) (hq : ratR.mul (cN ratR (m + 1 + 1)) q = ratR.mul (cN ratR 4) (cN ratR (m + 1))) (hy : ratR.mul (cN ratR Y) y = ratR.one) (hY : 1 ≤ Y)
    (h : 16 * C * Y * (m + 1) ^ (M + 7) ≤ (m + 1 + 1) ^ (M + 7)) :
    ratO.le (ratR.mul (ratR.mul (cN ratR 56) (HaarChi.pw q (M + 7))) (cN ratR C)) (ratR.mul (cN ratR (168 * 4 ^ (M + 5))) y) := by
  have p := pwq q _ _ _ hq (M + 7)
  rw [pwn, pwn, pwn] at p
  have V1 : 1 ≤ (m + 1 + 1) ^ (M + 7) := ge1 _ (Nat.succ_le_succ (Nat.zero_le _)) _
  refine byN ((m + 1 + 1) ^ (M + 7) * Y) (Nat.mul_le_mul V1 hY) _ _ ?_
  have g : 16 * (C * Y) * (m + 1) ^ (M + 7) ≤ (m + 1 + 1) ^ (M + 7) := Nat.le_trans (Nat.le_of_eq (by
    generalize (m + 1) ^ (M + 7) = x
    lib_nat)) h
  have k := cn_le _ _ (four (M + 5) _ (C * Y) _ g)
  rw [SU2CharExp.cN_mul ratR (56 * (C * Y)), SU2CharExp.cN_mul ratR 56, SU2CharExp.cN_mul ratR C, SU2CharExp.cN_mul ratR (4 ^ (M + 5 + 2)), SU2CharExp.cN_mul ratR ((m + 1 + 1) ^ (M + 7))] at k
  rw [SU2CharExp.cN_mul ratR ((m + 1 + 1) ^ (M + 7)) Y]
  have e1 : ratR.mul (ratR.mul (cN ratR ((m + 1 + 1) ^ (M + 7))) (cN ratR Y)) (ratR.mul (ratR.mul (cN ratR 56) (HaarChi.pw q (M + 7))) (cN ratR C)) =
      ratR.mul (ratR.mul (cN ratR 56) (ratR.mul (cN ratR C) (cN ratR Y))) (ratR.mul (cN ratR ((m + 1 + 1) ^ (M + 7))) (HaarChi.pw q (M + 7))) := by
    generalize cN ratR ((m + 1 + 1) ^ (M + 7)) = x1
    generalize cN ratR 56 = x2
    generalize HaarChi.pw q (M + 7) = x3
    lib_ring
  have e2 : ratR.mul (ratR.mul (cN ratR ((m + 1 + 1) ^ (M + 7))) (cN ratR Y)) (ratR.mul (cN ratR (168 * 4 ^ (M + 5))) y) = ratR.mul (cN ratR ((m + 1 + 1) ^ (M + 7))) (cN ratR (168 * 4 ^ (M + 5))) := by
    have e3 : ratR.mul (ratR.mul (cN ratR ((m + 1 + 1) ^ (M + 7))) (cN ratR Y)) (ratR.mul (cN ratR (168 * 4 ^ (M + 5))) y) =
        ratR.mul (ratR.mul (cN ratR ((m + 1 + 1) ^ (M + 7))) (cN ratR (168 * 4 ^ (M + 5)))) (ratR.mul (cN ratR Y) y) := by
      generalize cN ratR ((m + 1 + 1) ^ (M + 7)) = x1
      generalize cN ratR (168 * 4 ^ (M + 5)) = x2
      lib_ring
    rw [e3, hy, ratR.mul_comm, ratR.one_mul]
  rw [e1, e2, p]
  exact k

/-- the mean cost is at most 1/2 -/
theorem cost (T K1 n1 w c y h Y : Q) (T0 : ratO.le ratR.zero T) (hx : ratR.mul (ratR.mul (cN ratR 4) T) (ratR.mul w c) = ratR.one)
    (K0 : ratO.le ratR.one K1) (n0 : ratO.le ratR.zero n1) (y0 : ratO.le ratR.zero y)
    (hY : ratR.mul (ratR.mul (ratR.mul (cN ratR 4) T) (ratR.add ratR.one n1)) (ratR.mul (ratR.mul K1 K1) K1) = Y) (hy : ratR.mul Y y = ratR.one) (hh : ratR.add h h = ratR.one) :
    ratO.le (ratR.mul T (ratR.add (ratR.add (ratR.add ratR.one (ratR.mul w c)) (ratR.neg ratR.one)) (ratR.mul (ratR.add K1 (ratR.neg ratR.one)) (ratR.mul (ratR.mul K1 K1) (ratR.mul n1 y))))) h := by
  have K00 := ratO.le_trans _ _ _ one_nn K0
  have T4 := ratO.mul_nonneg _ _ (cn_nn 4) T0
  refine byN 4 (by decide) _ _ ?_
  have k2 := ratO.mul_nonneg _ _ K00 K00
  have p1 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ T4 y0) (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ k2 (ratO.mul_nonneg _ _ one_nn n0)) (ratO.mul_nonneg _ _ k2 K00))
  refine of_cert ratR ratO _ _ _ p1 ?_
  have e4 : ratR.mul (cN ratR 4) h = ratR.add ratR.one ratR.one := by
    rw [← hh]
    show ratR.mul (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.zero)))) h = _
    lib_ring
  have e5 : ratR.add ratR.one ratR.one = ratR.add (ratR.mul (ratR.mul (cN ratR 4) T) (ratR.mul w c)) (ratR.mul (ratR.mul (ratR.mul (ratR.mul (cN ratR 4) T) (ratR.add ratR.one n1)) (ratR.mul (ratR.mul K1 K1) K1)) y) := by
    rw [hx, hY, hy]
  rw [e4, e5]
  generalize cN ratR 4 = f
  lib_ring

/-! ## the slice -/

section
variable (n v : Nat) (s t : Nat → Nat) (a b : Q) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (hL : ∀ l, l ∈ L → l < n) (hP : ∀ p, p ∈ P → Cl n s t p)
  (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b) (S k M : Nat) (hS : ratO.le (Mx a b L P) (cN ratR S))
  (hM : M + 7 = 2704 * 88 * ((S + (k + k + 2) + n) * ((S + (k + k + 2) + n) * (S + (k + k + 2) + n))))

include a0 b0 in
theorem mx0 : ratO.le ratR.zero (Mx a b L P) :=
  nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ a0 (cn_nn _)) (ratO.mul_nonneg _ _ b0 (nn_add ratR ratO _ _ (cn_nn _) (cn_nn _)))

include a0 in
/-- the second difference is at most 20 θ² M_a -/
theorem cs20 (θ : Q) : ratO.le (FlatStep.cs ratR a b (ratR.mul θ θ) θ L.length P.length) (ratR.mul (cN ratR 20) (ratR.mul (Mx a b L P) (ratR.mul θ θ))) := by
  have p := ratO.mul_nonneg _ _ (cn_nn 18) (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ a0 (cn_nn L.length)) (TwistGap.sq0 ratR ratO θ))
  refine of_cert ratR ratO _ _ _ p ?_
  have e : cN ratR 20 = ratR.add (ratR.add ratR.one ratR.one) (cN ratR 18) := by
    show ratR.add ratR.one (ratR.add ratR.one (cN ratR 18)) = _
    generalize cN ratR 18 = x
    lib_ring
  unfold FlatStep.cs Mx
  rw [e]
  generalize cN ratR 18 = x
  generalize cN ratR L.length = y
  generalize cN ratR P.length = z
  lib_ring

include hL hP a0 b0 hS hM in
/-- **the loss of a slice, without hypotheses on numbers** -/
theorem loss (w1 : Un ratR → Q) (l1 : List (Un ratR)) (w0 : ∀ u, ratO.le ratR.zero (w1 u)) (w11 : sm ratR w1 l1 = ratR.one)
    (Dd : Nat) (hq : ∀ f, Pd Dd f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f) (hx : ChiExp.Exa w1 l1 Dd)
    (hD : (M + 2) + 3 * ((M + 11) + (M + 11) + 0 + 12 * dgr a b L P (8 * S + (k + k + 2 + 5)) + n * (dgr a b L P (8 * S + (k + k + 2 + 5)) * 2)) + 9 ≤ Dd) :
    ratO.le (ratR.mul (Tr n v s t a b L P (8 * S) (k + k + 2 + 5) w1 l1 k) (Tr n v s t a b L P (8 * S) (k + k + 2 + 5) w1 l1 k))
      (ratR.mul (cN ratR 4) (ratR.mul (pk (Cw M) n) (Hs n v s t a b L P (8 * S) (k + k + 2 + 5) w1 l1 k))) := by
  have T2 : 2 ≤ k + k + 2 := Nat.le_add_left 2 _
  have T1 : 1 ≤ k + k + 2 := Nat.le_trans (by decide) T2
  have hzT : k + k + 2 ≤ S + (k + k + 2) + n := Nat.le_trans (Nat.le_add_left _ S) (Nat.le_add_right _ n)
  have hzS : S ≤ S + (k + k + 2) + n := Nat.le_trans (Nat.le_add_right S _) (Nat.le_add_right _ n)
  generalize hz : S + (k + k + 2) + n = z at hM hzT hzS
  have z1 : 1 ≤ z := Nat.le_trans T1 hzT
  have zz : 1 ≤ z * z := Nat.mul_le_mul z1 z1
  obtain ⟨m, hm⟩ := ConcHalf.le_ex 1 (2704 * (z * z)) (Nat.mul_le_mul (show 1 ≤ 2704 by decide) zz)
  have hu : m + 1 = 2704 * (z * z) := (Nat.add_comm m 1).trans hm.symm
  have np := npow S (k + k + 2) n z m M hz.symm T2 hu hM
  -- the inverses
  obtain ⟨c, c0, hc⟩ := SideBg.inv_ex (32 * (k + k + 2)) (Nat.mul_le_mul (show 1 ≤ 32 by decide) T1)
  obtain ⟨r, r0, hr⟩ := SideBg.inv_ex (26 * z) (Nat.mul_le_mul (show 1 ≤ 26 by decide) z1)
  obtain ⟨p, p0, hp⟩ := SideBg.inv_ex (m + 1 + 1) (Nat.succ_pos _)
  have Y1 : 1 ≤ 4 * (k + k + 2) * (n + 1) * 4 ^ (12 * S) := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (show 1 ≤ 4 by decide) T1) (Nat.succ_le_succ (Nat.zero_le n))) (four_pos _)
  obtain ⟨y, y0, hy⟩ := SideBg.inv_ex _ Y1
  obtain ⟨h, h0, hh⟩ := SideBg.inv_ex 2 (by decide)
  have h2 : ratR.add h h = ratR.one := by
    rw [← hh]
    show _ = ratR.mul (ratR.add ratR.one (ratR.add ratR.one ratR.zero)) h
    lib_ring
  have h1 : ratO.le h ratR.one := of_cert ratR ratO _ _ _ h0 (by
    rw [← h2]
    lib_ring)
  have hc8 : ratR.mul (ratR.mul (cN ratR 4) (cN ratR (k + k + 2))) (ratR.mul (cN ratR 8) c) = ratR.one := by
    rw [← hc, show 32 * (k + k + 2) = 4 * 8 * (k + k + 2) from rfl, SU2CharExp.cN_mul ratR (4 * 8), SU2CharExp.cN_mul ratR 4 8]
    generalize cN ratR 4 = x1
    generalize cN ratR 8 = x2
    generalize cN ratR (k + k + 2) = x3
    lib_ring
  have c8 : ratO.le (ratR.mul (cN ratR 8) c) ratR.one := by
    rw [← hc]
    refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ (cn_le 8 (32 * (k + k + 2)) (Nat.mul_le_mul (show 8 ≤ 32 by decide) T1))) c0) ?_
    generalize cN ratR 8 = x1
    generalize cN ratR (32 * (k + k + 2)) = x2
    lib_ring
  have w3 := cn_le 3 8 (by decide)
  have hG : ratO.le ratR.one (ratR.mul (cN ratR (2 ^ (k + k + 2 + 5))) c) := by
    have g : 32 * (k + k + 2) ≤ 2 ^ (k + k + 2 + 5) := by
      rw [pa, show (2 : Nat) ^ 5 = 32 from rfl]
      exact Nat.le_trans (Nat.mul_le_mul_left 32 (Nat.le_trans (Nat.le_succ _) (lt2 _))) (Nat.le_of_eq (by
        generalize 2 ^ (k + k + 2) = x
        generalize (32 : Nat) = d
        lib_nat))
    refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ hc.symm) ?_
    refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ (cn_le _ _ g)) c0) ?_
    generalize cN ratR (32 * (k + k + 2)) = x1
    generalize cN ratR (2 ^ (k + k + 2 + 5)) = x2
    lib_ring
  -- the bound of the kernel
  have M0 := mx0 a b L P a0 b0
  have hK : ratO.le (ExpGain.ex (8 * S + (k + k + 2 + 5)) (ratR.add (Mx a b L P) (Mx a b L P))) (cN ratR (4 ^ (2 * S))) := by
    refine ratO.le_trans _ _ _ (TrunStep.ex_mo _ _ _ (nn_add ratR ratO _ _ M0 M0) ?_) (exS _ (2 * S))
    rw [SU2CharExp.cN_mul ratR 2 S]
    have q := to_sub ratR ratO _ _ hS
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ q q) ?_
    show ratR.add (ratR.mul (ratR.add ratR.one (ratR.add ratR.one ratR.zero)) (cN ratR S)) _ = _
    generalize cN ratR S = x
    lib_ring
  have K1 : ratO.le ratR.one (ratR.mul (cN ratR (4 ^ (2 * S))) (cN ratR (4 ^ (2 * S)))) := by
    rw [← SU2CharExp.cN_mul ratR]
    have q := cn_le 1 _ (Nat.mul_le_mul (four_pos (2 * S)) (four_pos (2 * S)))
    rw [c1] at q
    exact q
  have rr : ratR.mul (ratR.mul (cN ratR (26 * z)) (cN ratR (26 * z))) (ratR.mul r r) = ratR.one := by
    have e : ratR.mul (ratR.mul (cN ratR (26 * z)) (cN ratR (26 * z))) (ratR.mul r r) = ratR.mul (ratR.mul (cN ratR (26 * z)) r) (ratR.mul (cN ratR (26 * z)) r) := by
      generalize cN ratR (26 * z) = x
      lib_ring
    rw [e, hr, ratR.one_mul]
  have ru : cN ratR (m + 1) = ratR.mul (cN ratR 4) (ratR.mul (cN ratR (26 * z)) (cN ratR (26 * z))) := by
    rw [← SU2CharExp.cN_mul ratR, ← SU2CharExp.cN_mul ratR, hu]
    refine congrArg (cN ratR) ?_
    show 4 * 26 * 26 * (z * z) = 4 * (26 * z * (26 * z))
    generalize (26 : Nat) = d
    lib_nat
  have hq0 : ratR.mul (cN ratR (m + 1 + 1)) (ratR.mul (ratR.mul (cN ratR 4) (cN ratR (m + 1))) p) = ratR.mul (cN ratR 4) (cN ratR (m + 1)) := by
    have e : ratR.mul (cN ratR (m + 1 + 1)) (ratR.mul (ratR.mul (cN ratR 4) (cN ratR (m + 1))) p) = ratR.mul (ratR.mul (cN ratR 4) (cN ratR (m + 1))) (ratR.mul (cN ratR (m + 1 + 1)) p) := by
      generalize cN ratR (m + 1 + 1) = x1
      generalize cN ratR (m + 1) = x2
      generalize cN ratR 4 = x3
      lib_ring
    rw [e, hp, ratR.mul_comm, ratR.one_mul]
  have hq4 : ratR.mul (ratR.add (cN ratR 4) (ratR.mul r r)) (ratR.mul (ratR.mul (cN ratR 4) (cN ratR (m + 1))) p) = cN ratR 16 := by
    have e : ratR.mul (ratR.add (cN ratR 4) (ratR.mul r r)) (cN ratR (m + 1)) = ratR.mul (cN ratR 4) (cN ratR (m + 1 + 1)) := by
      show _ = ratR.mul (cN ratR 4) (ratR.add ratR.one (cN ratR (m + 1)))
      rw [ru]
      have f : ratR.mul (ratR.add (cN ratR 4) (ratR.mul r r)) (ratR.mul (cN ratR 4) (ratR.mul (cN ratR (26 * z)) (cN ratR (26 * z)))) =
          ratR.mul (cN ratR 4) (ratR.add (ratR.mul (ratR.mul (cN ratR (26 * z)) (cN ratR (26 * z))) (ratR.mul r r)) (ratR.mul (cN ratR 4) (ratR.mul (cN ratR (26 * z)) (cN ratR (26 * z))))) := by
        generalize cN ratR (26 * z) = x
        generalize cN ratR 4 = x3
        lib_ring
      rw [f, rr]
    have e2 : ratR.mul (ratR.add (cN ratR 4) (ratR.mul r r)) (ratR.mul (ratR.mul (cN ratR 4) (cN ratR (m + 1))) p) = ratR.mul (ratR.mul (cN ratR 4) p) (ratR.mul (ratR.add (cN ratR 4) (ratR.mul r r)) (cN ratR (m + 1))) := by
      generalize cN ratR (m + 1) = x2
      generalize cN ratR 4 = x3
      lib_ring
    have e3 : ratR.mul (ratR.mul (cN ratR 4) p) (ratR.mul (cN ratR 4) (cN ratR (m + 1 + 1))) = ratR.mul (ratR.mul (cN ratR 4) (cN ratR 4)) (ratR.mul (cN ratR (m + 1 + 1)) p) := by
      generalize cN ratR (m + 1 + 1) = x2
      generalize cN ratR 4 = x3
      lib_ring
    rw [e2, e, e3, hp, ratR.mul_comm, ratR.one_mul, ← SU2CharExp.cN_mul ratR 4 4]
  -- the second difference
  have hcs : ratO.le (FlatStep.cs ratR a b (ratR.mul r r) r L.length P.length) c := by
    refine ratO.le_trans _ _ _ (cs20 a b L P a0 r) ?_
    refine ratO.le_trans _ (ratR.mul (cN ratR 20) (ratR.mul (cN ratR S) (ratR.mul r r))) _ (of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (cn_nn 20) (TwistGap.sq0 ratR ratO r)) (to_sub ratR ratO _ _ hS)) (by
      generalize cN ratR 20 = x1
      generalize cN ratR S = x2
      generalize Mx a b L P = x3
      lib_ring)) ?_
    refine byN (26 * z * (26 * z) * (32 * (k + k + 2))) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (show 1 ≤ 26 by decide) z1) (Nat.mul_le_mul (show 1 ≤ 26 by decide) z1)) (Nat.mul_le_mul (show 1 ≤ 32 by decide) T1)) _ _ ?_
    have g : 20 * S * (32 * (k + k + 2)) ≤ 26 * z * (26 * z) := by
      refine Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left 20 hzS) (Nat.mul_le_mul_left 32 hzT)) (Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans (Nat.mul_le_mul_right (z * z) (show 20 * 32 ≤ 26 * 26 by decide)) (Nat.le_of_eq ?_)))
      · generalize (32 : Nat) = d
        generalize (20 : Nat) = d'
        lib_nat
      · generalize (26 : Nat) = d
        lib_nat
    have g' := cn_le _ _ g
    rw [SU2CharExp.cN_mul ratR (20 * S), SU2CharExp.cN_mul ratR 20 S, SU2CharExp.cN_mul ratR (26 * z) (26 * z)] at g'
    rw [SU2CharExp.cN_mul ratR (26 * z * (26 * z)), SU2CharExp.cN_mul ratR (26 * z) (26 * z)]
    have e1 : ratR.mul (ratR.mul (ratR.mul (cN ratR (26 * z)) (cN ratR (26 * z))) (cN ratR (32 * (k + k + 2)))) (ratR.mul (cN ratR 20) (ratR.mul (cN ratR S) (ratR.mul r r))) =
        ratR.mul (ratR.mul (ratR.mul (cN ratR 20) (cN ratR S)) (cN ratR (32 * (k + k + 2)))) (ratR.mul (ratR.mul (cN ratR (26 * z)) (cN ratR (26 * z))) (ratR.mul r r)) := by
      generalize cN ratR (26 * z) = x1
      generalize cN ratR (32 * (k + k + 2)) = x2
      generalize cN ratR 20 = x3
      generalize cN ratR S = x4
      lib_ring
    have e2 : ratR.mul (ratR.mul (ratR.mul (cN ratR (26 * z)) (cN ratR (26 * z))) (cN ratR (32 * (k + k + 2)))) c = ratR.mul (cN ratR (26 * z)) (cN ratR (26 * z)) := by
      rw [ratR.mul_assoc, hc, ratR.mul_comm, ratR.one_mul]
    rw [e1, e2, rr, ratR.mul_comm _ ratR.one, ratR.one_mul]
    exact g'
  have ht : ratO.le (ratR.mul (ratR.mul r r) (ratR.mul (ir (k + k + 1)) (ir (k + k + 1)))) (ratR.add (ratR.mul r r) (ratR.mul r r)) := by
    have i0 : ratO.le ratR.zero (ir (k + k + 1)) := CellPick.iv0 _
    have i1 : ratO.le (ir (k + k + 1)) ratR.one := by
      rw [← CellPick.iv_e (k + k + 1)]
      refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (cn_nn (k + k + 1)) i0) ?_
      show ratR.add (ratR.mul (ratR.add ratR.one (cN ratR (k + k + 1))) (ir (k + k + 1))) (ratR.neg (ir (k + k + 1))) = _
      generalize cN ratR (k + k + 1) = x1
      generalize ir (k + k + 1) = x2
      lib_ring
    have ii := mm _ _ _ _ i0 i0 i1 i1
    have s0 := TwistGap.sq0 ratR ratO r
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ s0 (ratO.mul_nonneg _ _ s0 (to_sub ratR ratO _ _ ii))) ?_
    generalize ir (k + k + 1) = x2
    lib_ring
  have hN : ratO.le (ratR.mul (cN ratR 8) (Mx a b L P)) (cN ratR (8 * S + 1)) := by
    refine ratO.le_trans _ _ _ ?_ (cn_le (8 * S) _ (Nat.le_add_right _ 1))
    rw [SU2CharExp.cN_mul ratR 8 S]
    refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (cn_nn 8) (to_sub ratR ratO _ _ hS)) ?_
    generalize cN ratR 8 = x1
    generalize cN ratR S = x2
    generalize Mx a b L P = x3
    lib_ring
  have hκ := kap (cN ratR (2 ^ (k + k + 2 + 5))) c (cN ratR 8) (ExpGain.ex (8 * S + (k + k + 2 + 5) + (8 * S + (k + k + 2 + 5))) c) (cn_nn _) c0 (ExpGain.ex_nn _ _ c0) w3 c8 hG (StartSmall.ex_up c c0 _)
  have κ1 : ratO.le ratR.one (ratR.add ratR.one (ratR.mul (cN ratR 8) c)) := of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (cn_nn 8) c0) (by
    generalize ratR.mul (cN ratR 8) c = x
    lib_ring)
  have hY : ratR.mul (ratR.mul (ratR.mul (cN ratR 4) (cN ratR (k + k + 2))) (ratR.add ratR.one (cN ratR n)))
      (ratR.mul (ratR.mul (ratR.mul (cN ratR (4 ^ (2 * S))) (cN ratR (4 ^ (2 * S)))) (ratR.mul (cN ratR (4 ^ (2 * S))) (cN ratR (4 ^ (2 * S))))) (ratR.mul (cN ratR (4 ^ (2 * S))) (cN ratR (4 ^ (2 * S))))) =
      cN ratR (4 * (k + k + 2) * (n + 1) * 4 ^ (12 * S)) := by
    show ratR.mul (ratR.mul (ratR.mul (cN ratR 4) (cN ratR (k + k + 2))) (cN ratR (n + 1))) _ = _
    rw [← SU2CharExp.cN_mul ratR (4 ^ (2 * S)) (4 ^ (2 * S)), ← SU2CharExp.cN_mul ratR (4 ^ (2 * S) * 4 ^ (2 * S)), ← SU2CharExp.cN_mul ratR (4 ^ (2 * S) * 4 ^ (2 * S) * (4 ^ (2 * S) * 4 ^ (2 * S))),
      ← SU2CharExp.cN_mul ratR 4, ← SU2CharExp.cN_mul ratR (4 * (k + k + 2)), ← SU2CharExp.cN_mul ratR (4 * (k + k + 2) * (n + 1))]
    refine congrArg (fun q => cN ratR (4 * (k + k + 2) * (n + 1) * q)) ?_
    rw [← pa, ← pa, ← pa]
    exact congrArg (fun q => 4 ^ q) (by lib_nat)
  have hT := cost (cN ratR (k + k + 2)) _ (cN ratR n) (cN ratR 8) c y h _ (cn_nn _) hc8 K1 (cn_nn n) y0 hY hy h2
  have hη := eta M m _ ((M + 8) * ((M + 8) * (M + 8))) _ y hq0 hy Y1 np
  have q0 : ratO.le ratR.zero (ratR.mul (ratR.mul (cN ratR 4) (cN ratR (m + 1))) p) := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (cn_nn 4) (cn_nn _)) p0
  have r := BoxLoss.main n v s t a b L P hL hP a0 b0 (8 * S) (k + k + 2 + 5) hN w1 l1 w0 w11 _ Dd hq hx M k (Nat.le_add_right _ _) (Nat.le_add_left _ _) hD
    r (ratR.mul r r) c _ _ _ y h r0 (TwistGap.sq0 ratR ratO r) c0 ht hcs hκ κ1 hK q0 hq4 y0 hη hT h1
  refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (cn_nn 4) (to_sub ratR ratO _ _ r)) ?_
  generalize Tr n v s t a b L P (8 * S) (k + k + 2 + 5) w1 l1 k = x1
  generalize ratR.mul (pk (Cw M) n) (Hs n v s t a b L P (8 * S) (k + k + 2 + 5) w1 l1 k) = x2
  have e1 : ratR.add ratR.one (ratR.neg h) = h := by
    rw [← h2]
    lib_ring
  rw [e1]
  have e2 : ratR.mul x1 x1 = ratR.mul (ratR.mul (ratR.add h h) (ratR.add h h)) (ratR.mul x1 x1) := by
    rw [h2, ratR.one_mul, ratR.one_mul]
  rw [show ratR.add (ratR.mul (cN ratR 4) x2) (ratR.neg (ratR.mul x1 x1)) = ratR.add (ratR.mul (cN ratR 4) x2) (ratR.neg (ratR.mul (ratR.mul (ratR.add h h) (ratR.add h h)) (ratR.mul x1 x1))) from congrArg (fun q => ratR.add (ratR.mul (cN ratR 4) x2) (ratR.neg q)) e2]
  show ratR.add (ratR.mul (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.zero)))) x2) _ = ratR.mul (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.zero)))) _
  lib_ring

end

end BoxNum

#print axioms BoxNum.npow
#print axioms BoxNum.exS
#print axioms BoxNum.kap
#print axioms BoxNum.eta
#print axioms BoxNum.cost
#print axioms BoxNum.loss
