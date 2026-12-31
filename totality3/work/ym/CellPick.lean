/-
  ym/CellPick — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 34h): cell weights which satisfy the one link condition.
  The weight is β = X_2 C with C = 56 X_2 (2 + y)^M, y the trace, so β = 56 X_2² (2 + y)^M ≥ 0; it concentrates at 1 when M grows.
  Multiplication by 2 + y keeps the condition on the coefficients: with k_n the coefficient divided by n + 1 the new one is
  2 k_n + ((n+2) k_{n+1} + n k_{n-1})/(n+1), which lies between 2 k_n + 2 k_{n+1} and 2 k_n + 2 k_{n-1}.
    stp        **so k ≥ 0 not increasing gives the same for the new sequence**
    raw        the coefficients as natural numbers, by the recursion; base M = 5 by computation
    dec        **the condition CubChar.Dec for every M ≥ 5**
    pick       **CellCube.OneCub in every degree for the weights β with M ≥ 5**
    be_nn, be_pk   0 ≤ β ≤ β(1) = 504 · 4^M
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.CellMean
import ym.ConcHalf

namespace CellPick

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing
open UVRec GaussSum CellLoss GroupMv CubeMono PolyInv SliceGp LinkInv PolyMap ChiExp ChiConv CubChar
open HaarChi (two)

/-! ## the step on the coefficients -/

/-- the inverse of n + 1 -/
def iv (n : Nat) : Q := invQ (nn n)
theorem nn_ne (n : Nat) : nn n ≠ ratR.zero := (HomPos.pos_ge _ (ConjAvg.sN n)).2
theorem iv_e (n : Nat) : ratR.mul (nn n) (iv n) = ratR.one := mul_invQ _ (nn_ne n)
theorem iv0 (n : Nat) : ratO.le ratR.zero (iv n) := (SphPos.inv_pos _ (HomPos.pos_ge _ (ConjAvg.sN n))).1

/-- the new sequence -/
def stp (k : Nat → Q) : Nat → Q
  | 0 => ratR.add (ratR.add (k 0) (k 0)) (ratR.add (k 1) (k 1))
  | n + 1 => ratR.add (ratR.add (k (n + 1)) (k (n + 1))) (ratR.mul (iv (n + 1)) (ratR.add (ratR.mul (nn (n + 2)) (k (n + 2))) (ratR.mul (nn n) (k n))))

theorem nn_s (n : Nat) : nn (n + 1) = ratR.add ratR.one (nn n) := rfl

theorem stp_lo (k : Nat → Q) (h : ∀ n, ratO.le (k (n + 1)) (k n)) : ∀ n, ratO.le (ratR.add (ratR.add (k n) (k n)) (ratR.add (k (n + 1)) (k (n + 1)))) (stp k n)
  | 0 => ratO.le_refl _
  | n + 1 => by
    have d := ratO.le_trans _ _ _ (h (n + 1)) (h n)
    have p := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (iv0 (n + 1)) (nn0 n)) (to_sub ratR ratO _ _ d)
    refine of_cert ratR ratO _ _ _ p ?_
    show ratR.add (ratR.add (ratR.add (k (n + 1)) (k (n + 1))) (ratR.mul (iv (n + 1)) (ratR.add (ratR.mul (nn (n + 2)) (k (n + 2))) (ratR.mul (nn n) (k n))))) _ = _
    have e : ratR.mul (ratR.add ratR.one (nn n)) (iv (n + 1)) = ratR.one := iv_e (n + 1)
    rw [nn_s (n + 1), nn_s n]
    show ratR.add _ (ratR.neg (ratR.add (ratR.add (k (n + 1)) (k (n + 1))) (ratR.add (k (n + 2)) (k (n + 2))))) = _
    generalize k (n + 2) = a
    generalize k (n + 1) = b
    generalize k n = c
    generalize iv (n + 1) = i at *
    generalize nn n = m at *
    refine Eq.trans (b := ratR.add (ratR.mul (ratR.mul i m) (ratR.add c (ratR.neg a))) (ratR.mul (ratR.add a a) (ratR.add (ratR.mul (ratR.add ratR.one m) i) (ratR.neg ratR.one)))) (by lib_ring) ?_
    rw [e]
    lib_ring

theorem stp_up (k : Nat → Q) (h : ∀ n, ratO.le (k (n + 1)) (k n)) (n : Nat) : ratO.le (stp k (n + 1)) (ratR.add (ratR.add (k (n + 1)) (k (n + 1))) (ratR.add (k n) (k n))) := by
  have d := ratO.le_trans _ _ _ (h (n + 1)) (h n)
  have p := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (iv0 (n + 1)) (nn0 (n + 2))) (to_sub ratR ratO _ _ d)
  refine of_cert ratR ratO _ _ _ p ?_
  show ratR.add _ (ratR.neg (ratR.add (ratR.add (k (n + 1)) (k (n + 1))) (ratR.mul (iv (n + 1)) (ratR.add (ratR.mul (nn (n + 2)) (k (n + 2))) (ratR.mul (nn n) (k n)))))) = _
  have e : ratR.mul (ratR.add ratR.one (nn n)) (iv (n + 1)) = ratR.one := iv_e (n + 1)
  rw [nn_s (n + 1), nn_s n]
  generalize k (n + 2) = a
  generalize k (n + 1) = b
  generalize k n = c
  generalize iv (n + 1) = i at *
  generalize nn n = m at *
  refine Eq.trans (b := ratR.add (ratR.mul (ratR.mul i (ratR.add ratR.one (ratR.add ratR.one m))) (ratR.add c (ratR.neg a))) (ratR.mul (ratR.add c c) (ratR.add ratR.one (ratR.neg (ratR.mul (ratR.add ratR.one m) i))))) (by lib_ring) ?_
  rw [e]
  lib_ring

/-- **not increasing** -/
theorem stp_dec (k : Nat → Q) (h : ∀ n, ratO.le (k (n + 1)) (k n)) (n : Nat) : ratO.le (stp k (n + 1)) (stp k n) :=
  ratO.le_trans _ _ _ (stp_up k h n) (ratO.le_trans _ _ _ (TripleE.le_of_eq' ratR ratO _ _ (ratR.add_comm _ _)) (stp_lo k h n))
theorem stp_nn (k : Nat → Q) (h0 : ∀ n, ratO.le ratR.zero (k n)) (h : ∀ n, ratO.le (k (n + 1)) (k n)) (n : Nat) : ratO.le ratR.zero (stp k n) :=
  ratO.le_trans _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (h0 n) (h0 n)) (nn_add ratR ratO _ _ (h0 (n + 1)) (h0 (n + 1)))) (stp_lo k h n)

/-! ## the weights -/

def tr (g : Un ratR) : Q := ratR.mul two g.1.w
def c56 : Q := SU2Char.cN ratR 56
def Cm : Nat → Un ratR → Q
  | 0, g => ratR.mul c56 (X 2 g)
  | M + 1, g => ratR.mul (ratR.add two (tr g)) (Cm M g)

/-- the coefficients of 56 X_2 (2 + y)^M -/
def raw : Nat → Nat → Nat
  | 0, n => 56 * SU2Haar.dl n 2
  | M + 1, 0 => 2 * raw M 0 + raw M 1
  | M + 1, n + 1 => 2 * raw M (n + 1) + (raw M (n + 2) + raw M n)

theorem raw0 : ∀ M j, raw M (M + 3 + j) = 0
  | 0, j => by
    show 56 * SU2Haar.dl (0 + 3 + j) 2 = 0
    rw [Nat.zero_add, SU2Char.dl_gt (3 + j) 2 (Nat.le_add_right 3 j)]
  | M + 1, j => by
    have e : M + 1 + 3 + j = (M + 3 + j) + 1 := by lib_nat
    rw [e]
    show 2 * raw M (M + 3 + j + 1) + (raw M (M + 3 + j + 2) + raw M (M + 3 + j)) = 0
    rw [raw0 M j, show M + 3 + j + 1 = M + 3 + (j + 1) from rfl, raw0 M (j + 1), show M + 3 + j + 2 = M + 3 + (j + 2) from rfl, raw0 M (j + 2)]

/-- raw 5 n / (n + 1) -/
def t5 : Nat → Nat
  | 0 => 6160
  | 1 => 5852
  | 2 => 4704
  | 3 => 2940
  | 4 => 1344
  | 5 => 420
  | 6 => 80
  | 7 => 7
  | _ + 8 => 0
theorem raw5 : ∀ n, raw 5 n = (n + 1) * t5 n
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | 3 => by decide
  | 4 => by decide
  | 5 => by decide
  | 6 => by decide
  | 7 => by decide
  | n + 8 => by
    show raw 5 (n + 8) = 0
    rw [show n + 8 = 5 + 3 + n from Nat.add_comm n 8]
    exact raw0 5 n
theorem t5d : ∀ n, t5 (n + 1) ≤ t5 n
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | 3 => by decide
  | 4 => by decide
  | 5 => by decide
  | 6 => by decide
  | 7 => by decide
  | _ + 8 => Nat.le_refl 0

def ks : Nat → Nat → Q
  | 0, n => SU2Char.cN ratR (t5 n)
  | M + 1, n => stp (ks M) n

theorem cn_nn : ∀ n : Nat, ratO.le ratR.zero (SU2Char.cN ratR n)
  | 0 => ratO.le_refl _
  | n + 1 => nn_add ratR ratO _ _ IntBox.one_nn' (cn_nn n)
theorem cn_le (a b : Nat) (h : a ≤ b) : ratO.le (SU2Char.cN ratR a) (SU2Char.cN ratR b) := by
  obtain ⟨c, e⟩ := ConcHalf.le_ex a b h
  rw [e, SU2Char.cN_add]
  refine of_cert ratR ratO _ _ _ (cn_nn c) ?_
  generalize SU2Char.cN ratR a = x
  generalize SU2Char.cN ratR c = y
  lib_ring

theorem ks_ok : ∀ M, (∀ n, ratO.le ratR.zero (ks M n)) ∧ ∀ n, ratO.le (ks M (n + 1)) (ks M n)
  | 0 => ⟨fun n => cn_nn _, fun n => cn_le _ _ (t5d n)⟩
  | M + 1 => ⟨fun n => stp_nn _ (ks_ok M).1 (ks_ok M).2 n, fun n => stp_dec _ (ks_ok M).2 n⟩

section
variable (w : Un ratR → Q) (l : List (Un ratR)) (D : Nat) (hx : Exa w l D)

/-- multiplication by 2 + y -/
theorem cf0 (M : Nat) : cf w l (Cm (M + 1)) 0 = ratR.add (ratR.add (cf w l (Cm M) 0) (cf w l (Cm M) 0)) (cf w l (Cm M) 1) := by
  unfold cf
  rw [← I_ad, ← I_ad]
  refine I_cg ratR w l _ _ (fun g => ?_)
  show ratR.mul (ratR.mul (ratR.add two (tr g)) (Cm M g)) (Ch 0 (tr g)) = ratR.add (ratR.add (ratR.mul (Cm M g) (Ch 0 (tr g))) (ratR.mul (Cm M g) (Ch 0 (tr g)))) (ratR.mul (Cm M g) (Ch 1 (tr g)))
  rw [ch0, ch1]
  unfold two
  generalize Cm M g = x
  generalize tr g = y
  lib_ring
theorem cfs (M n : Nat) : cf w l (Cm (M + 1)) (n + 1) = ratR.add (ratR.add (cf w l (Cm M) (n + 1)) (cf w l (Cm M) (n + 1))) (ratR.add (cf w l (Cm M) (n + 2)) (cf w l (Cm M) n)) := by
  unfold cf
  rw [← I_ad, ← I_ad, ← I_ad]
  refine I_cg ratR w l _ _ (fun g => ?_)
  show ratR.mul (ratR.mul (ratR.add two (tr g)) (Cm M g)) (Ch (n + 1) (tr g)) = ratR.add (ratR.add (ratR.mul (Cm M g) (Ch (n + 1) (tr g))) (ratR.mul (Cm M g) (Ch (n + 1) (tr g)))) (ratR.add (ratR.mul (Cm M g) (Ch (n + 2) (tr g))) (ratR.mul (Cm M g) (Ch n (tr g))))
  rw [ch_s]
  unfold two
  generalize Cm M g = x
  generalize Ch (n + 1) (tr g) = p
  generalize Ch n (tr g) = q
  generalize tr g = y
  lib_ring

include hx in
theorem cf_raw : ∀ M n, M + n + 2 ≤ D → cf w l (Cm M) n = SU2Char.cN ratR (raw M n)
  | 0, n, h => by
    show I ratR w l (fun u => ratR.mul (ratR.mul c56 (X 2 u)) (X n u)) = SU2Char.cN ratR (56 * SU2Haar.dl n 2)
    rw [SU2CharExp.cN_mul, ← show δ n 2 = SU2Char.cN ratR (SU2Haar.dl n 2) from rfl, ← orX w l D hx 2 n (by
      refine Nat.le_trans (Nat.le_of_eq ?_) h
      lib_nat)]
    refine Eq.trans (I_cg ratR w l _ _ (fun u => ?_)) (I_c ratR w l c56 _)
    exact ratR.mul_assoc _ _ _
  | M + 1, 0, h => by
    rw [cf0, cf_raw M 0 (Nat.le_trans (by lib_nat_le) h), cf_raw M 1 (Nat.le_trans (by lib_nat_le) h)]
    show _ = SU2Char.cN ratR (2 * raw M 0 + raw M 1)
    rw [Nat.two_mul, SU2Char.cN_add, SU2Char.cN_add]
  | M + 1, n + 1, h => by
    rw [cfs, cf_raw M n (Nat.le_trans (by lib_nat_le) h), cf_raw M (n + 1) (Nat.le_trans (by lib_nat_le) h), cf_raw M (n + 2) (Nat.le_trans (by lib_nat_le) h)]
    show _ = SU2Char.cN ratR (2 * raw M (n + 1) + (raw M (n + 2) + raw M n))
    rw [Nat.two_mul, SU2Char.cN_add, SU2Char.cN_add, SU2Char.cN_add]

include hx in
theorem cf_ks : ∀ M n, M + n + 7 ≤ D → cf w l (Cm (M + 5)) n = ratR.mul (nn n) (ks M n)
  | 0, n, h => by
    rw [cf_raw w l D hx 5 n (Nat.le_trans (by lib_nat_le) h), raw5, SU2CharExp.cN_mul]
    rfl
  | M + 1, 0, h => by
    show cf w l (Cm (M + 5 + 1)) 0 = _
    rw [cf0, cf_ks M 0 (Nat.le_trans (by lib_nat_le) h), cf_ks M 1 (Nat.le_trans (by lib_nat_le) h)]
    show ratR.add (ratR.add (ratR.mul (ratR.add ratR.one ratR.zero) (ks M 0)) (ratR.mul (ratR.add ratR.one ratR.zero) (ks M 0))) (ratR.mul (ratR.add ratR.one (ratR.add ratR.one ratR.zero)) (ks M 1)) =
      ratR.mul (ratR.add ratR.one ratR.zero) (ratR.add (ratR.add (ks M 0) (ks M 0)) (ratR.add (ks M 1) (ks M 1)))
    lib_ring
  | M + 1, n + 1, h => by
    show cf w l (Cm (M + 5 + 1)) (n + 1) = _
    rw [cfs, cf_ks M n (Nat.le_trans (by lib_nat_le) h), cf_ks M (n + 1) (Nat.le_trans (by lib_nat_le) h), cf_ks M (n + 2) (Nat.le_trans (by lib_nat_le) h)]
    show _ = ratR.mul (nn (n + 1)) (ratR.add (ratR.add (ks M (n + 1)) (ks M (n + 1))) (ratR.mul (iv (n + 1)) (ratR.add (ratR.mul (nn (n + 2)) (ks M (n + 2))) (ratR.mul (nn n) (ks M n)))))
    generalize ratR.add (ratR.mul (nn (n + 2)) (ks M (n + 2))) (ratR.mul (nn n) (ks M n)) = u
    have e := iv_e (n + 1)
    generalize ks M (n + 1) = b
    generalize iv (n + 1) = i at *
    generalize nn (n + 1) = m at *
    refine Eq.trans ?_ (Eq.symm (Eq.trans (b := ratR.add (ratR.add (ratR.mul m b) (ratR.mul m b)) (ratR.mul (ratR.mul m i) u)) (by lib_ring) (by rw [e, ratR.one_mul])))
    rfl

include hx in
/-- **the condition on the coefficients** -/
theorem dec (M N : Nat) (h : M + N + 7 ≤ D) : Dec w l (Cm (M + 5)) N (ks M) :=
  ⟨fun n hn => cf_ks w l D hx M n (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left hn M) 7) h), (ks_ok M).1, (ks_ok M).2⟩
end

/-- the cell weight -/
def be (M : Nat) (g : Un ratR) : Q := ratR.mul (X 2 g) (Cm M g)

theorem cm_cj (h g : Un ratR) : ∀ M, Cm M (cj h g) = Cm M g
  | 0 => by
    show ratR.mul c56 (X 2 (cj h g)) = _
    rw [X_cj]
    rfl
  | M + 1 => by
    show ratR.mul (ratR.add two (ratR.mul two (cj h g).1.w)) (Cm M (cj h g)) = _
    rw [cm_cj h g M, re_cj]
    rfl
theorem be_cj (M : Nat) (h g : Un ratR) : be M (cj h g) = be M g := by
  unfold be
  rw [X_cj, cm_cj]

theorem pd_tr : Pd 1 tr := pd_cg 1 _ _ (fun g => (ch1 (tr g)).symm) (pd_X 1)
theorem pd_cm : ∀ M, Pd (M + 2) (Cm M)
  | 0 => pd_sc 2 c56 _ (pd_X 2)
  | M + 1 => pd_le (1 + (M + 2)) (M + 1 + 2) (Nat.le_of_eq (by lib_nat)) _ (pd_mu 1 (M + 2) _ _ (pd_ad 1 _ _ (pd_c 1 two) pd_tr) (pd_cm M))
theorem pd_be (M : Nat) : Pd (M + 4) (be M) := pd_le (2 + (M + 2)) (M + 4) (Nat.le_of_eq (by lib_nat)) _ (pd_mu 2 (M + 2) _ _ (pd_X 2) (pd_cm M))

/-- **the one link condition holds for these weights, in every degree** -/
theorem pick (w : Un ratR → Q) (l : List (Un ratR)) (D : Nat) (w1 : sm ratR w l = ratR.one) (hq : ∀ f, Pd D f → Ri ratR (unG ratR) w l f ∧ Li ratR (unG ratR) w l f) (hx : Exa w l D)
    (M E i : Nat) (hD : M + 3 * E + 9 ≤ D) : CellCube.OneCub w l (fun _ => be (M + 5)) E i :=
  CellCube.one w l D w1 hq hx (fun _ => be (M + 5)) (M + 5 + 4) E i (Nat.le_trans (Nat.le_of_eq (by lib_nat)) hD) (pd_be _) (be_cj _) (Cm (M + 5)) (fun _ => rfl) (ks M)
    (dec w l D hx M (3 * E + 2) (Nat.le_trans (Nat.le_of_eq (by lib_nat)) hD))

/-! ## the size -/

/-- w ≤ 1 and -1 ≤ w for a unit quaternion -/
theorem w_le (g : Un ratR) : ratO.le ratR.zero (ratR.add two (tr g)) ∧ ratO.le ratR.zero (ratR.add two (ratR.neg (tr g))) := by
  obtain ⟨⟨a, ⟨b, c, d⟩⟩, h⟩ := g
  have h' : ratR.add (ratR.mul a a) (ratR.add (ratR.add (ratR.mul b b) (ratR.mul c c)) (ratR.mul d d)) = ratR.one := h
  have s := nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (SphPos.sq0 b) (SphPos.sq0 c)) (SphPos.sq0 d)
  -- (1 ± a)² + (b² + c² + d²) = 2 (1 ± a)
  have p : ∀ x : Q, ratR.add (ratR.mul x x) (ratR.add (ratR.add (ratR.mul b b) (ratR.mul c c)) (ratR.mul d d)) = ratR.one → ratO.le ratR.zero (ratR.add two (ratR.mul two x)) := fun x hx => by
    have q := nn_add ratR ratO _ _ (SphPos.sq0 (ratR.add ratR.one x)) s
    refine ratO.le_trans _ _ _ q (TripleE.le_of_eq' ratR ratO _ _ ?_)
    refine Eq.trans (b := ratR.add (ratR.add ratR.one (ratR.add x x)) (ratR.add (ratR.mul x x) (ratR.add (ratR.add (ratR.mul b b) (ratR.mul c c)) (ratR.mul d d)))) (by lib_ring) ?_
    rw [hx]
    unfold two
    lib_ring
  refine ⟨p a h', ?_⟩
  have q := p (ratR.neg a) (by
    rw [← h']
    lib_ring)
  refine ratO.le_trans _ _ _ q (TripleE.le_of_eq' ratR ratO _ _ ?_)
  show ratR.add two (ratR.mul two (ratR.neg a)) = ratR.add two (ratR.neg (ratR.mul two a))
  unfold two
  lib_ring

/-- 56 (2 + y)^M -/
def pf (g : Un ratR) : Nat → Q
  | 0 => c56
  | M + 1 => ratR.mul (ratR.add two (tr g)) (pf g M)
def p4 : Nat → Q
  | 0 => c56
  | M + 1 => ratR.mul (ratR.add two two) (p4 M)
theorem be_e (g : Un ratR) : ∀ M, Cm M g = ratR.mul (X 2 g) (pf g M)
  | 0 => ratR.mul_comm _ _
  | M + 1 => by
    show ratR.mul (ratR.add two (tr g)) (Cm M g) = ratR.mul (X 2 g) (ratR.mul (ratR.add two (tr g)) (pf g M))
    rw [be_e g M]
    generalize ratR.add two (tr g) = t
    generalize X 2 g = x
    generalize pf g M = y
    lib_ring
theorem c0 : ratO.le ratR.zero c56 := cn_nn 56
theorem pf_nn (g : Un ratR) : ∀ M, ratO.le ratR.zero (pf g M) ∧ ratO.le (pf g M) (p4 M)
  | 0 => ⟨c0, ratO.le_refl _⟩
  | M + 1 => by
    obtain ⟨a, b⟩ := pf_nn g M
    obtain ⟨t, t'⟩ := w_le g
    have f0 : ratO.le ratR.zero (ratR.add two two) := nn_add ratR ratO _ _ (nn_add ratR ratO _ _ IntBox.one_nn' IntBox.one_nn') (nn_add ratR ratO _ _ IntBox.one_nn' IntBox.one_nn')
    refine ⟨ratO.mul_nonneg _ _ t a, ?_⟩
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ f0 (to_sub ratR ratO _ _ b)) (ratO.mul_nonneg _ _ t' a)) ?_
    show ratR.add (ratR.mul (ratR.add two two) (p4 M)) (ratR.neg (ratR.mul (ratR.add two (tr g)) (pf g M))) = _
    generalize pf g M = x
    generalize p4 M = y
    generalize tr g = z
    generalize two = u
    lib_ring

/-- **β ≥ 0** -/
theorem be_nn (M : Nat) (g : Un ratR) : ratO.le ratR.zero (be M g) := by
  unfold be
  rw [be_e]
  refine ratO.le_trans _ _ _ (ratO.mul_nonneg _ _ (SphPos.sq0 (X 2 g)) (pf_nn g M).1) (TripleE.le_of_eq' ratR ratO _ _ ?_)
  exact ratR.mul_assoc _ _ _

/-- 504 · 4^M -/
def pkM (M : Nat) : Q := ratR.mul (ratR.mul (nn 2) (nn 2)) (p4 M)

/-- **β is largest at 1** -/
theorem be_pk (M : Nat) (g : Un ratR) : ratO.le (be M g) (pkM M) := by
  unfold be pkM
  rw [be_e]
  obtain ⟨a, b⟩ := pf_nn g M
  obtain ⟨t, t'⟩ := w_le g
  have e : X 2 g = ratR.add (ratR.mul (tr g) (tr g)) (ratR.neg ratR.one) := by
    show Ch 2 (tr g) = _
    rw [ch_s, ch1, ch0]
  -- 9 - (y² - 1)² = (4 - y²)(2 + y²)
  have q : ratO.le ratR.zero (ratR.add (ratR.mul (nn 2) (nn 2)) (ratR.neg (ratR.mul (X 2 g) (X 2 g)))) := by
    rw [e]
    refine ratO.le_trans _ _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ t t') (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ IntBox.one_nn' IntBox.one_nn') (SphPos.sq0 (tr g)))) (TripleE.le_of_eq' ratR ratO _ _ ?_)
    show _ = ratR.add (ratR.mul (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.zero))) (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.zero)))) _
    generalize tr g = y
    unfold two
    lib_ring
  have n9 := ratO.mul_nonneg _ _ (nn0 2) (nn0 2)
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ n9 (to_sub ratR ratO _ _ b)) (ratO.mul_nonneg _ _ q a)) ?_
  generalize ratR.mul (nn 2) (nn 2) = m
  generalize X 2 g = x
  generalize pf g M = u
  generalize p4 M = v
  lib_ring

end CellPick

#print axioms CellPick.stp_dec
#print axioms CellPick.raw5
#print axioms CellPick.cf_raw
#print axioms CellPick.cf_ks
#print axioms CellPick.dec
#print axioms CellPick.pick
#print axioms CellPick.be_nn
#print axioms CellPick.be_pk
