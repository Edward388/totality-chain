/-
  ym/GridKey — T45, CL1-b3 (Band0, region of BandP, step 47m-13e): a number for each unit quaternion which determines it up to a small distance.
  Each coordinate c is moved to N (c + 1), between 0 and 2 N, and rounded down; four such digits give one number, and so do three such numbers.
    fl_lo, fl_hi   the rounding of y is within 1 of y
    code_inj       the digits are determined by the number; code_lt: it is below sz M n = M^n
    near           **two unit quaternions with the same number are within δ of each other, if 4 ≤ N² δ²**
  So a grid of N steps needs (2 N + 1)^12 numbers for three unit quaternions, whatever the box is.  Lean 4 core only, no axioms.
-/
import ym.BaseCel
import ym.CellSort

namespace GridKey

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open TwistGap (H4 qn)
open PlaqMove (Nb)
open GaugeNear (di)
open StepCut (te te_1 te_2)
open SU2Char (cN)

/-! ## rounding -/

def fl (y : Q) : Nat → Nat
  | 0 => 0
  | k + 1 => match te (cN ratR (k + 1)) y with
    | true => k + 1
    | false => fl y k

theorem te_3 (a b : Q) (h : te a b = false) : ratO.le b a := by
  cases ratO.le_total a b with
  | inl g =>
    rw [te_2 a b g] at h
    exact Bool.noConfusion h
  | inr g => exact g

theorem fl_le (y : Q) : ∀ M, fl y M ≤ M
  | 0 => Nat.le_refl 0
  | k + 1 => by
    unfold fl
    cases te (cN ratR (k + 1)) y with
    | true => exact Nat.le_refl _
    | false => exact Nat.le_succ_of_le (fl_le y k)

theorem fl_lo (y : Q) (y0 : ratO.le ratR.zero y) : ∀ M, ratO.le (cN ratR (fl y M)) y
  | 0 => y0
  | k + 1 => by
    unfold fl
    cases e : te (cN ratR (k + 1)) y with
    | true => exact te_1 _ _ e
    | false => exact fl_lo y y0 k

theorem fl_hi (y : Q) : ∀ M, ratO.le y (ratR.add ratR.one (cN ratR M)) → ratO.le y (ratR.add ratR.one (cN ratR (fl y M)))
  | 0, h => h
  | k + 1, h => by
    unfold fl
    cases e : te (cN ratR (k + 1)) y with
    | true => exact h
    | false => exact fl_hi y k (te_3 _ _ e)

/-- the same rounding -/
theorem close (y y' : Q) (M : Nat) (y0 : ratO.le ratR.zero y) (y0' : ratO.le ratR.zero y') (h : ratO.le y (ratR.add ratR.one (cN ratR M))) (h' : ratO.le y' (ratR.add ratR.one (cN ratR M)))
    (e : fl y M = fl y' M) : ratO.le (ratR.mul (ratR.add y (ratR.neg y')) (ratR.add y (ratR.neg y'))) ratR.one := by
  have a1 := to_sub ratR ratO _ _ (fl_lo y y0 M)
  have a2 := to_sub ratR ratO _ _ (fl_hi y M h)
  have b1 := to_sub ratR ratO _ _ (fl_lo y' y0' M)
  have b2 := to_sub ratR ratO _ _ (fl_hi y' M h')
  rw [← e] at b1 b2
  refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (nn_add ratR ratO _ _ a2 b1) (nn_add ratR ratO _ _ a1 b2)) ?_
  generalize cN ratR (fl y M) = c
  lib_ring

/-! ## digits -/

def pr (M : Nat) : Nat → Nat → Nat
  | 0, b => b
  | a + 1, b => M + pr M a b

theorem can : ∀ n a b : Nat, n + a = n + b → a = b
  | 0, a, b, h => by
    rw [Nat.zero_add, Nat.zero_add] at h
    exact h
  | n + 1, a, b, h => by
    rw [Nat.succ_add, Nat.succ_add] at h
    exact can n a b (Nat.succ.inj h)

theorem pr_inj (M : Nat) : ∀ a b a' b', b < M → b' < M → pr M a b = pr M a' b' → a = a' ∧ b = b'
  | 0, _, 0, _, _, _, h => ⟨rfl, h⟩
  | 0, b, a' + 1, b', hb, _, h => by
    have h' : b = M + pr M a' b' := h
    rw [h'] at hb
    exact absurd hb (Nat.not_lt_of_le (Nat.le_add_right _ _))
  | a + 1, b, 0, b', _, hb', h => by
    have h' : M + pr M a b = b' := h
    rw [← h'] at hb'
    exact absurd hb' (Nat.not_lt_of_le (Nat.le_add_right _ _))
  | a + 1, b, a' + 1, b', hb, hb', h => by
    obtain ⟨e, f⟩ := pr_inj M a b a' b' hb hb' (can M _ _ h)
    exact ⟨congrArg (· + 1) e, f⟩

theorem pr_lt (M : Nat) : ∀ a b A, a < A → b < M → pr M a b < pr M A 0
  | _, _, 0, h, _ => absurd h (Nat.not_lt_zero _)
  | 0, b, A + 1, _, hb => Nat.lt_of_lt_of_le hb (Nat.le_add_right _ _)
  | a + 1, b, A + 1, h, hb => Nat.add_lt_add_left (pr_lt M a b A (Nat.lt_of_succ_lt_succ h) hb) M

theorem pr_0 (M : Nat) : ∀ A, pr M A 0 = A * M
  | 0 => (Nat.zero_mul M).symm
  | A + 1 => by
    show M + pr M A 0 = (A + 1) * M
    rw [pr_0 M A, Nat.succ_mul, Nat.add_comm]

/-- n digits -/
def code (M : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => pr M (code M f n) (f n)
/-- the number of the codes -/
def sz (M : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => pr M (sz M n) 0

theorem code_lt (M : Nat) (f : Nat → Nat) : ∀ n, (∀ i, i < n → f i < M) → code M f n < sz M n
  | 0, _ => Nat.zero_lt_one
  | n + 1, h => pr_lt M _ _ _ (code_lt M f n (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self n))

theorem code_inj (M : Nat) (f g : Nat → Nat) : ∀ n, (∀ i, i < n → f i < M) → (∀ i, i < n → g i < M) → code M f n = code M g n → ∀ i, i < n → f i = g i
  | 0, _, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | n + 1, hf, hg, h, i, hi => by
    obtain ⟨e, e'⟩ := pr_inj M _ _ _ _ (hf n (Nat.lt_succ_self n)) (hg n (Nat.lt_succ_self n)) h
    cases Nat.lt_or_ge i n with
    | inl k => exact code_inj M f g n (fun i hi => hf i (Nat.lt_succ_of_lt hi)) (fun i hi => hg i (Nat.lt_succ_of_lt hi)) e i k
    | inr k =>
      have ei : i = n := Nat.le_antisymm (Nat.le_of_lt_succ hi) k
      rw [ei]
      exact e'

/-! ## a unit quaternion -/

theorem sqn (a : Q) : ratO.le ratR.zero (ratR.mul a a) := by
  cases ratO.le_total ratR.zero a with
  | inl h => exact ratO.mul_nonneg _ _ h h
  | inr h =>
    have g := to_sub ratR ratO _ _ h
    refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ g g) ?_
    lib_ring

/-- the coordinates -/
def cd (x : H4 Q) : Nat → Q
  | 0 => x.w
  | 1 => x.v.x
  | 2 => x.v.y
  | _ + 3 => x.v.z

theorem cd_sq (x : H4 Q) (h : qn ratR x = ratR.one) : ∀ i, ratO.le (ratR.mul (cd x i) (cd x i)) (ratR.mul ratR.one ratR.one) := by
  cases x with | mk a v =>
  cases v with | mk b c d =>
  have h' : ratR.one = ratR.add (ratR.mul a a) (ratR.add (ratR.mul b b) (ratR.add (ratR.mul c c) (ratR.mul d d))) := by
    rw [← h]
    dsimp only [qn, TwistGap.nr, TwistGap.dot]
    lib_ring
  have A := sqn a
  have B := sqn b
  have C := sqn c
  have D := sqn d
  have g : ∀ y z, ratO.le ratR.zero z → ratR.add y z = ratR.one → ratO.le y (ratR.mul ratR.one ratR.one) := fun y z hz e => by
    rw [ratR.one_mul, ← e]
    refine of_cert ratR ratO _ _ _ hz ?_
    lib_ring
  intro i
  cases i with
  | zero =>
    refine g _ _ (nn_add ratR ratO _ _ B (nn_add ratR ratO _ _ C D)) ?_
    exact h'.symm
  | succ i =>
    cases i with
    | zero =>
      refine g _ _ (nn_add ratR ratO _ _ A (nn_add ratR ratO _ _ C D)) (Eq.trans ?_ h'.symm)
      show ratR.add (ratR.mul b b) _ = _
      lib_ring
    | succ i =>
      cases i with
      | zero =>
        refine g _ _ (nn_add ratR ratO _ _ A (nn_add ratR ratO _ _ B D)) (Eq.trans ?_ h'.symm)
        show ratR.add (ratR.mul c c) _ = _
        lib_ring
      | succ i =>
        refine g _ _ (nn_add ratR ratO _ _ A (nn_add ratR ratO _ _ B C)) (Eq.trans ?_ h'.symm)
        show ratR.add (ratR.mul d d) _ = _
        lib_ring

/-- a coordinate moved to the grid -/
def sh (N : Nat) (c : Q) : Q := ratR.mul (cN ratR N) (ratR.add c ratR.one)

theorem o1 : ratO.le ratR.zero ratR.one := GaussPos.one_nn ratR ratO
theorem cn (N : Nat) : ratO.le ratR.zero (cN ratR N) := SU2CharExp.cN_nn ratR ratO o1 N

theorem sh_nn (N : Nat) (c : Q) (h : ratO.le (ratR.mul c c) (ratR.mul ratR.one ratR.one)) : ratO.le ratR.zero (sh N c) := by
  have k : ratO.le (ratR.neg c) ratR.one := PolyLoss.rtQ _ _ o1 (ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (by lib_ring)) h)
  refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (cn N) (to_sub ratR ratO _ _ k)) ?_
  unfold sh
  generalize cN ratR N = n
  lib_ring

theorem sh_le (N : Nat) (c : Q) (h : ratO.le (ratR.mul c c) (ratR.mul ratR.one ratR.one)) : ratO.le (sh N c) (ratR.add ratR.one (cN ratR (N + N))) := by
  have k : ratO.le c ratR.one := PolyLoss.rtQ _ _ o1 h
  rw [SU2Char.cN_add]
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ o1 (ratO.mul_nonneg _ _ (cn N) (to_sub ratR ratO _ _ k))) ?_
  unfold sh
  generalize cN ratR N = n
  lib_ring

/-- **the number of a unit quaternion** -/
def key (N : Nat) (x : H4 Q) : Nat := code (N + N + 1) (fun i => fl (sh N (cd x i)) (N + N)) 4

theorem key_lt (N : Nat) (x : H4 Q) : key N x < sz (N + N + 1) 4 := code_lt _ _ 4 (fun _ _ => Nat.lt_succ_of_le (fl_le _ _))

/-- **the same number** -/
theorem near (N : Nat) (x y : H4 Q) (hx : qn ratR x = ratR.one) (hy : qn ratR y = ratR.one) (δ : Q) (δ0 : ratO.le ratR.zero δ) (N0 : ratR.mul (cN ratR N) (cN ratR N) ≠ ratR.zero)
    (hδ : ratO.le (cN ratR 4) (ratR.mul (ratR.mul (cN ratR N) (cN ratR N)) (ratR.mul δ δ))) (h : key N x = key N y) : Nb ratR ratO (di ratR x y) δ := by
  have e := code_inj (N + N + 1) _ _ 4 (fun i _ => Nat.lt_succ_of_le (fl_le (sh N (cd x i)) (N + N))) (fun i _ => Nat.lt_succ_of_le (fl_le (sh N (cd y i)) (N + N))) h
  have c : ∀ i, i < 4 → ratO.le (ratR.mul (ratR.add (sh N (cd x i)) (ratR.neg (sh N (cd y i)))) (ratR.add (sh N (cd x i)) (ratR.neg (sh N (cd y i))))) ratR.one := fun i hi =>
    close _ _ (N + N) (sh_nn N _ (cd_sq x hx i)) (sh_nn N _ (cd_sq y hy i)) (sh_le N _ (cd_sq x hx i)) (sh_le N _ (cd_sq y hy i)) (e i hi)
  have c0 := to_sub ratR ratO _ _ (c 0 (by decide))
  have c1 := to_sub ratR ratO _ _ (c 1 (by decide))
  have c2 := to_sub ratR ratO _ _ (c 2 (by decide))
  have c3 := to_sub ratR ratO _ _ (c 3 (by decide))
  refine ⟨δ0, StepCut.canc _ _ _ (sqn (cN ratR N)) N0 (ratO.le_trans _ _ _ ?_ hδ)⟩
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ c0 c1) (nn_add ratR ratO _ _ c2 c3)) ?_
  cases x with | mk a v =>
  cases v
  cases y with | mk b u =>
  cases u
  show ratR.add (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.zero)))) _ = _
  dsimp only [sh, cd, di, SheetSum.qa, SheetSum.qg, qn, TwistGap.nr, TwistGap.dot, TwistGap.ad, TwistGap.ng]
  generalize cN ratR N = n
  lib_ring

end GridKey
#print axioms GridKey.te_3
#print axioms GridKey.fl_le
#print axioms GridKey.fl_lo
#print axioms GridKey.fl_hi
#print axioms GridKey.close
#print axioms GridKey.can
#print axioms GridKey.pr_inj
#print axioms GridKey.pr_lt
#print axioms GridKey.pr_0
#print axioms GridKey.code_lt
#print axioms GridKey.code_inj
#print axioms GridKey.sqn
#print axioms GridKey.cd_sq
#print axioms GridKey.o1
#print axioms GridKey.cn
#print axioms GridKey.sh_nn
#print axioms GridKey.sh_le
#print axioms GridKey.key_lt
#print axioms GridKey.near
