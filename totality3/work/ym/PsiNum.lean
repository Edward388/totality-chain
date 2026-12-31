/-
  ym/PsiNum — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-8i): the lower bound of the trace with natural numbers.
    npow   96 (M₀ + 8)³ u^n ≤ (u + 1)^n for n = M₀ + 7 = u · 12 u and u ≥ 4
    far    the hypotheses of TrNum.top on the far links hold for θ = 1/w, u = 4 w², M₀ + 7 = u · 12 u
    psi    **Ψ ≤ 4 (96 (M₀ + 8)³)^(v + 2 r)** when 16 S ≤ w²
    top    **the largest value of the power of the kernel is at most the trace times (4 (96 (M₀ + 8)³)^(v + 2 r))^(2^(J+1))**
  The bound is a power of u, so its logarithm, which fixes the order of truncation, grows like log u.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.BallNum
import ym.TrNum

namespace PsiNum

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec SheetSum RectStokes GaussSum CellLoss PathShift PathMean CellPair GroupMv PairCube CubeMono PolyInv SliceGp PushProd LinkInv PolyMap PolyLoss
open TwistGap hiding cs
open GaugeAct TrunStep SliceLoss SliceEnd BlockFib
open GaugeFix (Tree)
open SU2Char (cN)
open HolMove (kk)
open CellMean (pk)
open BoxLoss (Cw)
open CellPick (cn_nn cn_le pkM p4)
open BoxNum (byN c1 pm pmo pmu lt2 ge1 pow2 sc1)
open TrNum (Psi pk0 sqn_mo)

/-! ## natural numbers -/

theorem npow (u M : Nat) (hu : 4 ≤ u + 1) (hM : M + 7 = (u + 1) * (12 * (u + 1))) :
    96 * ((M + 8) * ((M + 8) * (M + 8))) * (u + 1) ^ (M + 7) ≤ (u + 1 + 1) ^ (M + 7) := by
  have o : 1 ≤ u + 1 := Nat.succ_le_succ (Nat.zero_le u)
  have m8 : M + 8 ≤ 13 * ((u + 1) * (u + 1)) := by
    show M + 7 + 1 ≤ _
    rw [hM]
    refine Nat.le_trans (Nat.le_of_eq ?_) (sc1 12 ((u + 1) * (u + 1)) (Nat.mul_le_mul o o))
    generalize u + 1 = x
    generalize (12 : Nat) = d
    lib_nat
  have xw : u + 1 ≤ 2 ^ (u + 1) := Nat.le_trans (Nat.le_succ _) (lt2 _)
  have w16 : 16 ≤ 2 ^ (u + 1) := pow2 4 (u + 1) hu
  have key : 96 * ((M + 8) * ((M + 8) * (M + 8))) ≤ 2 ^ (12 * (u + 1)) := by
    refine Nat.le_trans (Nat.mul_le_mul_left 96 (Nat.mul_le_mul m8 (Nat.mul_le_mul m8 m8))) ?_
    have c : 96 * (13 * (13 * 13)) ≤ 16 ^ 6 := by decide
    have e : 96 * (13 * ((u + 1) * (u + 1)) * (13 * ((u + 1) * (u + 1)) * (13 * ((u + 1) * (u + 1))))) = 96 * (13 * (13 * 13)) * (u + 1) ^ 6 := by
      show _ = _ * (1 * (u + 1) * (u + 1) * (u + 1) * (u + 1) * (u + 1) * (u + 1))
      generalize u + 1 = x
      generalize (96 : Nat) = d
      generalize (13 : Nat) = d'
      lib_nat
    rw [e]
    refine Nat.le_trans (Nat.mul_le_mul (Nat.le_trans c (pmo _ _ w16 6)) (pmo _ _ xw 6)) (Nat.le_of_eq ?_)
    rw [← BoxNum.pa, ← pm]
    refine congrArg (fun q => 2 ^ q) ?_
    show (u + 1) * 12 = _
    generalize (12 : Nat) = d
    lib_nat
  rw [hM]
  exact Nat.le_trans (Nat.mul_le_mul_right _ key) (BoxNum.dblj u (12 * (u + 1)))

/-! ## powers of rational numbers -/

theorem pwmu (x y : Q) : ∀ n, HaarChi.pw (ratR.mul x y) n = ratR.mul (HaarChi.pw x n) (HaarChi.pw y n)
  | 0 => (ratR.one_mul _).symm
  | n + 1 => by
    show ratR.mul (ratR.mul x y) (HaarChi.pw (ratR.mul x y) n) = ratR.mul (ratR.mul x (HaarChi.pw x n)) (ratR.mul y (HaarChi.pw y n))
    rw [pwmu x y n]
    generalize HaarChi.pw x n = a
    generalize HaarChi.pw y n = b
    lib_ring
theorem pw0 (x : Q) (h : ratO.le ratR.zero x) : ∀ n, ratO.le ratR.zero (HaarChi.pw x n)
  | 0 => one_nn
  | n + 1 => ratO.mul_nonneg _ _ h (pw0 x h n)
theorem four : ratR.add HaarChi.two HaarChi.two = cN ratR 4 := by decide
theorem p4e : ∀ n, p4 n = ratR.mul (HaarChi.pw (cN ratR 4) n) (p4 0)
  | 0 => (ratR.one_mul _).symm
  | n + 1 => by
    show ratR.mul (ratR.add HaarChi.two HaarChi.two) (p4 n) = ratR.mul (ratR.mul (cN ratR 4) (HaarChi.pw (cN ratR 4) n)) (p4 0)
    rw [p4e n, four, ratR.mul_assoc]
theorem pke (n : Nat) : pkM n = ratR.mul (HaarChi.pw (cN ratR 4) n) (pkM 0) := by
  unfold pkM
  rw [p4e n]
  generalize HaarChi.pw (cN ratR 4) n = x
  generalize p4 0 = y
  lib_ring

/-- a power of a natural number bounds the product pk -/
theorem pkn (A : Nat) : ∀ n, pk (cN ratR A) n = cN ratR (A ^ n)
  | 0 => c1.symm
  | n + 1 => by
    show ratR.mul (cN ratR A) (pk (cN ratR A) n) = cN ratR (A ^ n * A)
    rw [pkn A n, SU2CharExp.cN_mul ratR (A ^ n) A, ratR.mul_comm]
theorem sqn_c (A : Nat) : ∀ j, FormPow.sqn ratR (cN ratR A) j = cN ratR (A ^ 2 ^ j)
  | 0 => congrArg (cN ratR) (show A = 1 * A from (Nat.one_mul A).symm)
  | j + 1 => by
    show ratR.mul (FormPow.sqn ratR (cN ratR A) j) (FormPow.sqn ratR (cN ratR A) j) = cN ratR (A ^ (2 ^ j * 2))
    rw [sqn_c A j, ← SU2CharExp.cN_mul ratR, ← BoxNum.pa]
    refine congrArg (fun q => cN ratR (A ^ q)) ?_
    generalize 2 ^ j = x
    lib_nat

/-! ## the far links -/

/-- the constant of one link -/
def C2 (M : Nat) : Nat := 96 * ((M + 8) * ((M + 8) * (M + 8)))
theorem cw2 (M : Nat) : ratR.add (Cw M) (Cw M) = cN ratR (C2 M) := by
  unfold Cw C2
  rw [← SU2Char.cN_add]
  refine congrArg (cN ratR) ?_
  show _ = 48 * 2 * _
  generalize (48 : Nat) = d
  lib_nat

section
variable (w : Nat) (w1 : 1 ≤ w) (θ : Q) (hθ : ratR.mul (cN ratR w) θ = ratR.one) (u M0 : Nat) (hu : u + 1 = 4 * (w * w)) (hM : M0 + 7 = (u + 1) * (12 * (u + 1)))

include w1 hθ hu hM in
/-- **the numbers of the far links** -/
theorem far : ∃ q ρ, ratO.le ratR.zero q ∧ ratR.mul (ratR.add (cN ratR 4) (ratR.mul θ θ)) q = cN ratR 16 ∧ ratO.le ratR.zero ρ ∧
    ratO.le (ratR.mul (HaarChi.pw q (M0 + 7)) (pkM 0)) (ratR.mul ρ (pkM (M0 + 7))) ∧ ratO.le (ratR.add (ratR.mul (Cw M0) ρ) (ratR.mul (Cw M0) ρ)) ratR.one := by
  have hu4 : 4 ≤ u + 1 := by
    rw [hu]
    exact Nat.mul_le_mul_left 4 (Nat.mul_le_mul w1 w1)
  obtain ⟨p, p0, hp⟩ := SideBg.inv_ex (u + 1 + 1) (Nat.succ_pos _)
  have x0 := ratO.mul_nonneg _ _ (cn_nn (u + 1)) p0
  refine ⟨ratR.mul (cN ratR 4) (ratR.mul (cN ratR (u + 1)) p), HaarChi.pw (ratR.mul (cN ratR (u + 1)) p) (M0 + 7), ratO.mul_nonneg _ _ (cn_nn 4) x0, ?_, pw0 _ x0 _, ?_, ?_⟩
  · have e : ratR.mul (ratR.add (cN ratR 4) (ratR.mul θ θ)) (cN ratR (u + 1)) = ratR.mul (cN ratR 4) (cN ratR (u + 1 + 1)) := by
      show _ = ratR.mul (cN ratR 4) (ratR.add ratR.one (cN ratR (u + 1)))
      rw [hu, SU2CharExp.cN_mul ratR 4 (w * w)]
      have f : ratR.mul (ratR.add (cN ratR 4) (ratR.mul θ θ)) (ratR.mul (cN ratR 4) (cN ratR (w * w))) =
          ratR.mul (cN ratR 4) (ratR.add (ratR.mul (cN ratR (w * w)) (ratR.mul θ θ)) (ratR.mul (cN ratR 4) (cN ratR (w * w)))) := by
        generalize cN ratR (w * w) = x
        generalize cN ratR 4 = y
        lib_ring
      rw [f, BallNum.ww w θ hθ]
    have e2 : ratR.mul (ratR.add (cN ratR 4) (ratR.mul θ θ)) (ratR.mul (cN ratR 4) (ratR.mul (cN ratR (u + 1)) p)) =
        ratR.mul (ratR.mul (cN ratR 4) (ratR.mul (ratR.add (cN ratR 4) (ratR.mul θ θ)) (cN ratR (u + 1)))) p := by
      generalize cN ratR (u + 1) = x
      generalize cN ratR 4 = y
      lib_ring
    have e3 : ratR.mul (ratR.mul (cN ratR 4) (ratR.mul (cN ratR 4) (cN ratR (u + 1 + 1)))) p = ratR.mul (ratR.mul (cN ratR 4) (cN ratR 4)) (ratR.mul (cN ratR (u + 1 + 1)) p) := by
      generalize cN ratR (u + 1 + 1) = x
      generalize cN ratR 4 = y
      lib_ring
    rw [e2, e, e3, hp, ratR.mul_comm _ ratR.one, ratR.one_mul, ← SU2CharExp.cN_mul ratR 4 4]
  · refine R2aAbs.leq ratR ratO _ _ ?_
    rw [pwmu, pke (M0 + 7)]
    generalize HaarChi.pw (cN ratR 4) (M0 + 7) = x
    generalize HaarChi.pw (ratR.mul (cN ratR (u + 1)) p) (M0 + 7) = y
    generalize pkM 0 = z
    lib_ring
  · have hq : ratR.mul (cN ratR (u + 1 + 1)) (ratR.mul (cN ratR (u + 1)) p) = ratR.mul ratR.one (cN ratR (u + 1)) := by
      have e : ratR.mul (cN ratR (u + 1 + 1)) (ratR.mul (cN ratR (u + 1)) p) = ratR.mul (ratR.mul (cN ratR (u + 1 + 1)) p) (cN ratR (u + 1)) := by
        generalize cN ratR (u + 1 + 1) = x1
        generalize cN ratR (u + 1) = x2
        lib_ring
      rw [e, hp]
    have i := BoxNum.pwq _ _ _ _ hq (M0 + 7)
    have one : ∀ n, HaarChi.pw ratR.one n = ratR.one := fun n => by
      induction n with
      | zero => rfl
      | succ n ih => exact (ratR.one_mul _).trans ih
    rw [BoxNum.pwn, BoxNum.pwn, one, ratR.one_mul] at i
    have e0 : ratR.add (ratR.mul (Cw M0) (HaarChi.pw (ratR.mul (cN ratR (u + 1)) p) (M0 + 7))) (ratR.mul (Cw M0) (HaarChi.pw (ratR.mul (cN ratR (u + 1)) p) (M0 + 7))) =
        ratR.mul (cN ratR (C2 M0)) (HaarChi.pw (ratR.mul (cN ratR (u + 1)) p) (M0 + 7)) := by
      rw [← cw2]
      generalize HaarChi.pw (ratR.mul (cN ratR (u + 1)) p) (M0 + 7) = y
      lib_ring
    rw [e0]
    refine byN ((u + 1 + 1) ^ (M0 + 7)) (ge1 _ (Nat.succ_le_succ (Nat.zero_le _)) _) _ _ ?_
    have d := cn_le _ _ (npow u M0 hu4 hM)
    rw [SU2CharExp.cN_mul ratR (96 * ((M0 + 8) * ((M0 + 8) * (M0 + 8))))] at d
    have e : ratR.mul (cN ratR ((u + 1 + 1) ^ (M0 + 7))) (ratR.mul (cN ratR (C2 M0)) (HaarChi.pw (ratR.mul (cN ratR (u + 1)) p) (M0 + 7))) =
        ratR.mul (cN ratR (C2 M0)) (cN ratR ((u + 1) ^ (M0 + 7))) := by
      rw [← i]
      generalize cN ratR ((u + 1 + 1) ^ (M0 + 7)) = x1
      generalize cN ratR (C2 M0) = x2
      generalize HaarChi.pw (ratR.mul (cN ratR (u + 1)) p) (M0 + 7) = x3
      lib_ring
    rw [e, ratR.mul_comm _ ratR.one, ratR.one_mul]
    exact d

include w1 hθ in
/-- 16 θ² S ≤ 1 -/
theorem small (X : Q) (S : Nat) (hS : ratO.le X (cN ratR S)) (h : 16 * S ≤ w * w) : ratO.le (ratR.mul X (TrFloor.dfc θ)) ratR.one := by
  refine byN (w * w) (Nat.mul_le_mul w1 w1) _ _ ?_
  unfold TrFloor.dfc
  have e : ratR.mul (cN ratR (w * w)) (ratR.mul X (ratR.mul (cN ratR 16) (ratR.mul θ θ))) = ratR.mul (ratR.mul (cN ratR 16) X) (ratR.mul (cN ratR (w * w)) (ratR.mul θ θ)) := by
    generalize cN ratR (w * w) = x
    generalize cN ratR 16 = y
    lib_ring
  have g := cn_le _ _ h
  rw [SU2CharExp.cN_mul ratR 16 S] at g
  rw [e, BallNum.ww w θ hθ, ratR.mul_comm _ ratR.one, ratR.one_mul, ratR.mul_comm _ ratR.one, ratR.one_mul]
  refine ratO.le_trans _ _ _ (of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (cn_nn 16) (to_sub ratR ratO _ _ hS)) ?_) g
  generalize cN ratR 16 = y
  generalize cN ratR S = z
  lib_ring

include w1 hθ in
/-- **the cost of one step is a natural number** -/
theorem psi (v r : Nat) (a b : Q) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (N S : Nat) (X0 : ratO.le ratR.zero (Mx a b L P)) (hS : ratO.le (Mx a b L P) (cN ratR S)) (h : 16 * S ≤ w * w) :
    ratO.le (Psi v r a b L P N θ M0) (cN ratR (4 * (C2 M0 ^ v * (C2 M0 ^ r * C2 M0 ^ r)))) := by
  unfold Psi
  rw [cw2, pkn, pkn, ← SU2CharExp.cN_mul ratR (C2 M0 ^ r), ← SU2CharExp.cN_mul ratR (C2 M0 ^ v), SU2CharExp.cN_mul ratR 4]
  have y0 : ratO.le ratR.zero (ratR.mul (Mx a b L P) (TrFloor.dfc θ)) := ratO.mul_nonneg _ _ X0 (ratO.mul_nonneg _ _ (cn_nn 16) (SphPos.sq0 θ))
  exact ratO.mul_le_mul_right _ _ _ (ratO.le_trans _ _ _ (TrunStep.ex_mo N _ _ y0 (small w w1 θ hθ _ S hS h)) (BoxNum.ex1 N)) (cn_nn _)
end

/-! ## the trace -/

section
variable (v n j m : Nat) (s t : Nat → Nat) (a b : Q) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (N d : Nat) (w1 : Un ratR → Q) (l1 : List (Un ratR)) (k : Nat)
variable (hL : ∀ l, l ∈ L → l < n + j + m) (hP : ∀ p, p ∈ P → Cl (n + j + m) s t p) (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b)
variable (w0 : ∀ u, ratO.le ratR.zero (w1 u)) (w11 : sm ratR w1 l1 = ratR.one)
  (E D : Nat) (hq : ∀ f, Pd D f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f) (hx : ChiExp.Exa w1 l1 D)
variable (M : Nat) (hE : M + 11 + 12 * dgr a b L P (N + (d + 1)) ≤ E) (hE' : (n + j + m) * (dgr a b L P (N + (d + 1)) * 2) ≤ E) (hD : (M + 2) + 3 * E + 9 ≤ D) (T : Tree v m s t)
variable (J : Nat) (hk : k + k + 1 = FormPow.ix (J + 1))
variable (w : Nat) (ow : 1 ≤ w) (θ : Q) (hθ : ratR.mul (cN ratR w) θ = ratR.one) (u M0 : Nat) (hu : u + 1 = 4 * (w * w)) (hM0 : M0 + 7 = (u + 1) * (12 * (u + 1))) (hMD : M0 + 7 + 4 ≤ D)
  (S : Nat) (hS : ratO.le (Mx a b L P) (cN ratR S)) (h16 : 16 * S ≤ w * w) (w16 : 16 ≤ w * w)

include hL hP a0 b0 w0 w11 hq hx hE hE' hD T hk ow hθ hu hM0 hMD hS h16 w16 in
/-- **the largest value of the power of the kernel against the trace, with a natural number** -/
theorem top : ratO.le (kk ratR (ExpGain.ex (N + (d + 1)) (ratR.add (Mx a b L P) (Mx a b L P))) (k + k + 1))
    (ratR.mul (GoodTr.St v n j m s t a b L P N d w1 l1 k) (cN ratR ((4 * (C2 M0 ^ v * (C2 M0 ^ (n + j + m) * C2 M0 ^ (n + j + m)))) ^ 2 ^ (J + 1)))) := by
  obtain ⟨q, ρ, q0, eq, ρ0, hρ, h2⟩ := far w ow θ hθ u M0 hu hM0
  have X0 := BoxNum.mx0 a b L P a0 b0
  have e0 : ratO.le (ratR.mul (Mx a b L P) (TrFloor.dfc θ)) (ratR.add (Mx a b L P) (Mx a b L P)) := by
    have d1 := small w ow θ hθ ratR.one 1 (R2aAbs.leq ratR ratO _ _ c1.symm) w16
    rw [ratR.one_mul] at d1
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ X0 (ratO.mul_nonneg _ _ X0 (to_sub ratR ratO _ _ d1))) ?_
    generalize TrFloor.dfc θ = x
    generalize Mx a b L P = y
    lib_ring
  have tt := TrNum.top v n j m s t a b L P N d w1 l1 k hL hP a0 b0 w0 w11 E D hq hx M hE hE' hD T J hk θ e0 M0 hMD q ρ q0 eq ρ0 hρ h2
  have p := psi w ow θ hθ M0 v (n + j + m) a b L P (N + (d + 1)) S X0 hS h16
  have C0 : ratO.le ratR.zero (ratR.add (Cw M0) (Cw M0)) := by
    rw [cw2]
    exact cn_nn _
  have P0 : ratO.le ratR.zero (Psi v (n + j + m) a b L P (N + (d + 1)) θ M0) :=
    ratO.mul_nonneg _ _ (ExpGain.ex_nn _ _ (ratO.mul_nonneg _ _ X0 (ratO.mul_nonneg _ _ (cn_nn 16) (SphPos.sq0 θ))))
      (ratO.mul_nonneg _ _ (pk0 _ C0 _) (ratO.mul_nonneg _ _ (pk0 _ C0 _) (pk0 _ C0 _)))
  have r := sqn_mo _ _ P0 p (J + 1)
  rw [sqn_c] at r
  have S0 : ratO.le ratR.zero (GoodTr.St v n j m s t a b L P N d w1 l1 k) := I_nn ratR ratO _ _ (wn_nn w1 w0 j) _ (GoodTr.tx_nn v n j m s t a b L P N d w1 l1 k a0 b0 w0)
  refine ratO.le_trans _ _ _ tt (of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ S0 (to_sub ratR ratO _ _ r)) ?_)
  generalize GoodTr.St v n j m s t a b L P N d w1 l1 k = x
  lib_ring
end

end PsiNum

#print axioms PsiNum.npow
#print axioms PsiNum.far
#print axioms PsiNum.psi
#print axioms PsiNum.top
