/-
  ym/LossOrd — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-8m, part 6): the bound of the loss of ym/TruncGo for the
  kernel of the box itself, at every large order of truncation.
    pow_c      the powers of a multiple of a kernel
    lossT      if V ≤ c U ≤ ρ V then a bound of the loss of V^(n+1) gives one of U^(n+1), with the factor ρ^(2(n+1)); the constant c drops out
    norm       the normalised trace TN of n + 1 steps of the box is the sum over the diagonal of the power of its values, for all exact sums of large degree
    box_ord    **TN(n)² ≤ ρ C B^28 TN(2 n + 1) at all large orders of truncation**, n + 1 = 2^(J+1) steps, C depending on the box and not on B
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.StepVal
import ym.PowSym
import ym.BoxDbl
import ym.FluxSwap

namespace LossOrd

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP HaarGenI
open UVRec (to_sub of_sub of_cert nn_add)
open YMChain (Pos)
open GaussSum CellLoss GroupMv PairCube CubeMono PolyInv SliceGp PushProd LinkInv GaugeAct TrunStep SliceLoss HaarSum KerSum
open HolMove (kk kk_nn)
open HolLoss (Wp)
open SU2Char (cN)
open ChiExp (Exa)
open SliceKer (cat kp tr)
open BoxKer (Tr kerB)
open SliceTree (sL tL Lb Pb)
open NuCode (Pn Tn re_tr pn_lt tn_lt)
open StepVal (Kn Mg step2 ex_ge)
open ExpGain (ex)
open ExpRat (cfQ)
open TimeLay (pr)
open FluxSwap (s0)
open PerBox (Bd)

/-! ## multiples of a kernel -/

section
variable {A : Type} (w : A → Q) (l : List A)

theorem pow_c (c : Q) (V : A → A → Q) : ∀ n x y, pow ratR w (fun x y => ratR.mul c (V x y)) l n x y = ratR.mul (kk ratR c n) (pow ratR w V l n x y)
  | 0, _, _ => rfl
  | n + 1, x, y => by
    show sm ratR (fun z => ratR.mul (w z) (ratR.mul (ratR.mul c (V x z)) (pow ratR w (fun x y => ratR.mul c (V x y)) l n z y))) l =
      ratR.mul (ratR.mul c (kk ratR c n)) (sm ratR (fun z => ratR.mul (w z) (ratR.mul (V x z) (pow ratR w V l n z y))) l)
    rw [← sm_sc ratR]
    refine sm_cg ratR _ _ (fun z => ?_) l
    rw [pow_c c V n z y]
    generalize kk ratR c n = a
    generalize pow ratR w V l n z y = b
    generalize V x z = d
    generalize w z = e
    lib_ring

theorem kk_pos (c : Q) (hc : Pos ratR ratO c) : ∀ n, Pos ratR ratO (kk ratR c n)
  | 0 => hc
  | n + 1 => HomPos.pos_mul _ _ hc (kk_pos c hc n)

theorem can (a x y : Q) (ha : Pos ratR ratO a) (h : ratO.le (ratR.mul a x) (ratR.mul a y)) : ratO.le x y := by
  have i := (SphPos.inv_pos _ ha).1
  have e := mul_invQ a ha.2
  have q := LimLe.le_mulr _ _ (invQ a) i h
  have r : ∀ z, ratR.mul (invQ a) (ratR.mul a z) = z := fun z => by
    refine Eq.trans (b := ratR.mul (ratR.mul a (invQ a)) z) (by lib_ring) ?_
    exact (congrArg (fun t => ratR.mul t z) e).trans (ratR.one_mul z)
  rw [r, r] at q
  exact q

variable (w0 : ∀ z, ratO.le ratR.zero (w z)) (V U : A → A → Q) (V0 : ∀ x y, ratO.le ratR.zero (V x y)) (c ρ R : Q) (hc : Pos ratR ratO c) (ρ0 : ratO.le ratR.zero ρ) (R0 : ratO.le ratR.zero R)
  (h1 : ∀ x y, ratO.le (V x y) (ratR.mul c (U x y))) (h2 : ∀ x y, ratO.le (ratR.mul c (U x y)) (ratR.mul ρ (V x y))) (n : Nat)

include w0 V0 hc ρ0 R0 h1 h2 in
/-- **the loss of comparable kernels** -/
theorem lossT (h : ratO.le (ratR.mul (I ratR w l (fun p => pow ratR w V l n p p)) (I ratR w l (fun p => pow ratR w V l n p p)))
      (ratR.mul R (I ratR w l (fun p => I ratR w l (fun q => ratR.mul (pow ratR w V l n p q) (pow ratR w V l n p q)))))) :
    ratO.le (ratR.mul (I ratR w l (fun p => pow ratR w U l n p p)) (I ratR w l (fun p => pow ratR w U l n p p)))
      (ratR.mul (ratR.mul (ratR.mul (kk ratR ρ n) (kk ratR ρ n)) R) (I ratR w l (fun p => I ratR w l (fun q => ratR.mul (pow ratR w U l n p q) (pow ratR w U l n p q))))) := by
  have P0 := TruncGo.pow_nn w l w0 V V0 n
  have P1 := TruncGo.pow_up w l w0 V (fun x y => ratR.mul c (U x y)) V0 h1 n
  have P2 := TruncGo.pow_sc w l w0 V (fun x y => ratR.mul c (U x y)) V0 h1 ρ ρ0 h2 n
  have ha := kk_pos c hc n
  have r0 := kk_nn ratR ratO ρ ρ0 n
  -- the traces
  have t1 : ratO.le (I ratR w l (fun p => pow ratR w V l n p p)) (ratR.mul (kk ratR c n) (I ratR w l (fun p => pow ratR w U l n p p))) := by
    rw [← I_c]
    exact I_mo ratR ratO w l w0 _ _ (fun p => by
      have q := P1 p p
      rw [pow_c] at q
      exact q)
  have t2 : ratO.le (ratR.mul (kk ratR c n) (I ratR w l (fun p => pow ratR w U l n p p))) (ratR.mul (kk ratR ρ n) (I ratR w l (fun p => pow ratR w V l n p p))) := by
    rw [← I_c, ← I_c]
    exact I_mo ratR ratO w l w0 _ _ (fun p => by
      have q := P2 p p
      rw [pow_c] at q
      exact q)
  have t0 : ratO.le ratR.zero (I ratR w l (fun p => pow ratR w V l n p p)) := I_nn ratR ratO w l w0 _ (fun p => P0 p p)
  -- the squares
  have s1 : ratO.le (I ratR w l (fun p => I ratR w l (fun q => ratR.mul (pow ratR w V l n p q) (pow ratR w V l n p q))))
      (ratR.mul (ratR.mul (kk ratR c n) (kk ratR c n)) (I ratR w l (fun p => I ratR w l (fun q => ratR.mul (pow ratR w U l n p q) (pow ratR w U l n p q))))) := by
    rw [← I_c]
    refine I_mo ratR ratO w l w0 _ _ (fun p => ?_)
    rw [← I_c]
    refine I_mo ratR ratO w l w0 _ _ (fun q => ?_)
    have a := P1 p q
    rw [pow_c] at a
    refine ratO.le_trans _ _ _ (PlaqMove.mul_sq ratR ratO _ _ _ _ (P0 p q) (ratO.le_trans _ _ _ (P0 p q) a) a a) (R2aAbs.leq ratR ratO _ _ ?_)
    generalize kk ratR c n = x1
    generalize pow ratR w U l n p q = x2
    lib_ring
  have b0 := ratO.le_trans _ _ _ t0 t1
  have q1 := PlaqMove.mul_sq ratR ratO _ _ _ _ b0 (ratO.le_trans _ _ _ b0 t2) t2 t2
  refine can (ratR.mul (kk ratR c n) (kk ratR c n)) _ _ (HomPos.pos_mul _ _ ha ha) ?_
  have rr := ratO.mul_nonneg _ _ r0 r0
  have c1 := to_sub ratR ratO _ _ q1
  have c2 := ratO.mul_nonneg _ _ rr (to_sub ratR ratO _ _ h)
  have c3 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ rr R0) (to_sub ratR ratO _ _ s1)
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ c1 c2) c3) ?_
  generalize kk ratR c n = x1
  generalize kk ratR ρ n = x2
  generalize I ratR w l (fun p => pow ratR w U l n p p) = x3
  generalize I ratR w l (fun p => pow ratR w V l n p p) = x4
  generalize I ratR w l (fun p => I ratR w l (fun q => ratR.mul (pow ratR w U l n p q) (pow ratR w U l n p q))) = x5
  generalize I ratR w l (fun p => I ratR w l (fun q => ratR.mul (pow ratR w V l n p q) (pow ratR w V l n p q))) = x6
  lib_ring

/-- the sum of the squares is the trace of twice the number of steps -/
theorem hs_tr (sU : ∀ x y, U x y = U y x) :
    I ratR w l (fun p => I ratR w l (fun q => ratR.mul (pow ratR w U l n p q) (pow ratR w U l n p q))) = I ratR w l (fun p => pow ratR w U l (n + n + 1) p p) :=
  I_cg ratR w l _ _ (fun p => by
    rw [PowSym.sg ratR w l U n n p p]
    exact I_cg ratR w l _ _ (fun q => by rw [PowSym.sy ratR w l U sU n q p]))
end

theorem pr_kk (c : Q) : ∀ n, pr (fun _ => c) (n + 1) = kk ratR c n
  | 0 => ratR.one_mul c
  | n + 1 => by
    show ratR.mul (pr (fun _ => c) (n + 1)) c = ratR.mul c (kk ratR c n)
    rw [pr_kk c n]
    exact ratR.mul_comm _ _

/-! ## the box -/

/-- the normalised trace of n + 1 steps at the order N -/
def TN (L : Tr) (g : Q) (N n : Nat) : Q := ratR.mul (pr (fun _ => cfQ N) (n + 1)) (tr (L.1 * L.2.1 * L.2.2 * 3) (kp (L.1 * L.2.1 * L.2.2 * 3) (kerB L N g s0) n))

section
variable (L : Tr) (m : Nat) (hV : L.1 * L.2.1 * L.2.2 = m + 1) (g : Q)

/-- the normalised values of the kernel -/
def U (N : Nat) (x y : Cf ratR (m + m + 3 + m)) : Q := ratR.mul (cfQ N) (val (m + m + 3 + m) (Kn L m g N) x y)

include hV in
theorem u_sy (N : Nat) (x y : Cf ratR (m + m + 3 + m)) : U L m g N x y = U L m g N y x :=
  congrArg (ratR.mul (cfQ N)) (LatKer.ker_sy (m + 1) (m + m + 3 + m) N g (Pn L m) (Tn L m) (fun e he => pn_lt L m hV e he) (fun τ hτ => tn_lt L m hV τ hτ) _ _ (enc_len _ x) (enc_len _ y) (enc_uc _ x) (enc_uc _ y))

include hV in
/-- **the normalised trace as a finite sum** -/
theorem norm (N n : Nat) : ∃ D0, ∀ D (w : Un ratR → Q) (l : List (Un ratR)), D0 ≤ D → Exa w l D →
    TN L g N n = I ratR (wn w (m + m + 3 + m)) (ln l (m + m + 3 + m)) (fun x => pow ratR (wn w (m + m + 3 + m)) (U L m g N) (ln l (m + m + 3 + m)) n x x) := by
  obtain ⟨D0, h⟩ := trace (m + m + 3 + m) (Kn L m g N) n
  refine ⟨D0, fun D w l hD hx => ?_⟩
  unfold TN
  rw [re_tr L m hV s0 (fun _ _ => rfl) N g n, pr_kk]
  refine (congrArg (ratR.mul (kk ratR (cfQ N) n)) (h D w l hD hx)).trans ?_
  rw [← I_c]
  exact I_cg ratR _ _ _ _ (fun x => (pow_c (wn w (m + m + 3 + m)) (ln l (m + m + 3 + m)) (cfQ N) (val (m + m + 3 + m) (Kn L m g N)) n x x).symm)
end

/-- the factor 4 = 2 · 2 of the comparison of one step -/
def four : Q := ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)
theorem four_nn : ratO.le ratR.zero four := ratO.mul_nonneg _ _ LimLe.two_pos.1 LimLe.two_pos.1

/-- **the loss of the box at all large orders of truncation** -/
theorem box_ord (L : Tr) (m : Nat) (hV : L.1 * L.2.1 * L.2.2 = m + 1) (S0 : Nat) (S01 : 1 ≤ S0) (k J : Nat) (hk : k + k + 1 = FormPow.ix (J + 1)) :
    ∃ C, ∀ B, 1 ≤ B → ∀ g : Q, ratO.le (cN ratR B) g → ratO.le (Mg L m g) (cN ratR (S0 * B)) →
      ∃ N1, ∀ j, ratO.le (ratR.mul (TN L g (N1 + j) (k + k + 1)) (TN L g (N1 + j) (k + k + 1)))
        (ratR.mul (ratR.mul (ratR.mul (kk ratR four (k + k + 1)) (kk ratR four (k + k + 1))) (cN ratR (C * B ^ 28))) (TN L g (N1 + j) (k + k + 1 + (k + k + 1) + 1))) := by
  obtain ⟨C, hC⟩ := TruncGo.per_box L m hV S0 S01 k J hk
  refine ⟨C, fun B B1 g hB hM => ?_⟩
  have hg : ratO.le ratR.zero g := ratO.le_trans _ _ _ (CellPick.cn_nn B) hB
  have a0 : ratO.le ratR.zero (ratR.mul g (ratR.add ratR.one ratR.one)) := ratO.mul_nonneg _ _ hg LimLe.two_pos.1
  have M0 : ratO.le ratR.zero (Mg L m g) :=
    nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ a0 (CellPick.cn_nn (Lb L m).length)) (ratO.mul_nonneg _ _ hg (nn_add ratR ratO _ _ (CellPick.cn_nn (Pb L m).length) (CellPick.cn_nn (Pb L m).length)))
  obtain ⟨Nb, Db, hb⟩ := hC B B1 (ratR.mul g (ratR.add ratR.one ratR.one)) g a0 hB hM
  obtain ⟨Ns, hs⟩ := step2 L m hV g hg
  refine ⟨Ns + Nb, fun j => ?_⟩
  have b1 := hb (Ns + j)
  obtain ⟨Ds, s1⟩ := hs (Nb + j)
  rw [show Nb + (Ns + j) = Ns + Nb + j by lib_nat] at b1
  rw [show Ns + (Nb + j) = Ns + Nb + j by lib_nat] at s1
  generalize Ns + Nb + j = N at b1 s1 ⊢
  obtain ⟨D1, n1⟩ := norm L m hV g N (k + k + 1)
  obtain ⟨D2, n2⟩ := norm L m hV g N (k + k + 1 + (k + k + 1) + 1)
  obtain ⟨w, l, w0, w1, hq, hx⟩ := ChiExp.oneX (Db + Ds + (D1 + D2))
  have i1 : Db ≤ Db + Ds + (D1 + D2) := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have i2 : Ds ≤ Db + Ds + (D1 + D2) := Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
  have i3 : D1 ≤ Db + Ds + (D1 + D2) := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  have i4 : D2 ≤ Db + Ds + (D1 + D2) := Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _)
  have o := wn_nn w w0 (m + m + 3 + m)
  have ov := wn_nn w w0 (m + 1)
  have r := b1 w l w0 w1 _ i1 hq hx
  have c0 : Pos ratR ratO (ratR.mul (ratR.add ratR.one ratR.one) (ex N (Mg L m g))) :=
    HomPos.pos_mul _ _ LimLe.two_pos (BallMass.pos_up _ _ LimLe.one_pos (ex_ge N _ M0))
  have q := lossT (wn w (m + m + 3 + m)) (ln l (m + m + 3 + m)) o
    (Wt (m + m + 3 + m) (m + 1) (sL L m) (tL L m) (ratR.mul g (ratR.add ratR.one ratR.one)) g (Lb L m) (Pb L m) N w l) (U L m g N)
    (fun x y => I_nn ratR ratO _ _ ov _ (fun t => ve_nn (m + m + 3 + m) _ g (Lb L m) (Pb L m) a0 hg _ _ _))
    (ratR.mul (ratR.add ratR.one ratR.one) (ex N (Mg L m g))) four (cN ratR (C * B ^ 28)) c0 four_nn (CellPick.cn_nn _)
    (fun x y => ratO.le_trans _ _ _ (s1 _ w l i2 w0 hx x y).1 (R2aAbs.leq ratR ratO _ _ (ratR.mul_assoc _ _ _).symm))
    (fun x y => by
      have z := LimLe.le_mulr _ _ (ratR.add ratR.one ratR.one) LimLe.two_pos.1 (s1 _ w l i2 w0 hx x y).2
      refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (ratR.mul_assoc _ _ _)) (ratO.le_trans _ _ _ z (R2aAbs.leq ratR ratO _ _ ?_))
      exact (ratR.mul_assoc _ _ _).symm)
    (k + k + 1) r
  rw [hs_tr (wn w (m + m + 3 + m)) (ln l (m + m + 3 + m)) (U L m g N) (k + k + 1) (u_sy L m hV g N), ← n1 _ w l i3 hx, ← n2 _ w l i4 hx] at q
  exact q

end LossOrd

#print axioms LossOrd.lossT
#print axioms LossOrd.hs_tr
#print axioms LossOrd.norm
#print axioms LossOrd.box_ord
