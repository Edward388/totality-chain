/-
  ym/TrNum — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47l-4): the condition of ym/GoodTr on the whole trace becomes
  an inequality between explicit numbers.
  K₀ = E_N(2 M₀) is the bound of the kernel, T = 2^(J+1) the number of steps, S the whole trace.
    ex_sub   E_N(x + y) ≤ E_N(x) E_N(y) for x, y ≥ 0
    top      **K₀^T ≤ S Ψ^T**, Ψ = E_N(16 θ² M₀) (2 · 48 (M+8)³)^(v + 2 links), v the number of sites
    slice    **the loss of the slice from the loss of the small fields at the good values (GoodTr.SmallGood, open)**, if
             (1 + δ') T Ψ^T ≤ δ δ' 2^d
  So d is of the order of T times the number of links times the logarithm of the coupling, and no property of the kernel is left in the
  condition on d.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.TrFloor

namespace TrNum

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec SheetSum GaussSum CellLoss PathShift PathMean TwoLoop CellPair GroupMv PairCube CubeMono PolyInv SliceGp PushProd LinkInv PolyMap PushPoly PolyLoss GaugeAct
open TwistGap hiding cs
open CellMean (pk)
open BoxLoss (Cw)
open HolLoss (Wp)
open HolMove (kk)
open GaugeFix (Tree)
open TrunStep SliceLoss
open SU2Char (cN)
open ExpProdE (sumR tri tri_eq conv)
open CellPick (pkM)

/-! ## the exponential of a sum -/

theorem shf (a : Nat → Q) : ∀ n, sumR ratR a (n + 1) = ratR.add (a 0) (sumR ratR (fun i => a (i + 1)) n)
  | 0 => by
    show ratR.add ratR.zero (a 0) = ratR.add (a 0) ratR.zero
    lib_ring
  | n + 1 => by
    show ratR.add (sumR ratR a (n + 1)) (a (n + 1)) = ratR.add (a 0) (ratR.add (sumR ratR (fun i => a (i + 1)) n) (a (n + 1)))
    rw [shf a n]
    lib_ring

theorem tri_rect (b : Nat → Q) (hb : ∀ k, ratO.le ratR.zero (b k)) (M : Nat) : ∀ (N d : Nat) (a : Nat → Q), (∀ k, ratO.le ratR.zero (a k)) → N + d = M →
    ratO.le (tri ratR a b N) (ratR.mul (sumR ratR a (N + 1)) (sumR ratR b (M + 1)))
  | 0, d, a, ha, _ => by
    have h := to_sub ratR ratO _ _ (ExpProdTail.sumR_le_app ratR ratO b hb 1 M)
    rw [Nat.add_comm 1 M] at h
    refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (ha 0) h) ?_
    show ratR.add (ratR.mul (ratR.add ratR.zero (a 0)) (sumR ratR b (M + 1))) (ratR.neg (ratR.mul (a 0) (b 0))) =
      ratR.mul (a 0) (ratR.add (sumR ratR b (M + 1)) (ratR.neg (ratR.add ratR.zero (b 0))))
    generalize sumR ratR b (M + 1) = s
    generalize a 0 = x
    generalize b 0 = y
    lib_ring
  | N + 1, d, a, ha, e => by
    have e' : N + (d + 1) = M := by
      rw [← e]
      exact (Nat.succ_add N d).symm
    have i := to_sub ratR ratO _ _ (tri_rect b hb M N (d + 1) (fun i => a (i + 1)) (fun k => ha (k + 1)) e')
    have h := to_sub ratR ratO _ _ (ExpProdTail.sumR_le_app ratR ratO b hb (N + 2) d)
    have e2 : N + 2 + d = M + 1 := by
      rw [← e]
      exact Nat.succ_add (N + 1) d
    rw [e2] at h
    rw [shf a (N + 1)]
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ i (ratO.mul_nonneg _ _ (ha 0) h)) ?_
    show ratR.add _ (ratR.neg (ratR.add (ratR.mul (a 0) (sumR ratR b (N + 2))) (tri ratR (fun i => a (i + 1)) b N))) = _
    generalize sumR ratR (fun i => a (i + 1)) (N + 1) = x1
    generalize sumR ratR b (M + 1) = x2
    generalize sumR ratR b (N + 2) = x3
    generalize tri ratR (fun i => a (i + 1)) b N = x4
    generalize a 0 = x5
    lib_ring

/-- **the exponential of a sum** -/
theorem ex_sub (N : Nat) (x y : Q) (hx : ratO.le ratR.zero x) (hy : ratO.le ratR.zero y) :
    ratO.le (ExpGain.ex N (ratR.add x y)) (ratR.mul (ExpGain.ex N x) (ExpGain.ex N y)) := by
  have s := tri_rect (ExpGain.tk y) (ExpGain.tk_nn y hy) N N 0 (ExpGain.tk x) (ExpGain.tk_nn x hx) rfl
  rw [← tri_eq ratR] at s
  have e : sumR ratR (conv ratR (ExpGain.tk x) (ExpGain.tk y)) (N + 1) = ExpGain.ex N (ratR.add x y) := ExpProdE.sumR_ext ratR _ _ (fun n => (ExpRat.lawQ x y n).symm) _
  rw [e] at s
  exact s

/-! ## powers -/

theorem kk_ad (x : Q) (b : Nat) : ∀ a, kk ratR x (a + b + 1) = ratR.mul (kk ratR x a) (kk ratR x b)
  | 0 => by rw [Nat.zero_add]; rfl
  | a + 1 => by
    have e : a + 1 + b + 1 = (a + b + 1) + 1 := congrArg (· + 1) (Nat.succ_add a b)
    rw [e]
    show ratR.mul x (kk ratR x (a + b + 1)) = ratR.mul (ratR.mul x (kk ratR x a)) (kk ratR x b)
    rw [kk_ad x b a, ratR.mul_assoc]
theorem kk_ix (x : Q) : ∀ j, kk ratR x (FormPow.ix j) = FormPow.sqn ratR x j
  | 0 => rfl
  | j + 1 => by
    show kk ratR x (FormPow.ix j + FormPow.ix j + 1) = ratR.mul (FormPow.sqn ratR x j) (FormPow.sqn ratR x j)
    rw [kk_ad, kk_ix x j]
theorem sqn_mo (x y : Q) (x0 : ratO.le ratR.zero x) (h : ratO.le x y) : ∀ j, ratO.le (FormPow.sqn ratR x j) (FormPow.sqn ratR y j)
  | 0 => h
  | j + 1 => by
    have i := sqn_mo x y x0 h j
    have p := FormPow.sqn_nn ratR ratO x x0 j
    exact PlaqMove.mul_sq ratR ratO _ _ _ _ p (ratO.le_trans _ _ _ p i) i i
theorem sqn_mu (x y : Q) : ∀ j, FormPow.sqn ratR (ratR.mul x y) j = ratR.mul (FormPow.sqn ratR x j) (FormPow.sqn ratR y j)
  | 0 => rfl
  | j + 1 => by
    show ratR.mul (FormPow.sqn ratR (ratR.mul x y) j) (FormPow.sqn ratR (ratR.mul x y) j) = _
    rw [sqn_mu x y j]
    show _ = ratR.mul (ratR.mul (FormPow.sqn ratR x j) (FormPow.sqn ratR x j)) (ratR.mul (FormPow.sqn ratR y j) (FormPow.sqn ratR y j))
    generalize FormPow.sqn ratR x j = p
    generalize FormPow.sqn ratR y j = q
    lib_ring

theorem pk0 (x : Q) (h : ratO.le ratR.zero x) : ∀ n, ratO.le ratR.zero (pk x n)
  | 0 => one_nn
  | n + 1 => ratO.mul_nonneg _ _ h (pk0 x h n)

/-! ## the slice -/

/-- the cost of one step -/
def Psi (v r : Nat) (a b : Q) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (N : Nat) (θ : Q) (M0 : Nat) : Q :=
  ratR.mul (ExpGain.ex N (ratR.mul (Mx a b L P) (TrFloor.dfc θ))) (ratR.mul (pk (ratR.add (Cw M0) (Cw M0)) v) (ratR.mul (pk (ratR.add (Cw M0) (Cw M0)) r) (pk (ratR.add (Cw M0) (Cw M0)) r)))

section
variable (v n j m : Nat) (s t : Nat → Nat) (a b : Q) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (N d : Nat) (w1 : Un ratR → Q) (l1 : List (Un ratR)) (k : Nat)
variable (hL : ∀ l, l ∈ L → l < n + j + m) (hP : ∀ p, p ∈ P → Cl (n + j + m) s t p)
  (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b) (hN : ratO.le (ratR.mul (cN ratR 8) (Mx a b L P)) (cN ratR (N + 1)))
variable (w0 : ∀ u, ratO.le ratR.zero (w1 u)) (w11 : sm ratR w1 l1 = ratR.one)
  (E D : Nat) (hq : ∀ f, Pd D f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f) (hx : ChiExp.Exa w1 l1 D)
variable (lam e Q' M : Nat) (hE : M + 11 + 12 * dgr a b L P (N + (d + 1)) ≤ E) (hE' : (n + j + m) * (dgr a b L P (N + (d + 1)) * 2) ≤ E) (hD : (M + 2) + 3 * E + 9 ≤ D) (T : Tree v m s t)
  (hlam : ratO.le (ExpGain.ex (N + (d + 1)) (ratR.add (Mx a b L P) (Mx a b L P))) (SemiConv.pw ratR BlockPick.tw lam))
  (he : lam * (k + k + 1 + 1 + (k + k + 1 + 1)) ≤ 2 ^ e) (he1 : 2 ≤ 2 ^ e) (hd : 8 * ((k + k + 1 + 1) * 2 ^ e) ≤ 2 ^ (d + 1)) (hQ1 : 0 < Q')
  (hQ : ratO.le (ratR.mul (cN ratR (16 * ((k + k + 1 + 1) * 2 ^ e))) (BlockPick.Sc a b (MoveLocal.ct (BlockMove.rk m j) L) (MoveLocal.ct (MoveLocal.rp (BlockMove.rk m j)) P))) (cN ratR (Q' * Q')))
  (hM : M + 7 = 4 * (Q' * Q') * 2 ^ e)
  (η : Q) (η0 : ratO.le ratR.zero η) (eη : ratR.mul (cN ratR (2 ^ d)) η = ratR.one)
  (δ : Q) (δ0 : ratO.le ratR.zero δ) (hδ : ratO.le (ratR.mul (ratR.mul (cN ratR 4) (pk (Cw M) j)) δ) ratR.one)

variable (J : Nat) (hk : k + k + 1 = FormPow.ix (J + 1)) (θ : Q) (e0 : ratO.le (ratR.mul (Mx a b L P) (TrFloor.dfc θ)) (ratR.add (Mx a b L P) (Mx a b L P)))
  (M0 : Nat) (hM0 : M0 + 7 + 4 ≤ D) (q ρ : Q) (q0 : ratO.le ratR.zero q) (eq : ratR.mul (ratR.add (cN ratR 4) (ratR.mul θ θ)) q = cN ratR 16)
  (ρ0 : ratO.le ratR.zero ρ) (hρ : ratO.le (ratR.mul (HaarChi.pw q (M0 + 7)) (pkM 0)) (ratR.mul ρ (pkM (M0 + 7))))
  (h2 : ratO.le (ratR.add (ratR.mul (Cw M0) ρ) (ratR.mul (Cw M0) ρ)) ratR.one)

include hL hP a0 b0 w0 w11 hq hx hE hE' hD T hk e0 hM0 q0 eq ρ0 hρ h2 in
/-- **the largest value of the power of the kernel against the whole trace** -/
theorem top : ratO.le (kk ratR (ExpGain.ex (N + (d + 1)) (ratR.add (Mx a b L P) (Mx a b L P))) (k + k + 1)) (ratR.mul (GoodTr.St v n j m s t a b L P N d w1 l1 k) (FormPow.sqn ratR (Psi v (n + j + m) a b L P (N + (d + 1)) θ M0) (J + 1))) := by
  have lo := TrLow.low v n j m s t a b L P N d w1 l1 k M hL hP a0 b0 w0 w11 E D hq hE hE' hD T J hk (TrFloor.un θ (n + j + m)) (TrFloor.un0 θ (n + j + m))
    (SliceEnd.av_le _ _ (wn_one w1 l1 w11 _) (wn_nn w1 w0 _) _ _ (fun p => ratO.le_trans _ _ _ (PlaqMove.mul_sq ratR ratO _ _ _ _ (TrFloor.un0 θ _ p) one_nn (TrFloor.un1 θ _ p) (TrFloor.un1 θ _ p)) (R2aAbs.leq ratR ratO _ _ (ratR.one_mul _))))
  have fo := TrFloor.form (n + j + m) v s t a b L P hL hP a0 b0 θ w1 l1 w0 (N + (d + 1)) e0
  have mv := TrFloor.mass w1 l1 θ D w0 w11 hx M0 hM0 q ρ q0 eq ρ0 hρ h2 v
  have mn := TrFloor.mass w1 l1 θ D w0 w11 hx M0 hM0 q ρ q0 eq ρ0 hρ h2 (n + j + m)
  have M00 : ratO.le ratR.zero (Mx a b L P) := ratO.le_trans _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ a0 (SU2CharExp.cN_nn ratR ratO one_nn _)) (ratO.mul_nonneg _ _ b0 (nn_add ratR ratO _ _ (SU2CharExp.cN_nn ratR ratO one_nn P.length) (SU2CharExp.cN_nn ratR ratO one_nn P.length)))) (ratO.le_refl _)
  have y0 : ratO.le ratR.zero (ratR.mul (Mx a b L P) (TrFloor.dfc θ)) := ratO.mul_nonneg _ _ M00 (ratO.mul_nonneg _ _ (SU2CharExp.cN_nn ratR ratO one_nn 16) (SphPos.sq0 θ))
  have x0 := to_sub ratR ratO _ _ e0
  have es := ex_sub (N + (d + 1)) _ _ x0 y0
  have en1 := ExpGain.ex_nn (N + (d + 1)) _ x0
  have en2 := ExpGain.ex_nn (N + (d + 1)) _ y0
  have ee : ratR.add (ratR.add (ratR.add (Mx a b L P) (Mx a b L P)) (ratR.neg (ratR.mul (Mx a b L P) (TrFloor.dfc θ)))) (ratR.mul (Mx a b L P) (TrFloor.dfc θ)) = ratR.add (Mx a b L P) (Mx a b L P) := by
    generalize ratR.mul (Mx a b L P) (TrFloor.dfc θ) = z
    generalize Mx a b L P = z'
    lib_ring
  rw [ee] at es
  have C0 : ratO.le ratR.zero (ratR.add (Cw M0) (Cw M0)) := nn_add ratR ratO _ _ (SU2CharExp.cN_nn ratR ratO one_nn _) (SU2CharExp.cN_nn ratR ratO one_nn _)
  have K00 := ExpGain.ex_nn (N + (d + 1)) _ (nn_add ratR ratO _ _ M00 M00)
  have st : ratO.le (ExpGain.ex (N + (d + 1)) (ratR.add (Mx a b L P) (Mx a b L P)))
      (ratR.mul (FormPow.qf ratR (wn w1 (n + j + m)) (ln l1 (n + j + m)) (TrFloor.un θ (n + j + m)) (Wt (n + j + m) v s t a b L P (N + (d + 1)) w1 l1)) (Psi v (n + j + m) a b L P (N + (d + 1)) θ M0)) := by
    unfold Psi
    generalize FormPow.qf ratR (wn w1 (n + j + m)) (ln l1 (n + j + m)) (TrFloor.un θ (n + j + m)) (Wt (n + j + m) v s t a b L P (N + (d + 1)) w1 l1) = Z at fo ⊢
    generalize ExpGain.ex (N + (d + 1)) (ratR.add (Mx a b L P) (Mx a b L P)) = k0 at es ⊢
    generalize ExpGain.ex (N + (d + 1)) (ratR.add (ratR.add (Mx a b L P) (Mx a b L P)) (ratR.neg (ratR.mul (Mx a b L P) (TrFloor.dfc θ)))) = x1 at es fo en1
    generalize ExpGain.ex (N + (d + 1)) (ratR.mul (Mx a b L P) (TrFloor.dfc θ)) = x2 at es en2 ⊢
    have pv := pk0 _ C0 v
    have pn := pk0 _ C0 (n + j + m)
    generalize pk (ratR.add (Cw M0) (Cw M0)) v = c1 at mv pv ⊢
    generalize pk (ratR.add (Cw M0) (Cw M0)) (n + j + m) = c2 at mn pn ⊢
    generalize TrFloor.mun θ w1 l1 v = m1 at mv fo
    generalize TrFloor.mun θ w1 l1 (n + j + m) = m2 at mn fo
    have o1 := ratO.le_trans _ _ _ one_nn mn
    have g1 := PlaqMove.mul_sq ratR ratO _ _ _ _ one_nn o1 mn mn
    have g2 := PlaqMove.mul_sq ratR ratO _ _ _ _ one_nn (ratO.mul_nonneg _ _ o1 o1) mv g1
    have x12 := ratO.mul_nonneg _ _ en1 en2
    have g3 := ratO.mul_nonneg _ _ x12 (to_sub ratR ratO _ _ g2)
    have g4 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ en2 (ratO.mul_nonneg _ _ pv (ratO.mul_nonneg _ _ pn pn))) (to_sub ratR ratO _ _ fo)
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ es) g3) g4) ?_
    lib_ring
  have p0 := FormPow.sqn_nn ratR ratO _ K00 (J + 1)
  have r := sqn_mo _ _ K00 st (J + 1)
  rw [sqn_mu] at r
  rw [hk, kk_ix]
  refine ratO.le_trans _ _ _ r ?_
  have PS : ratO.le ratR.zero (FormPow.sqn ratR (Psi v (n + j + m) a b L P (N + (d + 1)) θ M0) (J + 1)) := TwistGap.sq0 ratR ratO _
  exact ratO.mul_le_mul_right _ _ _ lo PS

include hL hP a0 b0 hN w0 w11 hq hx hE hE' hD T hlam he he1 hd hQ1 hQ hM hk e0 hM0 q0 eq ρ0 hρ h2 η0 eη δ0 hδ in
/-- **the loss of the slice from the loss of the small fields at the good values, with a condition on numbers** -/
theorem slice (c δ' : Q) (nc : ratO.le ratR.zero c) (nδ' : ratO.le ratR.zero δ') (hC : ratO.le ratR.one (ratR.mul (ratR.mul (ratR.add ratR.one δ') (ratR.add ratR.one δ')) c)) (G : GoodTr.SmallGood v n j m s t a b L P N d w1 l1 k δ c)
    (hS : ratO.le (ratR.mul (ratR.add ratR.one δ') (ratR.mul (cN ratR (k + k + 1 + 1)) (ratR.mul η (FormPow.sqn ratR (Psi v (n + j + m) a b L P (N + (d + 1)) θ M0) (J + 1))))) (ratR.mul δ' δ)) :
    ratO.le (ratR.mul (I ratR (wn w1 (n + j + m)) (ln l1 (n + j + m)) (fun p => Wp v n j m s t a b L P (N + (d + 1)) w1 l1 k p p)) (I ratR (wn w1 (n + j + m)) (ln l1 (n + j + m)) (fun p => Wp v n j m s t a b L P (N + (d + 1)) w1 l1 k p p)))
      (ratR.mul (ratR.mul (ratR.add (ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one δ') (ratR.add ratR.one δ')) c) (ratR.mul (ratR.mul BlockPick.tw BlockPick.tw) BlockPick.tw)) (ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one δ') (ratR.add ratR.one δ')) c) (ratR.mul (ratR.mul BlockPick.tw BlockPick.tw) BlockPick.tw))) (pk (Cw M) j))
        (I ratR (wn w1 (n + j + m)) (ln l1 (n + j + m)) (fun p => I ratR (wn w1 (n + j + m)) (ln l1 (n + j + m)) (fun q =>
          ratR.mul (Wp v n j m s t a b L P (N + (d + 1)) w1 l1 k p q) (Wp v n j m s t a b L P (N + (d + 1)) w1 l1 k p q))))) := by
  have tp := top v n j m s t a b L P N d w1 l1 k hL hP a0 b0 w0 w11 E D hq hx M hE hE' hD T J hk θ e0 M0 hM0 q ρ q0 eq ρ0 hρ h2
  have S0 : ratO.le ratR.zero (GoodTr.St v n j m s t a b L P N d w1 l1 k) := I_nn ratR ratO _ _ (wn_nn w1 w0 j) _ (GoodTr.tx_nn v n j m s t a b L P N d w1 l1 k a0 b0 w0)
  refine GoodTr.slice v n j m s t a b L P N d w1 l1 k hL hP a0 b0 hN w0 w11 E D hq hx lam e Q' M hE hE' hD T hlam he he1 hd hQ1 hQ hM η η0 eη δ δ0 hδ c δ' nc nδ' hC G ?_
  have c0 := ratO.mul_nonneg _ _ (nn_add ratR ratO _ _ one_nn nδ') (ratO.mul_nonneg _ _ (SU2CharExp.cN_nn ratR ratO one_nn (k + k + 1 + 1)) η0)
  have u1 := ratO.mul_nonneg _ _ c0 (to_sub ratR ratO _ _ tp)
  have u2 := ratO.mul_nonneg _ _ S0 (to_sub ratR ratO _ _ hS)
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ u1 u2) ?_
  generalize kk ratR (ExpGain.ex (N + (d + 1)) (ratR.add (Mx a b L P) (Mx a b L P))) (k + k + 1) = x1
  generalize FormPow.sqn ratR (Psi v (n + j + m) a b L P (N + (d + 1)) θ M0) (J + 1) = x2
  generalize GoodTr.St v n j m s t a b L P N d w1 l1 k = x3
  generalize cN ratR (k + k + 1 + 1) = x4
  lib_ring
end

end TrNum

#print axioms TrNum.ex_sub
#print axioms TrNum.top
#print axioms TrNum.slice
