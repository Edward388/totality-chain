/-
  ym/FitAny — T45, CL1-b3 (Band0, region of BandP, step 47m-15ex): **the grid sums of one Gaussian variable for every small step**.
  In ym/PivFit the step h of the grid is chosen by the proof, and it is as small as (3/4)^(M+1).  Here h is any rational number under conditions which are powers of the other numbers.
    gm_lo  the number Γ of ym/PivOne is at least R / (2 (M + 2)): near 0 the weight is at least 1/2
    Stp    the conditions on the step h: h (q₁ + 2) ≤ d, the error for d is at most τ R / (2 (M + 2)), and h / R is a ratio of natural numbers
    fit fit2 fit3   the statements of ym/PivFit, ym/PivGrid and ym/GridFit **for every step h with these conditions**
  BandP, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.GridFit
import ym.LinkMass
import ym.LinkBmp
import ym.BmpMean
import ym.BasePlain

namespace FitAny

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open SU2Char (cN)
open YMChain (Pos)
open LinkIntegral (pwR)
open BlockSum (sN sN_ad)
open RiemGrid (pt Rs c0)
open GauWei (ga Lg eb cl)
open PivOne (Sq Gm er ar gq gq_nn)
open RateInv (cp)
open WedgeLoss (hf)
open BmpMean (hf0)
open LinkMass (hh1)
open PivFit (o1 dv1 dv2 rtx t2 c65 key nup nlo cov)
open PivGrid (root)

theorem cmu (a b : Nat) : cN ratR (a * b) = ratR.mul (cN ratR a) (cN ratR b) := SU2CharExp.cN_mul ratR a b

theorem half_le (z t : Q) (h : ratR.add z z = ratR.one) (z0 : ratO.le ratR.zero z) (tt : ratO.le (ratR.add t t) ratR.one) : ratO.le z (ratR.add ratR.one (ratR.neg t)) := by
  refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ z0 (to_sub ratR ratO _ _ tt)) ?_
  refine Eq.trans (b := ratR.add (ratR.add (ratR.add z z) (ratR.neg (ratR.mul t (ratR.add z z)))) (ratR.neg z)) (by
    rw [h]
    lib_ring) (by lib_ring)

section
variable (R : Q) (Rp : Pos ratR ratO R) (i : Q) (i0 : ratO.le ratR.zero i) (hi : ratR.mul i (ratR.mul R R) = ratR.one) (M : Nat)

include Rp i0 hi in
/-- the weight near 0 -/
theorem ga_half (y x : Q) (y0 : ratO.le ratR.zero y) (hy : ratR.mul (cN ratR (M + 2)) (ratR.add y y) = R) (h1 : ratO.le (ratR.neg y) x) (h2 : ratO.le x y) : ratO.le hf (ga R i M x) := by
  have μ0 := c0 (M + 1)
  have cn : cN ratR (M + 2) = ratR.add ratR.one (cN ratR (M + 1)) := rfl
  rw [cn] at hy
  have yR : ratO.le y R := by
    rw [← hy]
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ y0 (ratO.mul_nonneg _ _ μ0 (nn_add ratR ratO _ _ y0 y0))) ?_
    generalize cN ratR (M + 1) = m
    lib_ring
  have x1 : ratO.le (ratR.neg R) x := of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ h1) (to_sub ratR ratO _ _ yR)) (by lib_ring)
  have x2 := ratO.le_trans _ _ _ h2 yR
  have E : eb R i x = ratR.add ratR.one (ratR.neg (ratR.mul i (ratR.mul x x))) := by
    unfold eb
    rw [GauWei.cl_in R x x1 x2]
  have xy : ratO.le (ratR.mul x x) (ratR.mul y y) := of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ h1) (to_sub ratR ratO _ _ h2)) (by lib_ring)
  have z0 := ratO.mul_nonneg _ _ i0 (TwistGap.sq0 ratR ratO y)
  have z4 : ratR.mul (ratR.mul (ratR.add ratR.one (cN ratR (M + 1))) (ratR.add ratR.one (cN ratR (M + 1)))) (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul i (ratR.mul y y)))) = ratR.one := by
    refine Eq.trans ?_ hi
    rw [← hy]
    generalize cN ratR (M + 1) = m
    lib_ring
  have ll : ratO.le (ratR.add ratR.one (ratR.neg (ratR.mul i (ratR.mul y y)))) (eb R i x) := by
    rw [E]
    refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ i0 (to_sub ratR ratO _ _ xy)) (by lib_ring)
  have tt : ratO.le (ratR.add (ratR.mul (cN ratR (M + 1)) (ratR.mul i (ratR.mul y y))) (ratR.mul (cN ratR (M + 1)) (ratR.mul i (ratR.mul y y)))) ratR.one := by
    rw [← z4]
    generalize ratR.mul i (ratR.mul y y) = z at z0 ⊢
    generalize cN ratR (M + 1) = m at μ0 ⊢
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (TwistGap.sq0 ratR ratO (ratR.add ratR.one ratR.one) |> fun a => ratO.mul_nonneg _ _ a z0) (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (nn_add ratR ratO _ _ (TwistGap.sq0 ratR ratO (ratR.add ratR.one ratR.one)) (nn_add ratR ratO _ _ o1 o1)) μ0) z0))
      (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (TwistGap.sq0 ratR ratO (ratR.add ratR.one ratR.one)) (ratO.mul_nonneg _ _ μ0 μ0)) z0)) ?_
    lib_ring
  have z1 : ratO.le (ratR.mul i (ratR.mul y y)) ratR.one := by
    rw [← z4]
    generalize ratR.mul i (ratR.mul y y) = z at z0 ⊢
    generalize cN ratR (M + 1) = m at μ0 ⊢
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ o1 o1) o1) z0)
      (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (TwistGap.sq0 ratR ratO (ratR.add ratR.one ratR.one)) (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ μ0 μ0) (ratO.mul_nonneg _ _ μ0 μ0))) z0)) ?_
    lib_ring
  have b := LinkBmp.bern _ z1 (M + 1)
  have c := half_le hf _ hh1 hf0 tt
  have u0 : ratO.le ratR.zero (ratR.add ratR.one (ratR.neg (ratR.mul i (ratR.mul y y)))) := to_sub ratR ratO _ _ z1
  exact ratO.le_trans _ _ _ c (ratO.le_trans _ _ _ b (PivOne.pw_mo _ _ u0 ll (M + 1)))

include Rp i0 hi in
/-- **Γ from below** -/
theorem gm_lo (η : Q) (η0 : ratO.le ratR.zero η) (m : Nat) (h : ratR.mul (cN ratR (m * (M + 2) + m * (M + 2))) η = R) :
    ratO.le (ratR.mul (ratR.mul (cN ratR (m + m)) η) hf) (Gm R i M η (m * (M + 2) + (m * (M + 2) + m * (M + 2)) + m * (M + 2))) := by
  have e4 : m * (M + 2) + (m * (M + 2) + m * (M + 2)) + m * (M + 2) = (m * (M + 2) + m * (M + 1)) + (m + m) + (m * (M + 2) + m * (M + 1)) := by lib_nat
  have es : (m * (M + 2) + m * (M + 1)) + m = m * (M + 2) + m * (M + 2) := by lib_nat
  rw [e4]
  generalize hs : m * (M + 2) + m * (M + 1) = s at es
  have hsm : ratR.add (ratR.mul (cN ratR s) η) (ratR.mul (cN ratR m) η) = R := by
    rw [← h, ← es, SU2Char.cN_add ratR s m]
    generalize cN ratR s = a
    generalize cN ratR m = b
    lib_ring
  have hy : ratR.mul (cN ratR (M + 2)) (ratR.add (ratR.mul (cN ratR m) η) (ratR.mul (cN ratR m) η)) = R := by
    rw [← h, SU2Char.cN_add ratR (m * (M + 2)), cmu m (M + 2)]
    generalize cN ratR (M + 2) = a
    generalize cN ratR m = b
    lib_ring
  have y0 := ratO.mul_nonneg _ _ (c0 m) η0
  have t := BumpIn.sN_in (fun j => ga R i M (pt η (ratR.neg R) 1 j)) (fun j => PivOne.ga_nn R i M _ Rp.1 i0 hi) s (m + m) s
  have g := BumpTail.sN_g (fun j => ga R i M (pt η (ratR.neg R) 1 (s + j))) hf (m + m) (fun j hj => by
    have e : pt η (ratR.neg R) 1 (s + j) = ratR.add (ratR.neg (ratR.mul (cN ratR m) η)) (ratR.mul (cN ratR j) η) := by
      unfold pt
      rw [SU2CharExp.cN_one, SU2Char.cN_add ratR s j, ← hsm]
      generalize cN ratR m = u
      generalize cN ratR j = v
      generalize cN ratR s = w
      lib_ring
    have a := ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ (PickTw.cN_mo j (m + m) (Nat.le_of_lt hj))) η0
    rw [SU2Char.cN_add ratR m m] at a
    refine ga_half R Rp i i0 hi M _ _ y0 hy ?_ ?_
    · rw [e]
      refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (c0 j) η0) ?_
      generalize ratR.mul (cN ratR j) η = v
      generalize ratR.mul (cN ratR m) η = u
      lib_ring
    · rw [e]
      refine of_cert ratR ratO _ _ _ a ?_
      generalize cN ratR j = v
      generalize cN ratR m = u
      lib_ring)
  have w := ExpProdTail.mul_le_l ratR ratO η η0 (ratO.le_trans _ _ _ g t)
  unfold Gm Rs
  refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) (ratO.le_trans _ _ _ w (R2aAbs.leq ratR ratO _ _ ?_))
  · generalize cN ratR (m + m) = u
    generalize hf = v
    lib_ring
  · rw [SU2CharExp.cN_one, ratR.one_mul]

theorem er_0 (d : Q) (R0 : ratO.le ratR.zero R) (l0 : ratO.le ratR.zero (Lg R i M)) (d0 : ratO.le ratR.zero d) : ratO.le ratR.zero (er R i M d) :=
  ratO.mul_nonneg _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ R0 R0) (nn_add ratR ratO _ _ d0 d0)) (ratO.mul_nonneg _ _ l0 (nn_add ratR ratO _ _ d0 d0))

/-- a fine step -/
theorem fine (h : Q) (ph : Pos ratR ratO h) (A B n : Nat) (B1 : 1 ≤ B) (hAB : ratR.mul (cN ratR A) h = ratR.mul (cN ratR B) R) (a0 : Nat) :
    ∃ (a : Nat) (η : Q), a0 ≤ a ∧ Pos ratR ratO η ∧ ratR.mul (cN ratR (a + 1)) η = h ∧ ratR.mul (cN ratR (A * (a0 + 1) * (n + 1) + A * (a0 + 1) * (n + 1))) η = R := by
  have g1 : a0 + 1 ≤ B * (a0 + 1) * (n + 1) + B * (a0 + 1) * (n + 1) :=
    Nat.le_trans (Nat.le_trans (Nat.le_of_eq ((Nat.mul_one _).symm.trans (congrArg (fun z => z * 1) (Nat.one_mul (a0 + 1)).symm))) (Nat.mul_le_mul (Nat.mul_le_mul B1 (Nat.le_refl (a0 + 1))) (Nat.succ_le_succ (Nat.zero_le n)))) (Nat.le_add_left _ _)
  obtain ⟨a, ha⟩ : ∃ a, B * (a0 + 1) * (n + 1) + B * (a0 + 1) * (n + 1) = a + 1 := by
    obtain ⟨x, e⟩ := BasePlain.le_ex _ _ g1
    exact ⟨a0 + x, e.trans (by lib_nat)⟩
  have Dp : Pos ratR ratO (cN ratR (a + 1)) := cp a
  have uq : ratR.mul (cN ratR (a + 1)) (invQ (cN ratR (a + 1))) = ratR.one := mul_invQ _ Dp.2
  have ip := SphPos.inv_pos _ Dp
  have k : ratR.mul (cN ratR (A * (a0 + 1) * (n + 1) + A * (a0 + 1) * (n + 1))) h = ratR.mul (cN ratR (a + 1)) R := by
    rw [← ha, SU2Char.cN_add, SU2Char.cN_add, cmu (A * (a0 + 1)), cmu A, cmu (B * (a0 + 1)), cmu B]
    generalize cN ratR (a0 + 1) = x
    generalize cN ratR (n + 1) = y
    refine Eq.trans (b := ratR.mul (ratR.add (ratR.mul x y) (ratR.mul x y)) (ratR.mul (cN ratR A) h)) ?_ ?_
    · generalize cN ratR A = z
      lib_ring
    · rw [hAB]
      generalize cN ratR B = z
      lib_ring
  refine ⟨a, ratR.mul (invQ (cN ratR (a + 1))) h, Nat.le_of_succ_le_succ (Nat.le_trans g1 (Nat.le_of_eq ha)), HomPos.pos_mul _ _ ip ph, ?_, ?_⟩
  · generalize invQ (cN ratR (a + 1)) = v at uq ⊢
    rw [← ratR.mul_assoc, uq, ratR.one_mul]
  · generalize invQ (cN ratR (a + 1)) = v at uq ⊢
    generalize cN ratR (A * (a0 + 1) * (n + 1) + A * (a0 + 1) * (n + 1)) = w at k ⊢
    refine Eq.trans (b := ratR.mul v (ratR.mul w h)) (by lib_ring) ?_
    rw [k, ← ratR.mul_assoc, ratR.mul_comm v, uq, ratR.one_mul]

include Rp i0 hi in
/-- **every small step, for all pivots** -/
theorem fit (q0 q1 ε h τ d c1 : Q) (A B : Nat) (p0 : Pos ratR ratO q0) (p1 : ratO.le ratR.zero q1) (pε : Pos ratR ratO ε) (ph : Pos ratR ratO h) (A1 : 1 ≤ A) (B1 : 1 ≤ B) (hAB : ratR.mul (cN ratR A) h = ratR.mul (cN ratR B) R)
    (tp : Pos ratR ratO τ) (t1 : ratO.le (ratR.add τ τ) ratR.one) (ht : ratR.mul τ (ratR.add c65 (ratR.add ε ε)) = ε) (dp : Pos ratR ratO d) (hd : ratO.le (ratR.mul h (ratR.add q1 t2)) d)
    (cc : Pos ratR ratO c1) (hc : ratR.mul (cN ratR (M + 2)) (ratR.add c1 c1) = R) (he : ratO.le (er R i M d) (ratR.mul τ c1)) :
    ∃ X l, ratO.le ratR.zero X ∧ Pos ratR ratO l ∧
      (∀ q, ratO.le q0 q → ratO.le q q1 → ∀ x n, ratO.le (ratR.mul (ratR.mul (Sq i M h q x n) (Sq i M h q x n)) q) (ratR.mul (ratR.add ratR.one ε) l)) ∧
      (∀ q, ratO.le q0 q → ratO.le q q1 → ∀ x n, ratO.le x (ratR.neg X) → ratO.le X (ratR.add x (ratR.mul (cN ratR n) h)) → ratO.le l (ratR.mul (ratR.mul (Sq i M h q x n) (Sq i M h q x n)) q)) := by
  have R0 := Rp.1
  obtain ⟨n0, hn0⟩ := ar τ ratR.one tp
  obtain ⟨a0, ha0⟩ := ar q0 (ratR.mul (cN ratR (n0 + 1)) (cN ratR (n0 + 1))) p0
  have l0 := PivOne.lg_nn R R0 i i0 M
  obtain ⟨a, η, la, ηp, hDη, hη⟩ := fine R h ph A B (M + 1) B1 hAB a0
  have ha : ratO.le (ratR.mul (cN ratR (n0 + 1)) (cN ratR (n0 + 1))) (ratR.mul (cN ratR a) q0) := by
    refine ratO.le_trans _ _ _ ha0 (of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ (PickTw.cN_mo a0 a la)) p0.1) ?_)
    generalize cN ratR a = u
    generalize cN ratR a0 = v
    lib_ring
  have Dp : Pos ratR ratO (cN ratR (a + 1)) := cp a
  have gl : ratO.le c1 (Gm R i M η (A * (a0 + 1) * (M + 1 + 1) + (A * (a0 + 1) * (M + 1 + 1) + A * (a0 + 1) * (M + 1 + 1)) + A * (a0 + 1) * (M + 1 + 1))) := by
    refine ratO.le_trans _ _ _ ?_ (gm_lo R Rp i i0 hi M η ηp.1 (A * (a0 + 1)) hη)
    have e : ratO.le (ratR.add c1 c1) (ratR.mul (cN ratR (A * (a0 + 1) + A * (a0 + 1))) η) := by
      refine B3Box.cancelN ratR ratO (cN ratR (M + 2)) _ _ (cp (M + 1)) (R2aAbs.leq ratR ratO _ _ ?_)
      rw [hc, ← hη, SU2Char.cN_add ratR (A * (a0 + 1) * (M + 1 + 1)), SU2Char.cN_add ratR (A * (a0 + 1)) (A * (a0 + 1)), cmu (A * (a0 + 1))]
      generalize cN ratR (A * (a0 + 1)) = x
      show _ = ratR.mul (cN ratR (M + 1 + 1)) _
      generalize cN ratR (M + 1 + 1) = y
      lib_ring
    have h1 := hh1
    have z0 := hf0
    generalize ratR.mul (cN ratR (A * (a0 + 1) + A * (a0 + 1))) η = y at e ⊢
    generalize hf = z at h1 z0 ⊢
    refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ z0 (to_sub ratR ratO _ _ e)) ?_
    refine Eq.trans (b := ratR.add (ratR.mul y z) (ratR.neg (ratR.mul (ratR.add z z) c1))) (by rw [h1, ratR.one_mul]) (by lib_ring)
  generalize A * (a0 + 1) * (M + 1 + 1) = m at hη gl
  subst hDη
  have hp := ph
  have sB : ratO.le (ratR.mul (ratR.add (ratR.mul (cN ratR (a + 1)) (ratR.add q1 ratR.one)) ratR.one) η) d := by
    refine ratO.le_trans _ _ _ (of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (c0 a) ηp.1) ?_) hd
    refine Eq.symm ?_
    have e : cN ratR (a + 1) = ratR.add ratR.one (cN ratR a) := rfl
    rw [e]
    unfold t2
    generalize cN ratR a = u
    lib_ring
  have hK : ratO.le R (pt η (ratR.neg R) 1 (m + (m + m) + m)) := R2aAbs.leq ratR ratO _ _ (cov R η m hη).symm
  have e0 := er_0 R i M d R0 l0 dp.1
  have hup := PivOne.up R R0 i i0 hi M η ηp d (m + (m + m) + m) hK
  have hlo := PivOne.lo R R0 i i0 hi M η ηp d (m + (m + m) + m) hK
  generalize er R i M d = e at e0 he hup hlo
  generalize Gm R i M η (m + (m + m) + m) = g at gl hup hlo
  have g0 := ratO.le_trans _ _ _ cc.1 gl
  have e2 : ratO.le e (ratR.mul τ g) := by
    exact ratO.le_trans _ _ _ he (ExpProdTail.mul_le_l ratR ratO τ tp.1 gl)
  have K := key τ ε g e tp.1 t1 ht pε.1 g0 e0 e2
  have ge0 : ratO.le ratR.zero (ratR.add g (ratR.neg e)) := by
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ e2) (ratO.mul_nonneg _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ t1) tp.1) g0)) ?_
    lib_ring
  have gep : Pos ratR ratO (ratR.add g (ratR.neg e)) := by
    have z : Pos ratR ratO (ratR.mul τ (c1)) := HomPos.pos_mul _ _ tp cc
    have y : ratO.le (ratR.mul τ (c1)) (ratR.add g (ratR.neg e)) := by
      refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ e2) (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ t1) g0)) (ratO.mul_nonneg _ _ tp.1 (to_sub ratR ratO _ _ gl))) ?_
      lib_ring
    exact ⟨ge0, fun q => z.2 (ratO.le_antisymm _ _ (q ▸ y) z.1)⟩
  -- the step
  have uq : ratR.mul (cN ratR (a + 1)) (invQ (cN ratR (a + 1))) = ratR.one := mul_invQ _ Dp.2
  have up' := SphPos.inv_pos _ Dp
  have sp : Pos ratR ratO (ratR.mul (ratR.mul (ratR.add ratR.one τ) (ratR.mul (cN ratR (a + 1)) η)) (ratR.mul (ratR.add ratR.one τ) (ratR.mul (cN ratR (a + 1)) η))) := by
    have x : Pos ratR ratO (ratR.mul (ratR.add ratR.one τ) (ratR.mul (cN ratR (a + 1)) η)) := HomPos.pos_mul _ _ (HomPos.pos_ge _ (of_cert ratR ratO _ _ _ tp.1 (by lib_ring))) hp
    exact HomPos.pos_mul _ _ x x
  -- the square roots
  have roots : ∀ q, ratO.le q0 q → ratO.le q q1 → ∃ p : Nat, Pos ratR ratO (ratR.mul (cN ratR p) η) ∧ ratO.le (ratR.mul (cN ratR (p + 1)) η) d ∧
      ratO.le (ratR.mul (ratR.mul (cN ratR p) (invQ (cN ratR (a + 1)))) (ratR.mul (cN ratR p) (invQ (cN ratR (a + 1))))) q ∧
      ratO.le q (ratR.mul (ratR.mul (cN ratR (p + 1)) (invQ (cN ratR (a + 1)))) (ratR.mul (cN ratR (p + 1)) (invQ (cN ratR (a + 1))))) ∧
      ratO.le (ratR.mul (cN ratR (p + 1)) (invQ (cN ratR (a + 1)))) (ratR.mul (ratR.add ratR.one τ) (ratR.mul (cN ratR p) (invQ (cN ratR (a + 1))))) := fun q hq hq' => by
    have qn := ratO.le_trans _ _ _ p0.1 hq
    have D1 : ratO.le ratR.one (cN ratR (a + 1)) := of_cert ratR ratO _ _ _ (c0 a) (by
      refine Eq.symm ?_
      show cN ratR a = ratR.add (ratR.add ratR.one (cN ratR a)) (ratR.neg ratR.one)
      generalize cN ratR a = u
      lib_ring)
    have s : ratO.le (ratR.mul (cN ratR (n0 + 1)) (cN ratR (n0 + 1))) (ratR.mul (ratR.mul (cN ratR (a + 1)) (cN ratR (a + 1))) q) := by
      refine ratO.le_trans _ _ _ ha (of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ (PickTw.cN_mo a (a + 1) (Nat.le_succ a))) p0.1) (ratO.mul_nonneg _ _ Dp.1 (to_sub ratR ratO _ _ hq)))
        (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ Dp.1 (to_sub ratR ratO _ _ D1)) qn)) ?_)
      generalize cN ratR (a + 1) = u
      generalize cN ratR a = v
      lib_ring
    obtain ⟨p, np, p2, p3⟩ := rtx _ (n0 + 1) s
    have pn : Pos ratR ratO (cN ratR p) := HomPos.pos_ge _ (by
      have t := PickTw.cN_mo 1 p (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le n0)) np)
      rw [SU2CharExp.cN_one] at t
      exact t)
    have pD : ratO.le (cN ratR p) (ratR.mul (cN ratR (a + 1)) (ratR.add q1 ratR.one)) := by
      refine CorrAny.of_sq _ _ (ratO.mul_nonneg _ _ Dp.1 (nn_add ratR ratO _ _ p1 o1)) (ratO.le_trans _ _ _ p2 ?_)
      refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (TwistGap.sq0 ratR ratO (cN ratR (a + 1))) (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ hq') (nn_add ratR ratO _ _ (TwistGap.sq0 ratR ratO q1) (nn_add ratR ratO _ _ p1 o1)))) ?_
      generalize cN ratR (a + 1) = u
      lib_ring
    refine ⟨p, HomPos.pos_mul _ _ pn ηp, ?_, ?_, ?_, ?_⟩
    · refine ratO.le_trans _ _ _ (of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ pD) ηp.1) ?_) sB
      refine Eq.symm ?_
      show _ = ratR.add _ (ratR.neg (ratR.mul (ratR.add ratR.one (cN ratR p)) η))
      generalize ratR.mul (cN ratR (a + 1)) (ratR.add q1 ratR.one) = u
      generalize cN ratR p = v
      lib_ring
    · generalize invQ (cN ratR (a + 1)) = v at uq ⊢
      refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (TwistGap.sq0 ratR ratO v) (to_sub ratR ratO _ _ p2)) ?_
      refine Eq.symm ?_
      refine Eq.trans (b := ratR.add (ratR.mul (ratR.mul (ratR.mul (cN ratR (a + 1)) v) (ratR.mul (cN ratR (a + 1)) v)) q) (ratR.neg (ratR.mul (ratR.mul (cN ratR p) v) (ratR.mul (cN ratR p) v)))) ?_ ?_
      · generalize cN ratR (a + 1) = u
        generalize cN ratR p = w
        lib_ring
      · rw [uq]
        generalize cN ratR p = w
        lib_ring
    · generalize invQ (cN ratR (a + 1)) = v at uq ⊢
      refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (TwistGap.sq0 ratR ratO v) (to_sub ratR ratO _ _ p3)) ?_
      refine Eq.symm ?_
      refine Eq.trans (b := ratR.add (ratR.mul (ratR.mul (cN ratR (p + 1)) v) (ratR.mul (cN ratR (p + 1)) v)) (ratR.neg (ratR.mul (ratR.mul (ratR.mul (cN ratR (a + 1)) v) (ratR.mul (cN ratR (a + 1)) v)) q))) ?_ ?_
      · generalize cN ratR (a + 1) = u
        generalize cN ratR (p + 1) = w
        lib_ring
      · rw [uq]
        generalize cN ratR (p + 1) = w
        lib_ring
    · have b : ratO.le ratR.one (ratR.mul (cN ratR p) τ) := by
        refine ratO.le_trans _ _ _ hn0 (of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ (PickTw.cN_mo n0 p (Nat.le_trans (Nat.le_succ n0) np))) tp.1) ?_)
        generalize cN ratR p = u
        generalize cN ratR n0 = v
        lib_ring
      refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ b) up'.1) ?_
      refine Eq.symm ?_
      show _ = ratR.add _ (ratR.neg (ratR.mul (ratR.add ratR.one (cN ratR p)) (invQ (cN ratR (a + 1)))))
      generalize invQ (cN ratR (a + 1)) = v
      generalize cN ratR p = u
      lib_ring
  have rh : ∀ p : Nat, ratR.mul (ratR.mul (cN ratR p) (invQ (cN ratR (a + 1)))) (ratR.mul (cN ratR (a + 1)) η) = ratR.mul (cN ratR p) η := fun p => by
    generalize invQ (cN ratR (a + 1)) = v at uq ⊢
    refine Eq.trans (b := ratR.mul (ratR.mul (cN ratR (a + 1)) v) (ratR.mul (cN ratR p) η)) ?_ ?_
    · generalize cN ratR (a + 1) = u
      generalize cN ratR p = w
      lib_ring
    · rw [uq, ratR.one_mul]
  have G0 : ∀ q x n, ratO.le ratR.zero (Sq i M (ratR.mul (cN ratR (a + 1)) η) q x n) := fun q x n => BumpIn.sN_nn _ (fun k => PivOne.gq_nn i M _ _) n
  obtain ⟨N, hN⟩ := ar q0 (ratR.mul R R) p0
  have N1 : ratO.le ratR.one (cN ratR (N + 1)) := of_cert ratR ratO _ _ _ (c0 N) (by
    refine Eq.symm ?_
    show cN ratR N = ratR.add (ratR.add ratR.one (cN ratR N)) (ratR.neg ratR.one)
    generalize cN ratR N = u
    lib_ring)
  refine ⟨cN ratR (N + 1), ratR.mul (invQ (ratR.mul (ratR.mul (ratR.add ratR.one τ) (ratR.mul (cN ratR (a + 1)) η)) (ratR.mul (ratR.add ratR.one τ) (ratR.mul (cN ratR (a + 1)) η)))) (ratR.mul (ratR.add g (ratR.neg e)) (ratR.add g (ratR.neg e))),
    c0 _, HomPos.pos_mul _ _ (SphPos.inv_pos _ sp) (HomPos.pos_mul _ _ gep gep), ?_, ?_⟩
  · intro q hq hq' x n
    obtain ⟨p, r1, r2, r3, r4, r5⟩ := roots q hq hq'
    have r2' : ratO.le (ratR.mul (cN ratR p) η) d := ratO.le_trans _ _ _ (of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ (PickTw.cN_mo p (p + 1) (Nat.le_succ p))) ηp.1) (by
      generalize cN ratR p = u
      generalize cN ratR (p + 1) = v
      lib_ring)) r2
    have u := hup _ q _ r3 p (rh p) r1 r2' x n
    rw [← rh p] at u
    have v := nup _ q _ _ _ τ _ (G0 q x n) hp.1 tp.1 (ratO.mul_nonneg _ _ (c0 _) up'.1) r4 r5 u
    have w := dv1 _ _ _ sp (ratO.le_trans _ _ _ v K)
    refine ratO.le_trans _ _ _ w (R2aAbs.leq ratR ratO _ _ ?_)
    generalize invQ (ratR.mul (ratR.mul (ratR.add ratR.one τ) (ratR.mul (cN ratR (a + 1)) η)) (ratR.mul (ratR.add ratR.one τ) (ratR.mul (cN ratR (a + 1)) η))) = s
    generalize ratR.mul (ratR.add g (ratR.neg e)) (ratR.add g (ratR.neg e)) = y
    lib_ring
  · intro q hq hq' x n x1 x2
    obtain ⟨p, r1, r2, r3, r4, r5⟩ := roots q hq hq'
    have r1' : Pos ratR ratO (ratR.mul (cN ratR (p + 1)) η) := HomPos.pos_mul _ _ (cp p) ηp
    have r0 : ratO.le ratR.zero (ratR.mul (cN ratR (p + 1)) (invQ (cN ratR (a + 1)))) := ratO.mul_nonneg _ _ (c0 _) up'.1
    have rX : ratO.le R (ratR.mul (ratR.mul (cN ratR (p + 1)) (invQ (cN ratR (a + 1)))) (cN ratR (N + 1))) := by
      refine CorrAny.of_sq _ _ (ratO.mul_nonneg _ _ r0 (c0 _)) (ratO.le_trans _ _ _ hN ?_)
      have q4 := ratO.le_trans _ _ _ hq r4
      generalize ratR.mul (cN ratR (p + 1)) (invQ (cN ratR (a + 1))) = r at r0 q4 ⊢
      refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ q4) (TwistGap.sq0 ratR ratO (cN ratR (N + 1)))) (ratO.mul_nonneg _ _ p0.1 (ratO.mul_nonneg _ _ (c0 (N + 1)) (to_sub ratR ratO _ _ N1))))
        (ratO.mul_nonneg _ _ p0.1 (to_sub ratR ratO _ _ (PickTw.cN_mo N (N + 1) (Nat.le_succ N))))) ?_
      generalize cN ratR (N + 1) = u
      generalize cN ratR N = v
      lib_ring
    have y1 : ratO.le (ratR.mul (ratR.mul (cN ratR (p + 1)) (invQ (cN ratR (a + 1)))) x) (ratR.neg R) := by
      generalize ratR.mul (cN ratR (p + 1)) (invQ (cN ratR (a + 1))) = r at r0 rX ⊢
      refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ rX) (ratO.mul_nonneg _ _ r0 (to_sub ratR ratO _ _ x1))) ?_
      generalize cN ratR (N + 1) = u
      lib_ring
    have y2 := ratO.le_trans _ _ _ rX (ExpProdTail.mul_le_l ratR ratO _ r0 x2)
    have u := hlo _ q _ r4 (p + 1) (rh (p + 1)) r1' r2 x n y1 y2
    rw [← rh (p + 1)] at u
    exact dv2 _ _ _ sp (nlo _ q _ _ _ τ _ (G0 q x n) hp.1 tp.1 ge0 r3 r5 u)

/-- **the conditions on the step** -/
def Stp (q1 ε h : Q) : Prop := ∃ (δ τ d c : Q) (A B : Nat), Pos ratR ratO δ ∧ ratO.le (ratR.mul (ratR.mul (ratR.add ratR.one δ) (ratR.add ratR.one δ)) (ratR.add ratR.one δ)) (ratR.add ratR.one ε) ∧
  Pos ratR ratO τ ∧ ratO.le (ratR.add τ τ) ratR.one ∧ ratR.mul τ (ratR.add c65 (ratR.add δ δ)) = δ ∧ Pos ratR ratO d ∧ ratO.le (ratR.mul h (ratR.add q1 t2)) d ∧
  Pos ratR ratO c ∧ ratR.mul (cN ratR (M + 2)) (ratR.add c c) = R ∧ ratO.le (er R i M d) (ratR.mul τ c) ∧ 1 ≤ A ∧ 1 ≤ B ∧ ratR.mul (cN ratR A) h = ratR.mul (cN ratR B) R

include Rp i0 hi in
/-- **one number for each pivot** -/
theorem fit2 (q0 q1 ε h : Q) (p0 : Pos ratR ratO q0) (p1 : ratO.le ratR.zero q1) (ph : Pos ratR ratO h) (st : Stp R i M q1 ε h) :
    ∃ X l, ratO.le ratR.zero X ∧ Pos ratR ratO l ∧
      (∀ q, ratO.le q0 q → ratO.le q q1 → ∃ u, ratO.le ratR.zero u ∧ (∀ x n, ratO.le (Sq i M h q x n) u) ∧ ratO.le (ratR.mul (ratR.mul u u) q) (ratR.mul (ratR.add ratR.one ε) l)) ∧
      (∀ q, ratO.le q0 q → ratO.le q q1 → ∃ v, ratO.le ratR.zero v ∧ (∀ x n, ratO.le x (ratR.neg X) → ratO.le X (ratR.add x (ratR.mul (cN ratR n) h)) → ratO.le v (Sq i M h q x n)) ∧ ratO.le l (ratR.mul (ratR.mul v v) q)) := by
  obtain ⟨δ, τ, d, c, A, B, dp, d2, tp, t1, ht, pd, hd, pc, hc, he, A1, B1, hAB⟩ := st
  have ud : Pos ratR ratO (ratR.add ratR.one δ) := HomPos.pos_ge _ (of_cert ratR ratO _ _ _ dp.1 (by lib_ring))
  obtain ⟨X, l, a3, a4, a5, a6⟩ := fit R Rp i i0 hi M q0 q1 δ h τ d c A B p0 p1 dp ph A1 B1 hAB tp t1 ht pd hd pc hc he
  have uq : ratR.mul (ratR.add ratR.one δ) (invQ (ratR.add ratR.one δ)) = ratR.one := mul_invQ _ ud.2
  have ui := SphPos.inv_pos _ ud
  generalize invQ (ratR.add ratR.one δ) = w at uq ui
  refine ⟨X, ratR.mul w l, a3, HomPos.pos_mul _ _ ui a4, ?_, ?_⟩
  · intro q hq hq'
    have qp : Pos ratR ratO q := ⟨ratO.le_trans _ _ _ p0.1 hq, fun e => p0.2 (ratO.le_antisymm _ _ (e ▸ hq) p0.1)⟩
    have qi := SphPos.inv_pos _ qp
    have qe : ratR.mul q (invQ q) = ratR.one := mul_invQ _ qp.2
    obtain ⟨u, u0, u1, u2⟩ := root (ratR.mul (invQ q) (ratR.mul (ratR.add ratR.one δ) l)) δ (HomPos.pos_mul _ _ qi (HomPos.pos_mul _ _ ud a4)) dp
    refine ⟨u, u0, fun x n => ?_, ?_⟩
    · refine CorrAny.of_sq _ _ u0 (ratO.le_trans _ _ _ (PivFit.dv1 q _ _ qp ?_) u1)
      rw [ratR.mul_comm q]
      exact a5 q hq hq' x n
    · have b := ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ u2) qp.1
      have c := ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ d2) (HomPos.pos_mul _ _ ui a4).1
      generalize invQ q = z at qe b
      refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ b c) ?_
      refine Eq.trans (b := ratR.add (ratR.add (ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one δ) (ratR.add ratR.one δ)) l) (ratR.mul q z)) (ratR.neg (ratR.mul (ratR.mul u u) q)))
        (ratR.add (ratR.mul (ratR.add ratR.one ε) (ratR.mul w l)) (ratR.neg (ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one δ) (ratR.add ratR.one δ)) l) (ratR.mul (ratR.add ratR.one δ) w))))) ?_ (by lib_ring)
      rw [qe, uq]
      lib_ring
  · intro q hq hq'
    have qp : Pos ratR ratO q := ⟨ratO.le_trans _ _ _ p0.1 hq, fun e => p0.2 (ratO.le_antisymm _ _ (e ▸ hq) p0.1)⟩
    have qi := SphPos.inv_pos _ qp
    have qe : ratR.mul q (invQ q) = ratR.one := mul_invQ _ qp.2
    obtain ⟨v, v0, v1, v2⟩ := root (ratR.mul (invQ q) (ratR.mul w l)) δ (HomPos.pos_mul _ _ qi (HomPos.pos_mul _ _ ui a4)) dp
    have v3 : ratO.le (ratR.mul (ratR.mul v v) q) l := by
      have b := ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ v2) qp.1
      generalize invQ q = z at qe b
      refine of_cert ratR ratO _ _ _ b ?_
      refine Eq.trans (b := ratR.add (ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one δ) w) l) (ratR.mul q z)) (ratR.neg (ratR.mul (ratR.mul v v) q))) ?_ (by lib_ring)
      rw [qe, uq]
      lib_ring
    refine ⟨v, v0, fun x n x1 x2 => ?_, ?_⟩
    · refine CorrAny.of_sq _ _ (BumpIn.sN_nn _ (fun k => gq_nn i M _ _) n) (B3Box.cancelN ratR ratO q _ _ qp ?_)
      rw [ratR.mul_comm q, ratR.mul_comm q]
      exact ratO.le_trans _ _ _ v3 (a6 q hq hq' x n x1 x2)
    · have b := ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ v1) qp.1
      generalize invQ q = z at qe b
      refine of_cert ratR ratO _ _ _ b ?_
      refine Eq.trans (b := ratR.add (ratR.mul (ratR.mul v v) q) (ratR.neg (ratR.mul (ratR.mul w l) (ratR.mul q z)))) ?_ (by lib_ring)
      rw [qe]
      lib_ring
include Rp i0 hi in
/-- **with a length which only covers the support** -/
theorem fit3 (q0 q1 ε h : Q) (p0 : Pos ratR ratO q0) (p1 : ratO.le ratR.zero q1) (ph : Pos ratR ratO h) (st : Stp R i M q1 ε h) (X : Q) (X0 : ratO.le ratR.zero X) (hX : ratO.le (ratR.mul R R) (ratR.mul q0 (ratR.mul X X))) :
    ∃ l, Pos ratR ratO l ∧
      (∀ q, ratO.le q0 q → ratO.le q q1 → ∃ u, ratO.le ratR.zero u ∧ (∀ x n, ratO.le (Sq i M h q x n) u) ∧ ratO.le (ratR.mul (ratR.mul u u) q) (ratR.mul (ratR.add ratR.one ε) l)) ∧
      (∀ q, ratO.le q0 q → ratO.le q q1 → ∃ v, ratO.le ratR.zero v ∧ (∀ x n, ratO.le x (ratR.neg X) → ratO.le X (ratR.add x (ratR.mul (cN ratR n) h)) → ratO.le v (Sq i M h q x n)) ∧ ratO.le l (ratR.mul (ratR.mul v v) q)) := by
  obtain ⟨X', l, a3, a4, a5, a6⟩ := fit2 R Rp i i0 hi M q0 q1 ε h p0 p1 ph st
  refine ⟨l, a4, a5, fun q hq hq' => ?_⟩
  obtain ⟨v, v0, v1, v2⟩ := a6 q hq hq'
  obtain ⟨a, ha⟩ := ar h X' ph
  refine ⟨v, v0, fun x n c1 c2 => ?_, v2⟩
  have hX' : ratO.le (ratR.mul R R) (ratR.mul q (ratR.mul X X)) := ratO.le_trans _ _ _ hX (of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ hq) (TwistGap.sq0 ratR ratO X)) (by lib_ring))
  have e := GridFit.ext R i i0 hi M h q X ph.1 (ratO.le_trans _ _ _ p0.1 hq) X0 hX' x n a a c1 c2
  have k := v1 (ratR.add x (ratR.neg (ratR.mul (cN ratR a) h))) (a + n + a)
    (of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ c1) X0) (to_sub ratR ratO _ _ ha)) (by
      generalize ratR.mul (cN ratR a) h = z
      lib_ring))
    (by
      rw [SU2Char.cN_add, SU2Char.cN_add]
      refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ c2) X0) (to_sub ratR ratO _ _ ha)) ?_
      generalize cN ratR a = z
      generalize cN ratR n = y
      lib_ring)
  rw [e] at k
  exact k

end

end FitAny
#print axioms FitAny.cmu
#print axioms FitAny.half_le
#print axioms FitAny.ga_half
#print axioms FitAny.gm_lo
#print axioms FitAny.er_0
#print axioms FitAny.fine
#print axioms FitAny.fit
#print axioms FitAny.fit2
#print axioms FitAny.fit3
