/-
  ym/PivFit — T45, CL1-b3 (Band0, region of BandP, step 47m-15bl): the grid sums of one Gaussian variable are as near to c / √q as wanted, for all pivots at once.
    rt       a natural number p with p² ≤ X ≤ (p + 1)², above a given number
    gm_lo    the number Γ of ym/PivOne is at least R (3/4)^(M+1) for the fine step η = R / 2m
    key      the numbers: ((1 + τ)² (Γ + e))² ≤ (1 + ε) (Γ − e)² for e ≤ τ Γ and τ (65 + 2 ε) = ε
    fit      **for 0 < q₀ ≤ q₁ and ε > 0 there are a step h, as small as wanted, a length X and a number l with
                S(q)² q ≤ (1 + ε) l   for all q in [q₀, q₁], every shift and every number of terms,
                S(q)² q ≥ l           if the grid covers [−X, X]**
  S(q) is the sum of (1 − i q x²)₊^(M+1) over the grid.  These are the one-variable bounds of ym/CellDbl with a ratio 1 + ε, so for ε = 1 / (number of links) the
  power with the number of links is bounded.  The action of the lattice is not treated here; BandP, Band0 and T45 stay open.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.PivOne
import ym.RateInv
import ym.BumpTail

namespace PivFit

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open SU2Char (cN)
open YMChain (Pos)
open LinkIntegral (pwR)
open BlockSum (sN sN_ad)
open RiemGrid (pt Rs c0)
open GauWei (ga Lg eb cl)
open PivOne (Sq Gm er ar gq)
open RateInv (cp)

/-! ## numbers -/

theorem o1 : ratO.le ratR.zero ratR.one := RootLow.o1

theorem dv1 (s a b : Q) (hs : Pos ratR ratO s) (h : ratO.le (ratR.mul s a) b) : ratO.le a (ratR.mul (invQ s) b) := by
  have q : ratR.mul s (invQ s) = ratR.one := mul_invQ _ hs.2
  have i := (SphPos.inv_pos _ hs).1
  generalize invQ s = v at q i ⊢
  refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ i (to_sub ratR ratO _ _ h)) ?_
  refine Eq.symm ?_
  refine Eq.trans (b := ratR.add (ratR.mul v b) (ratR.neg (ratR.mul (ratR.mul s v) a))) (by lib_ring) ?_
  rw [q]
  lib_ring

theorem dv2 (s a b : Q) (hs : Pos ratR ratO s) (h : ratO.le b (ratR.mul s a)) : ratO.le (ratR.mul (invQ s) b) a := by
  have q : ratR.mul s (invQ s) = ratR.one := mul_invQ _ hs.2
  have i := (SphPos.inv_pos _ hs).1
  generalize invQ s = v at q i ⊢
  refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ i (to_sub ratR ratO _ _ h)) ?_
  refine Eq.symm ?_
  refine Eq.trans (b := ratR.add (ratR.mul (ratR.mul s v) a) (ratR.neg (ratR.mul v b))) (by lib_ring) ?_
  rw [q]
  lib_ring

theorem rt (X : Q) (n : Nat) : ∀ N, ratO.le (ratR.mul (cN ratR n) (cN ratR n)) X → ratO.le X (ratR.mul (cN ratR (n + N)) (cN ratR (n + N))) →
    ∃ p, n ≤ p ∧ ratO.le (ratR.mul (cN ratR p) (cN ratR p)) X ∧ ratO.le X (ratR.mul (cN ratR (p + 1)) (cN ratR (p + 1)))
  | 0, h, h' => ⟨n, Nat.le_refl n, h, ratO.le_trans _ _ _ h' (GaugeTwo.sq_le _ _ (c0 _) (c0 _) (PickTw.cN_mo n (n + 1) (Nat.le_succ n)))⟩
  | N + 1, h, h' => by
    cases ratO.le_total X (ratR.mul (cN ratR (n + N)) (cN ratR (n + N))) with
    | inl a => exact rt X n N h a
    | inr a => exact ⟨n + N, Nat.le_add_right n N, a, h'⟩

theorem rtx (X : Q) (n : Nat) (h : ratO.le (ratR.mul (cN ratR n) (cN ratR n)) X) :
    ∃ p, n ≤ p ∧ ratO.le (ratR.mul (cN ratR p) (cN ratR p)) X ∧ ratO.le X (ratR.mul (cN ratR (p + 1)) (cN ratR (p + 1))) := by
  obtain ⟨N, hN⟩ := CutSharp.arch X
  refine rt X n (N + 1) h (ratO.le_trans _ _ _ hN (ratO.le_trans _ _ _ (PickTw.cN_mo N (n + (N + 1)) (Nat.le_trans (Nat.le_succ N) (Nat.le_add_left (N + 1) n))) ?_))
  have g : ratO.le ratR.one (cN ratR (n + (N + 1))) := by
    have t := PickTw.cN_mo 1 (n + (N + 1)) (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le N)) (Nat.le_add_left (N + 1) n))
    rw [SU2CharExp.cN_one] at t
    exact t
  have z := c0 (n + (N + 1))
  generalize cN ratR (n + (N + 1)) = y at g z ⊢
  exact of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ g) z) (by lib_ring)

/-- two, eight, sixty-five -/
def t2 : Q := ratR.add ratR.one ratR.one
def t8 : Q := ratR.mul t2 (ratR.mul t2 t2)
def c65 : Q := ratR.add (ratR.mul t8 t8) ratR.one

theorem c65_nn : ratO.le ratR.zero c65 := nn_add ratR ratO _ _ (TwistGap.sq0 ratR ratO t8) o1

theorem tau (ε : Q) (hε : Pos ratR ratO ε) : ∃ τ, Pos ratR ratO τ ∧ ratO.le (ratR.add τ τ) ratR.one ∧ ratR.mul τ (ratR.add c65 (ratR.add ε ε)) = ε := by
  have w : Pos ratR ratO (ratR.add c65 (ratR.add ε ε)) := HomPos.pos_ge _ (of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (TwistGap.sq0 ratR ratO t8) (nn_add ratR ratO _ _ hε.1 hε.1)) (by
    unfold c65
    generalize t8 = a
    lib_ring))
  have q : ratR.mul (ratR.add c65 (ratR.add ε ε)) (invQ (ratR.add c65 (ratR.add ε ε))) = ratR.one := mul_invQ _ w.2
  have i := SphPos.inv_pos _ w
  generalize invQ (ratR.add c65 (ratR.add ε ε)) = v at q i
  have e : ratR.mul (ratR.mul ε v) (ratR.add c65 (ratR.add ε ε)) = ε := by
    refine Eq.trans (b := ratR.mul ε (ratR.mul (ratR.add c65 (ratR.add ε ε)) v)) (by lib_ring) ?_
    rw [q]
    lib_ring
  have p := HomPos.pos_mul _ _ hε i
  refine ⟨ratR.mul ε v, p, ?_, e⟩
  generalize ratR.mul ε v = τ at e p
  refine B3Box.cancelN ratR ratO ε _ _ hε ?_
  refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ p.1 c65_nn) ?_
  refine Eq.symm ?_
  refine Eq.trans (b := ratR.add (ratR.mul τ (ratR.add c65 (ratR.add ε ε))) (ratR.neg (ratR.mul ε (ratR.add τ τ)))) (by lib_ring) ?_
  rw [e]
  lib_ring

/-- **the numbers** -/
theorem key (τ ε g e : Q) (t0 : ratO.le ratR.zero τ) (t1 : ratO.le (ratR.add τ τ) ratR.one) (ht : ratR.mul τ (ratR.add c65 (ratR.add ε ε)) = ε) (ε0 : ratO.le ratR.zero ε) (g0 : ratO.le ratR.zero g) (e0 : ratO.le ratR.zero e)
    (h : ratO.le e (ratR.mul τ g)) :
    ratO.le (ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one τ) (ratR.add ratR.one τ)) (ratR.add g e)) (ratR.mul (ratR.mul (ratR.add ratR.one τ) (ratR.add ratR.one τ)) (ratR.add g e)))
      (ratR.mul (ratR.add ratR.one ε) (ratR.mul (ratR.add g (ratR.neg e)) (ratR.add g (ratR.neg e)))) := by
  have t2' : ratO.le ratR.zero (ratR.add ratR.one (ratR.neg τ)) := of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ t1) t0) (by lib_ring)
  have u0 := nn_add ratR ratO _ _ o1 t0
  have s7 : ratO.le ratR.zero (ratR.add (ratR.mul t2 t2) (ratR.add t2 ratR.one)) := nn_add ratR ratO _ _ (TwistGap.sq0 ratR ratO t2) (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ o1 o1) o1)
  -- the left side
  have a1 : ratO.le (ratR.mul (ratR.mul (ratR.add ratR.one τ) (ratR.add ratR.one τ)) (ratR.add g e)) (ratR.mul (ratR.add ratR.one (ratR.mul (ratR.add (ratR.mul t2 t2) (ratR.add t2 ratR.one)) τ)) g) := by
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ u0 u0) (to_sub ratR ratO _ _ h))
      (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ t0 t2') (nn_add ratR ratO _ _ (TwistGap.sq0 ratR ratO t2) t0)) g0)) ?_
    unfold t2
    lib_ring
  have l0 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ u0 u0) (nn_add ratR ratO _ _ g0 e0)
  have b1 := GaugeTwo.sq_le _ _ l0 (ratO.le_trans _ _ _ l0 a1) a1
  -- the right side
  have a2 : ratO.le (ratR.mul (ratR.add ratR.one (ratR.neg τ)) g) (ratR.add g (ratR.neg e)) := of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ h) (by lib_ring)
  have r0 := ratO.mul_nonneg _ _ t2' g0
  have b2 := GaugeTwo.sq_le _ _ r0 (ratO.le_trans _ _ _ r0 a2) a2
  -- the polynomial
  have c : ratO.le (ratR.mul (ratR.add ratR.one (ratR.mul (ratR.add (ratR.mul t2 t2) (ratR.add t2 ratR.one)) τ)) (ratR.add ratR.one (ratR.mul (ratR.add (ratR.mul t2 t2) (ratR.add t2 ratR.one)) τ)))
      (ratR.mul (ratR.add ratR.one ε) (ratR.mul (ratR.add ratR.one (ratR.neg τ)) (ratR.add ratR.one (ratR.neg τ)))) := by
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ s7 s7) (ratO.mul_nonneg _ _ t0 t2')) (ratO.mul_nonneg _ _ (nn_add ratR ratO _ _ o1 ε0) (TwistGap.sq0 ratR ratO τ))) ?_
    refine Eq.symm ?_
    refine Eq.trans (b := ratR.add (ratR.mul τ (ratR.add c65 (ratR.add ε ε))) (ratR.add (ratR.add (ratR.mul (ratR.add ratR.one ε) (ratR.add (ratR.neg (ratR.add τ τ)) (ratR.mul τ τ))) ratR.one)
      (ratR.neg (ratR.mul (ratR.add ratR.one (ratR.mul (ratR.add (ratR.mul t2 t2) (ratR.add t2 ratR.one)) τ)) (ratR.add ratR.one (ratR.mul (ratR.add (ratR.mul t2 t2) (ratR.add t2 ratR.one)) τ)))))) ?_ ?_
    · unfold c65 t8 t2
      lib_ring
    · rw [ht]
      generalize ratR.add ratR.one (ratR.mul (ratR.add (ratR.mul t2 t2) (ratR.add t2 ratR.one)) τ) = y
      lib_ring
  have c' := ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ c) (TwistGap.sq0 ratR ratO g)
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ b1) (ratO.mul_nonneg _ _ (nn_add ratR ratO _ _ o1 ε0) (to_sub ratR ratO _ _ b2))) c') ?_
  generalize ratR.add ratR.one (ratR.mul (ratR.add (ratR.mul t2 t2) (ratR.add t2 ratR.one)) τ) = y
  lib_ring

theorem nup (G q r1 r2 h τ g : Q) (G0 : ratO.le ratR.zero G) (h0 : ratO.le ratR.zero h) (t0 : ratO.le ratR.zero τ) (r0 : ratO.le ratR.zero r2) (hq : ratO.le q (ratR.mul r2 r2)) (hr : ratO.le r2 (ratR.mul (ratR.add ratR.one τ) r1))
    (hg : ratO.le (ratR.mul (ratR.mul r1 h) G) g) :
    ratO.le (ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one τ) h) (ratR.mul (ratR.add ratR.one τ) h)) (ratR.mul (ratR.mul G G) q))
      (ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one τ) (ratR.add ratR.one τ)) g) (ratR.mul (ratR.mul (ratR.add ratR.one τ) (ratR.add ratR.one τ)) g)) := by
  have u0 := nn_add ratR ratO _ _ o1 t0
  generalize ratR.add ratR.one τ = u at u0 hr ⊢
  have a : ratO.le (ratR.mul (ratR.mul u r2) (ratR.mul h G)) (ratR.mul (ratR.mul u u) g) := by
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ u0 (to_sub ratR ratO _ _ hr)) (ratO.mul_nonneg _ _ h0 G0)) (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ u0 u0) (to_sub ratR ratO _ _ hg))) ?_
    lib_ring
  have l0 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ u0 r0) (ratO.mul_nonneg _ _ h0 G0)
  have b := GaugeTwo.sq_le _ _ l0 (ratO.le_trans _ _ _ l0 a) a
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ b) (ratO.mul_nonneg _ _ (TwistGap.sq0 ratR ratO (ratR.mul (ratR.mul u h) G)) (to_sub ratR ratO _ _ hq))) ?_
  lib_ring

theorem nlo (G q r1 r2 h τ g : Q) (G0 : ratO.le ratR.zero G) (h0 : ratO.le ratR.zero h) (t0 : ratO.le ratR.zero τ) (g0 : ratO.le ratR.zero g) (hq : ratO.le (ratR.mul r1 r1) q) (hr : ratO.le r2 (ratR.mul (ratR.add ratR.one τ) r1))
    (hg : ratO.le g (ratR.mul (ratR.mul r2 h) G)) :
    ratO.le (ratR.mul g g) (ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one τ) h) (ratR.mul (ratR.add ratR.one τ) h)) (ratR.mul (ratR.mul G G) q)) := by
  generalize ratR.add ratR.one τ = u at hr ⊢
  have a : ratO.le g (ratR.mul (ratR.mul u r1) (ratR.mul h G)) := by
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ hr) (ratO.mul_nonneg _ _ h0 G0)) (to_sub ratR ratO _ _ hg)) ?_
    lib_ring
  have b := GaugeTwo.sq_le _ _ g0 (ratO.le_trans _ _ _ g0 a) a
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ b) (ratO.mul_nonneg _ _ (TwistGap.sq0 ratR ratO (ratR.mul (ratR.mul u h) G)) (to_sub ratR ratO _ _ hq))) ?_
  lib_ring

/-! ## the number Γ from below -/

section
variable (R : Q) (Rp : Pos ratR ratO R) (i : Q) (i0 : ratO.le ratR.zero i) (hi : ratR.mul i (ratR.mul R R) = ratR.one) (M : Nat)

/-- three quarters -/
def tq : Q := ratR.mul (ratR.add t2 ratR.one) (invQ (ratR.mul t2 t2))

theorem t4p : Pos ratR ratO (ratR.mul t2 t2) := by
  have a : Pos ratR ratO t2 := HomPos.pos_ge _ (of_cert ratR ratO _ _ _ o1 (by
    unfold t2
    lib_ring))
  exact HomPos.pos_mul _ _ a a

theorem tqp : Pos ratR ratO tq := HomPos.pos_mul _ _ (HomPos.pos_ge _ (of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ o1 o1) (by
  unfold t2
  lib_ring))) (SphPos.inv_pos _ t4p)

include Rp i0 hi in
theorem eb_lo (x : Q) (h1 : ratO.le (ratR.neg R) (ratR.add x x)) (h2 : ratO.le (ratR.add x x) R) : ratO.le tq (eb R i x) := by
  have r0 := Rp.1
  have x1 : ratO.le (ratR.neg R) x := by
    refine B3Box.cancelN ratR ratO t2 _ _ (HomPos.pos_ge _ (of_cert ratR ratO _ _ _ o1 (by
      unfold t2
      lib_ring))) (of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ h1) r0) (by
      unfold t2
      lib_ring))
  have x2 : ratO.le x R := by
    refine B3Box.cancelN ratR ratO t2 _ _ (HomPos.pos_ge _ (of_cert ratR ratO _ _ _ o1 (by
      unfold t2
      lib_ring))) (of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ h2) r0) (by
      unfold t2
      lib_ring))
  unfold eb tq
  rw [GauWei.cl_in R x x1 x2, ratR.mul_comm (ratR.add t2 ratR.one)]
  refine dv2 _ _ _ t4p ?_
  refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ i0 (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ h1) (to_sub ratR ratO _ _ h2))) ?_
  refine Eq.symm ?_
  refine Eq.trans (b := ratR.add (ratR.mul i (ratR.mul R R)) (ratR.neg (ratR.mul (ratR.mul t2 t2) (ratR.mul i (ratR.mul x x))))) ?_ ?_
  · unfold t2
    lib_ring
  · rw [hi]
    unfold t2
    lib_ring

/-- the lower bound -/
def cl0 : Q := ratR.mul R (pwR ratR tq (M + 1))

include Rp in
theorem cl0_pos : Pos ratR ratO (cl0 R M) := by
  have p : ∀ n, Pos ratR ratO (pwR ratR tq n) := fun n => by
    induction n with
    | zero => exact HomPos.pos_ge _ (ratO.le_refl _)
    | succ n ih => exact HomPos.pos_mul _ _ ih tqp
  exact HomPos.pos_mul _ _ Rp (p _)

theorem cov (η : Q) (m : Nat) (h : ratR.mul (cN ratR (m + m)) η = R) : pt η (ratR.neg R) 1 (m + (m + m) + m) = R := by
  unfold pt
  rw [SU2CharExp.cN_one, SU2Char.cN_add ratR (m + (m + m)) m, SU2Char.cN_add ratR m (m + m)]
  refine Eq.trans (b := ratR.add (ratR.neg R) (ratR.add (ratR.mul (cN ratR (m + m)) η) (ratR.mul (ratR.add (cN ratR m) (cN ratR m)) η))) ?_ ?_
  · generalize cN ratR (m + m) = a
    generalize cN ratR m = b
    lib_ring
  · rw [← SU2Char.cN_add, h]
    lib_ring

include Rp i0 hi in
theorem gm_lo (η : Q) (η0 : ratO.le ratR.zero η) (m : Nat) (h : ratR.mul (cN ratR (m + m)) η = R) : ratO.le (cl0 R M) (Gm R i M η (m + (m + m) + m)) := by
  have t := BumpIn.sN_in (fun j => ga R i M (pt η (ratR.neg R) 1 j)) (fun j => PivOne.ga_nn R i M _ Rp.1 i0 hi) m (m + m) m
  have g := BumpTail.sN_g (fun j => ga R i M (pt η (ratR.neg R) 1 (m + j))) (pwR ratR tq (M + 1)) (m + m) (fun j hj => by
    refine PivOne.pw_mo _ _ tqp.1 ?_ (M + 1)
    have a : ratO.le (ratR.mul (cN ratR j) η) R := by
      rw [← h]
      refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ (PickTw.cN_mo j (m + m) (Nat.le_of_lt hj))) η0) ?_
      generalize cN ratR (m + m) = u
      generalize cN ratR j = v
      lib_ring
    have b := ratO.mul_nonneg _ _ (c0 j) η0
    have e : ratR.add (pt η (ratR.neg R) 1 (m + j)) (pt η (ratR.neg R) 1 (m + j)) = ratR.add (ratR.neg R) (ratR.add (ratR.mul (cN ratR j) η) (ratR.mul (cN ratR j) η)) := by
      unfold pt
      rw [SU2CharExp.cN_one, SU2Char.cN_add ratR m j]
      refine Eq.trans (b := ratR.add (ratR.add (ratR.neg R) (ratR.neg R)) (ratR.add (ratR.mul (ratR.add (cN ratR m) (cN ratR m)) η) (ratR.add (ratR.mul (cN ratR j) η) (ratR.mul (cN ratR j) η)))) ?_ ?_
      · generalize cN ratR m = u
        generalize cN ratR j = v
        lib_ring
      · rw [← SU2Char.cN_add, h]
        generalize ratR.mul (cN ratR j) η = v
        lib_ring
    refine eb_lo R Rp i i0 hi _ ?_ ?_
    · rw [e]
      refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ b b) ?_
      generalize ratR.mul (cN ratR j) η = v
      lib_ring
    · rw [e]
      refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ a) (to_sub ratR ratO _ _ a)) ?_
      generalize ratR.mul (cN ratR j) η = v
      lib_ring)
  have w := ExpProdTail.mul_le_l ratR ratO η η0 (ratO.le_trans _ _ _ g t)
  unfold cl0 Gm Rs
  refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) (ratO.le_trans _ _ _ w (R2aAbs.leq ratR ratO _ _ ?_))
  · refine Eq.trans (b := ratR.mul (ratR.mul (cN ratR (m + m)) η) (pwR ratR tq (M + 1))) (by rw [h]) ?_
    generalize cN ratR (m + m) = u
    generalize pwR ratR tq (M + 1) = v
    lib_ring
  · rw [SU2CharExp.cN_one, ratR.one_mul]

/-! ## all pivots at once -/

theorem er_le (d : Q) (R0 : ratO.le ratR.zero R) (l0 : ratO.le ratR.zero (Lg R i M)) (d0 : ratO.le ratR.zero d) (d1 : ratO.le d ratR.one) :
    ratO.le ratR.zero (er R i M d) ∧ ratO.le (er R i M d) (ratR.mul (ratR.add (ratR.mul (ratR.add (ratR.add R R) t2) (ratR.mul (Lg R i M) t2)) ratR.one) d) := by
  unfold er
  generalize Lg R i M = l at l0 ⊢
  have a := nn_add ratR ratO _ _ (nn_add ratR ratO _ _ R0 R0) (nn_add ratR ratO _ _ d0 d0)
  have b := ratO.mul_nonneg _ _ l0 (nn_add ratR ratO _ _ d0 d0)
  refine ⟨ratO.mul_nonneg _ _ a b, ?_⟩
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ d1) (to_sub ratR ratO _ _ d1)) b) d0) ?_
  unfold t2
  lib_ring

include Rp i0 hi in
/-- **one step of the grid for all pivots** -/
theorem fit (q0 q1 ε h1 : Q) (p0 : Pos ratR ratO q0) (p1 : ratO.le ratR.zero q1) (pε : Pos ratR ratO ε) (ph : Pos ratR ratO h1) :
    ∃ h X l, Pos ratR ratO h ∧ ratO.le h h1 ∧ ratO.le ratR.zero X ∧ Pos ratR ratO l ∧
      (∀ q, ratO.le q0 q → ratO.le q q1 → ∀ x n, ratO.le (ratR.mul (ratR.mul (Sq i M h q x n) (Sq i M h q x n)) q) (ratR.mul (ratR.add ratR.one ε) l)) ∧
      (∀ q, ratO.le q0 q → ratO.le q q1 → ∀ x n, ratO.le x (ratR.neg X) → ratO.le X (ratR.add x (ratR.mul (cN ratR n) h)) → ratO.le l (ratR.mul (ratR.mul (Sq i M h q x n) (Sq i M h q x n)) q)) := by
  have R0 := Rp.1
  obtain ⟨τ, tp, t1, ht⟩ := tau ε pε
  obtain ⟨n0, hn0⟩ := ar τ ratR.one tp
  obtain ⟨a, ha⟩ := ar q0 (ratR.mul (cN ratR (n0 + 1)) (cN ratR (n0 + 1))) p0
  have Dp : Pos ratR ratO (cN ratR (a + 1)) := cp a
  have l0 := PivOne.lg_nn R R0 i i0 M
  have cc := cl0_pos R Rp M
  have Yp : Pos ratR ratO (ratR.add (ratR.mul (ratR.add (ratR.add R R) t2) (ratR.mul (Lg R i M) t2)) ratR.one) :=
    HomPos.pos_ge _ (of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ R0 R0) (nn_add ratR ratO _ _ o1 o1)) (ratO.mul_nonneg _ _ l0 (nn_add ratR ratO _ _ o1 o1))) (by
      unfold t2
      generalize Lg R i M = l
      lib_ring))
  have erl := fun d => er_le R i M d R0 l0
  generalize ratR.add (ratR.mul (ratR.add (ratR.add R R) t2) (ratR.mul (Lg R i M) t2)) ratR.one = Y at Yp erl
  obtain ⟨d, dp, d1, d2⟩ := SphPos.qmin ratR.one (ratR.mul (invQ Y) (ratR.mul τ (cl0 R M))) (HomPos.pos_ge _ (ratO.le_refl _)) (HomPos.pos_mul _ _ (SphPos.inv_pos _ Yp) (HomPos.pos_mul _ _ tp cc))
  have Bp : ratO.le ratR.zero (ratR.add (ratR.mul (cN ratR (a + 1)) (ratR.add q1 ratR.one)) ratR.one) := nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ Dp.1 (nn_add ratR ratO _ _ p1 o1)) o1
  obtain ⟨m1, hm1⟩ := ar d (ratR.mul (ratR.add (ratR.mul (cN ratR (a + 1)) (ratR.add q1 ratR.one)) ratR.one) R) dp
  obtain ⟨m2, hm2⟩ := ar h1 (ratR.mul (cN ratR (a + 1)) R) ph
  obtain ⟨m, lm1, lm2, mp⟩ : ∃ m, m1 ≤ m + m ∧ m2 ≤ m + m ∧ Pos ratR ratO (cN ratR (m + m)) :=
    ⟨m1 + m2 + 1, Nat.le_trans (Nat.le_trans (Nat.le_add_right m1 m2) (Nat.le_succ _)) (Nat.le_add_right _ _), Nat.le_trans (Nat.le_trans (Nat.le_add_left m2 m1) (Nat.le_succ _)) (Nat.le_add_right _ _), cp _⟩
  have iq : ratR.mul (cN ratR (m + m)) (invQ (cN ratR (m + m))) = ratR.one := mul_invQ _ mp.2
  obtain ⟨η, ηp, hη⟩ : ∃ η, Pos ratR ratO η ∧ ratR.mul (cN ratR (m + m)) η = R := ⟨ratR.mul (invQ (cN ratR (m + m))) R, HomPos.pos_mul _ _ (SphPos.inv_pos _ mp) Rp, by
    generalize invQ (cN ratR (m + m)) = v at iq ⊢
    refine Eq.trans (b := ratR.mul (ratR.mul (cN ratR (m + m)) v) R) (by
      generalize cN ratR (m + m) = u
      lib_ring) ?_
    rw [iq, ratR.one_mul]⟩
  -- a number times η
  have small : ∀ z y : Q, ∀ k : Nat, k ≤ m + m → ratO.le ratR.zero y → ratO.le (ratR.mul z R) (ratR.mul (cN ratR k) y) → ratO.le (ratR.mul z η) y := fun z y k hk y0 hz => by
    refine B3Box.cancelN ratR ratO _ _ _ mp ?_
    refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) (ratO.le_trans _ _ _ hz ?_)
    · rw [← hη]
      generalize cN ratR (m + m) = u
      lib_ring
    · refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ (PickTw.cN_mo k (m + m) hk)) y0) ?_
      generalize cN ratR (m + m) = u
      generalize cN ratR k = v
      lib_ring
  have sB := small _ d m1 lm1 dp.1 hm1
  have sh := small _ h1 m2 lm2 ph.1 hm2
  have hK : ratO.le R (pt η (ratR.neg R) 1 (m + (m + m) + m)) := R2aAbs.leq ratR ratO _ _ (cov R η m hη).symm
  have gl := gm_lo R Rp i i0 hi M η ηp.1 m hη
  obtain ⟨e0, e1⟩ := erl d dp.1 d1
  have hup := PivOne.up R R0 i i0 hi M η ηp d (m + (m + m) + m) hK
  have hlo := PivOne.lo R R0 i i0 hi M η ηp d (m + (m + m) + m) hK
  generalize er R i M d = e at e0 e1 hup hlo
  generalize Gm R i M η (m + (m + m) + m) = g at gl hup hlo
  have g0 := ratO.le_trans _ _ _ cc.1 gl
  have e2 : ratO.le e (ratR.mul τ g) := by
    have x1 := ExpProdTail.mul_le_l ratR ratO Y Yp.1 d2
    have yq : ratR.mul Y (invQ Y) = ratR.one := mul_invQ _ Yp.2
    have x2 : ratR.mul Y (ratR.mul (invQ Y) (ratR.mul τ (cl0 R M))) = ratR.mul τ (cl0 R M) := by
      generalize invQ Y = v at yq ⊢
      generalize cl0 R M = c
      refine Eq.trans (b := ratR.mul (ratR.mul Y v) (ratR.mul τ c)) (by lib_ring) ?_
      rw [yq, ratR.one_mul]
    rw [x2] at x1
    exact ratO.le_trans _ _ _ e1 (ratO.le_trans _ _ _ x1 (ExpProdTail.mul_le_l ratR ratO τ tp.1 gl))
  have K := key τ ε g e tp.1 t1 ht pε.1 g0 e0 e2
  have ge0 : ratO.le ratR.zero (ratR.add g (ratR.neg e)) := by
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ e2) (ratO.mul_nonneg _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ t1) tp.1) g0)) ?_
    lib_ring
  have gep : Pos ratR ratO (ratR.add g (ratR.neg e)) := by
    have z : Pos ratR ratO (ratR.mul τ (cl0 R M)) := HomPos.pos_mul _ _ tp cc
    have y : ratO.le (ratR.mul τ (cl0 R M)) (ratR.add g (ratR.neg e)) := by
      refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ e2) (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ t1) g0)) (ratO.mul_nonneg _ _ tp.1 (to_sub ratR ratO _ _ gl))) ?_
      generalize cl0 R M = c
      lib_ring
    exact ⟨ge0, fun q => z.2 (ratO.le_antisymm _ _ (q ▸ y) z.1)⟩
  -- the step
  have hp : Pos ratR ratO (ratR.mul (cN ratR (a + 1)) η) := HomPos.pos_mul _ _ Dp ηp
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
  refine ⟨ratR.mul (cN ratR (a + 1)) η, cN ratR (N + 1), ratR.mul (invQ (ratR.mul (ratR.mul (ratR.add ratR.one τ) (ratR.mul (cN ratR (a + 1)) η)) (ratR.mul (ratR.add ratR.one τ) (ratR.mul (cN ratR (a + 1)) η)))) (ratR.mul (ratR.add g (ratR.neg e)) (ratR.add g (ratR.neg e))),
    hp, sh, c0 _, HomPos.pos_mul _ _ (SphPos.inv_pos _ sp) (HomPos.pos_mul _ _ gep gep), ?_, ?_⟩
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
end

end PivFit
#print axioms PivFit.o1
#print axioms PivFit.dv1
#print axioms PivFit.dv2
#print axioms PivFit.rt
#print axioms PivFit.rtx
#print axioms PivFit.c65_nn
#print axioms PivFit.tau
#print axioms PivFit.key
#print axioms PivFit.nup
#print axioms PivFit.nlo
#print axioms PivFit.t4p
#print axioms PivFit.tqp
#print axioms PivFit.eb_lo
#print axioms PivFit.cl0_pos
#print axioms PivFit.cov
#print axioms PivFit.gm_lo
#print axioms PivFit.er_le
#print axioms PivFit.fit
