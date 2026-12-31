/-
  ym/CellFit — T45, CL1-b3 (Band0, region of BandP, step 47m-15bn): the grid sum of a box against the grid sum of the doubled box, without a constant for each link.
  D and D' are the pivots of two forms in b and b' variables with b' + 2 = 2 b and m² ∏ p' ≤ L² (∏ p)², as for the box and the doubled box in ym/GaugeBox.
    ch       one number for each of finitely many indices
    pw3      ((1 + ε) l)^(2 b) ≤ (2 l)² l^(b')  for (2^(b' + 2) − 1) ε ≤ 1
    cell     **there are a step h, as small as wanted, and a length X such that for every grid c + k h, k < N, which covers [−X, X]
                 m P² ≤ 2 N² q₁ L R**,
             P the sum of the Gaussian weight of D over the grid in b variables, for any shifts, and R that of D' in b' variables, if the grid covers the support of each
             variable for all values of the later ones with a positive weight; q₁ is a bound of the pivots
  N² is the number of the points of two variables: the doubled box has two variables less than two boxes.  So the constants of the other variables cancel.
  The action of the lattice is not treated here; BandP, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.PivGrid

namespace CellFit

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open SU2Char (cN)
open YMChain (Pos)
open BoxPiv (pick pick_t pick_f)
open PivAdd (PD pd ok)
open CellDbl (pvs pvs_pos pvs_pr)
open RiemGrid (c0)
open PivOne (Sq gq gq_nn)
open PivGau (Vn JJ pr pc pr_nn)
open PivGrid (J1 Wi s2 fit2 wi_nn)
open PivFit (o1)

theorem ch (Pr : Nat → Q → Prop) : ∀ n, (∀ k, k < n → ∃ g, ratO.le ratR.zero g ∧ Pr k g) → ∃ f : Nat → Q, (∀ k, ratO.le ratR.zero (f k)) ∧ ∀ k, k < n → Pr k (f k)
  | 0, _ => ⟨fun _ => ratR.zero, fun _ => ratO.le_refl _, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | n + 1, H => by
    obtain ⟨f, f0, f1⟩ := ch Pr n (fun k hk => H k (Nat.lt_succ_of_lt hk))
    obtain ⟨g, g0, g1⟩ := H n (Nat.lt_succ_self n)
    refine ⟨fun k => pick g (f k) (Nat.decEq k n), fun k => ?_, fun k hk => ?_⟩
    · show ratO.le ratR.zero (pick g (f k) (Nat.decEq k n))
      cases Nat.decEq k n with
      | isTrue _ => exact g0
      | isFalse _ => exact f0 k
    · show Pr k (pick g (f k) (Nat.decEq k n))
      cases Nat.decEq k n with
      | isTrue e =>
        subst e
        exact g1
      | isFalse e => exact f1 k (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) e)

/-! ## powers -/

theorem pc_ml (x y : Q) : ∀ n, pc (ratR.mul x y) n = ratR.mul (pc x n) (pc y n)
  | 0 => (ratR.one_mul ratR.one).symm
  | n + 1 => by
    show ratR.mul (ratR.mul x y) (pc (ratR.mul x y) n) = ratR.mul (ratR.mul x (pc x n)) (ratR.mul y (pc y n))
    rw [pc_ml x y n]
    generalize pc x n = a
    generalize pc y n = b
    lib_ring

theorem pc_ad (x : Q) (a : Nat) : ∀ n, pc x (a + n) = ratR.mul (pc x a) (pc x n)
  | 0 => by
    show pc x a = ratR.mul (pc x a) ratR.one
    generalize pc x a = u
    lib_ring
  | n + 1 => by
    show ratR.mul x (pc x (a + n)) = ratR.mul (pc x a) (ratR.mul x (pc x n))
    rw [pc_ad x a n]
    generalize pc x a = u
    generalize pc x n = v
    lib_ring

theorem pw3 (l ε : Q) (l0 : ratO.le ratR.zero l) (ε0 : ratO.le ratR.zero ε) (ε1 : ratO.le ε ratR.one) (b b2 : Nat) (e : b2 + 2 = b + b) (h : ratO.le (ratR.mul (ScalRat.cc (b2 + 2)) ε) ratR.one) :
    ratO.le (ratR.mul (pc (ratR.mul (ratR.add ratR.one ε) l) b) (pc (ratR.mul (ratR.add ratR.one ε) l) b)) (ratR.mul (ratR.mul (ratR.add l l) (ratR.add l l)) (pc l b2)) := by
  rw [← pc_ad, ← e, pc_ml]
  have a := ScalRat.pc_le ε ε0 ε1 (b2 + 2)
  have q : ratO.le ratR.zero (pc l b2) := pr_nn _ (fun _ => l0) b2
  have s : pc l (b2 + 2) = ratR.mul l (ratR.mul l (pc l b2)) := rfl
  rw [s]
  generalize pc (ratR.add ratR.one ε) (b2 + 2) = z at a ⊢
  generalize ratR.mul (ScalRat.cc (b2 + 2)) ε = y at a h
  generalize pc l b2 = w at q ⊢
  have r := ratO.mul_nonneg _ _ l0 (ratO.mul_nonneg _ _ l0 q)
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ a) r) (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ h) r)) (nn_add ratR ratO _ _ r r)) ?_
  lib_ring

/-! ## the sums -/

section
variable (R : Q) (Rp : Pos ratR ratO R) (i : Q) (i0 : ratO.le ratR.zero i) (hi : ratR.mul i (ratR.mul R R) = ratR.one) (M : Nat)

include i0 in
theorem gq_1 (q x : Q) (q0 : ratO.le ratR.zero q) : ratO.le (gq i M q x) ratR.one := by
  have a : ratO.le (ratR.add ratR.one (ratR.neg (ratR.mul i (ratR.mul q (ratR.mul x x))))) ratR.one := of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ i0 (ratO.mul_nonneg _ _ q0 (TwistGap.sq0 ratR ratO x))) (by lib_ring)
  have b := PivOne.ps_mo _ _ a
  rw [GauWei.ps_1 ratR.one o1] at b
  have t := PivOne.pw_mo _ _ (GauWei.ps_nn _) b (M + 1)
  rw [GauWei.pw1] at t
  exact t

include i0 in
/-- at most the number of the points -/
theorem sq_N (h q x : Q) (q0 : ratO.le ratR.zero q) (N : Nat) : ratO.le (Sq i M h q x N) (cN ratR N) :=
  ratO.le_trans _ _ _ (BumpTail.sN_e _ ratR.one N (fun k _ => gq_1 i i0 M q _ q0)) (R2aAbs.leq ratR ratO _ _ (by
    generalize cN ratR N = u
    lib_ring))

include Rp i0 hi in
/-- **the two boxes** -/
theorem cell (b b2 : Nat) (e : b2 + 2 = b + b) (D : PD b) (D2 : PD b2) (hD : ok b D) (hD2 : ok b2 D2) (q0 q1 : Q) (p0 : Pos ratR ratO q0) (p1 : ratO.le q0 q1)
    (B1 : ∀ k, k < b → ratO.le q0 (pvs b D k) ∧ ratO.le (pvs b D k) q1) (B2 : ∀ k, k < b2 → ratO.le q0 (pvs b2 D2 k) ∧ ratO.le (pvs b2 D2 k) q1)
    (m L : Q) (L0 : ratO.le ratR.zero L) (h4 : ratO.le (ratR.mul (ratR.mul m m) (pd b2 D2)) (ratR.mul (ratR.mul L L) (ratR.mul (pd b D) (pd b D)))) (h1 : Q) (ph : Pos ratR ratO h1) :
    ∃ h X, Pos ratR ratO h ∧ ratO.le h h1 ∧ ratO.le ratR.zero X ∧ ∀ (c : Q) (N : Nat), ratO.le c (ratR.neg X) → ratO.le X (ratR.add c (ratR.mul (cN ratR N) h)) →
      ∀ (a a2 : (n : Nat) → Vn Nat n → Q),
        (∀ k, k < b2 → ∀ r : Vn Nat k, Wi i M h c (pvs b2 D2) a2 k r = ratR.zero ∨ (ratO.le (ratR.add (a2 k r) c) (ratR.neg X) ∧ ratO.le X (ratR.add (ratR.add (a2 k r) c) (ratR.mul (cN ratR N) h)))) →
        ratO.le (ratR.mul m (ratR.mul (JJ (J1 N) b (Wi i M h c (pvs b D) a b)) (JJ (J1 N) b (Wi i M h c (pvs b D) a b))))
          (ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (ratR.mul (cN ratR N) (cN ratR N)) q1)) L) (JJ (J1 N) b2 (Wi i M h c (pvs b2 D2) a2 b2))) := by
  have cp : Pos ratR ratO (ratR.add ratR.one (ScalRat.cc (b2 + 2))) := HomPos.pos_ge _ (of_cert ratR ratO _ _ _ (ScalRat.cc_nn (b2 + 2)) (by
    generalize ScalRat.cc (b2 + 2) = u
    lib_ring))
  obtain ⟨ε, εp, ε1, ε2⟩ := SphPos.qmin ratR.one (invQ (ratR.add ratR.one (ScalRat.cc (b2 + 2)))) (HomPos.pos_ge _ (ratO.le_refl _)) (SphPos.inv_pos _ cp)
  have ε3 : ratO.le (ratR.mul (ScalRat.cc (b2 + 2)) ε) ratR.one := by
    have q : ratR.mul (ratR.add ratR.one (ScalRat.cc (b2 + 2))) (invQ (ratR.add ratR.one (ScalRat.cc (b2 + 2)))) = ratR.one := mul_invQ _ cp.2
    have t := ExpProdTail.mul_le_l ratR ratO _ cp.1 ε2
    rw [q] at t
    refine ratO.le_trans _ _ _ (of_cert ratR ratO _ _ _ εp.1 ?_) t
    generalize ScalRat.cc (b2 + 2) = u
    lib_ring
  obtain ⟨h, X, l, a1, a2', a3, a4, a5, a6⟩ := fit2 R Rp i i0 hi M q0 q1 ε h1 p0 (ratO.le_trans _ _ _ p0.1 p1) εp ph
  refine ⟨h, X, a1, a2', a3, ?_⟩
  intro c N c1 c2 a a2 C
  obtain ⟨u, u0, u1⟩ := ch (fun k g => (∀ x n, ratO.le (Sq i M h (pvs b D k) x n) g) ∧ ratO.le (ratR.mul (ratR.mul g g) (pvs b D k)) (ratR.mul (ratR.add ratR.one ε) l)) b (fun k hk => a5 _ (B1 k hk).1 (B1 k hk).2)
  obtain ⟨v, v0, v1⟩ := ch (fun k g => (∀ x n, ratO.le x (ratR.neg X) → ratO.le X (ratR.add x (ratR.mul (cN ratR n) h)) → ratO.le g (Sq i M h (pvs b2 D2 k) x n)) ∧ ratO.le l (ratR.mul (ratR.mul g g) (pvs b2 D2 k))) b2
    (fun k hk => a6 _ (B2 k hk).1 (B2 k hk).2)
  have U := PivGrid.up i M h c N (pvs b D) a u u0 b (fun k hk => (u1 k hk).1)
  have V := PivGrid.dn i M h c N (pvs b2 D2) a2 v v0 X b2 (fun k hk => (v1 k hk).1) C
  have P0 : ratO.le ratR.zero (JJ (J1 N) b (Wi i M h c (pvs b D) a b)) := by
    have z := PivGau.jj_mo (J1 N) (PivGrid.mo N) b (fun r => ratR.mul ratR.zero (Wi i M h c (pvs b D) a b r)) (Wi i M h c (pvs b D) a b) (fun r => by
      show ratO.le (ratR.mul ratR.zero (Wi i M h c (pvs b D) a b r)) (Wi i M h c (pvs b D) a b r)
      refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) (wi_nn i M h c (pvs b D) a b r)
      generalize Wi i M h c (pvs b D) a b r = w
      lib_ring)
    rw [PivGau.jj_sc (J1 N) (PivGrid.mo N) (PivGrid.sc N)] at z
    refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) z
    generalize JJ (J1 N) b (Wi i M h c (pvs b D) a b) = w
    lib_ring
  have R0 := ratO.le_trans _ _ _ (pr_nn v v0 b2) V
  have pD := fun k => (pvs_pos b D hD k).1
  have pD2 := fun k => (pvs_pos b2 D2 hD2 k).1
  have e1 : ratO.le ratR.zero (ratR.mul (ratR.add ratR.one ε) l) := ratO.mul_nonneg _ _ (nn_add ratR ratO _ _ o1 εp.1) a4.1
  have s1 := PivGrid.sup u (pvs b D) pD _ e1 b (fun k hk => (u1 k hk).2)
  have s2' := PivGrid.sdn v (pvs b2 D2) pD2 l a4.1 b2 (fun k hk => (v1 k hk).2)
  unfold s2 at s1 s2'
  rw [pvs_pr] at s1 s2'
  have dp := GaugeLow.pd_pos b D hD
  have dp2 := GaugeLow.pd_pos b2 D2 hD2
  have t1 := ratO.le_trans _ _ _ (ExpProdTail.mul_le_l ratR ratO _ dp.1 (GaugeTwo.sq_le _ _ P0 (pr_nn u u0 b) U)) (R2aAbs.leq ratR ratO _ _ (ratR.mul_comm _ _))
  have t2 := ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (ratR.mul_comm _ _)) (ExpProdTail.mul_le_l ratR ratO _ dp2.1 (GaugeTwo.sq_le _ _ (pr_nn v v0 b2) R0 V))
  rw [ratR.mul_comm (pd b D)] at t1
  rw [ratR.mul_comm (pd b2 D2)] at t2
  have F := CellDbl.nums _ _ _ _ _ _ (ratR.add l l) m L dp R0 (nn_add ratR ratO _ _ a4.1 a4.1) L0 (ratO.le_trans _ _ _ t1 s1) (ratO.le_trans _ _ _ s2' t2) (pw3 l ε a4.1 εp.1 ε1 b b2 e ε3) h4
  have lN : ratO.le l (ratR.mul (ratR.mul (cN ratR N) (cN ratR N)) q1) := by
    obtain ⟨w, w0, w1, w2⟩ := a6 q0 (ratO.le_refl _) p1
    have w3 := ratO.le_trans _ _ _ (w1 c N c1 c2) (sq_N i i0 M h q0 c p0.1 N)
    have w4 := GaugeTwo.sq_le _ _ w0 (c0 N) w3
    refine ratO.le_trans _ _ _ w2 (PlaqMove.mul_sq ratR ratO _ _ _ _ (TwistGap.sq0 ratR ratO w) (ratO.le_trans _ _ _ p0.1 p1) w4 p1)
  refine ratO.le_trans _ _ _ F ?_
  generalize JJ (J1 N) b2 (Wi i M h c (pvs b2 D2) a2 b2) = r at R0 ⊢
  generalize ratR.mul (ratR.mul (cN ratR N) (cN ratR N)) q1 = y at lN ⊢
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ lN) L0) R0) (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ lN) L0) R0)) ?_
  lib_ring
end

end CellFit
#print axioms CellFit.ch
#print axioms CellFit.pc_ml
#print axioms CellFit.pc_ad
#print axioms CellFit.pw3
#print axioms CellFit.gq_1
#print axioms CellFit.sq_N
#print axioms CellFit.cell
