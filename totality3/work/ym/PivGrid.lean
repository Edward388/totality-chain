/-
  ym/PivGrid — T45, CL1-b3 (Band0, region of BandP, step 47m-15bm): the grid sum of a Gaussian weight in n variables by its pivots.
  The form is Σ p_i (x_i + a_i(later variables))².  Every variable runs over the grid c + k h, k < N, and the weight is the product of (1 − i p_i ( )²)₊^(M+1).
    root     a rational number g with y ≤ g² ≤ (1 + ε) y
    fit2     ym/PivFit with one number for each pivot: S(q) ≤ u for every shift, u² q ≤ (1 + ε) l, and S(q) ≥ v on covering grids, v² q ≥ l
    up dn    **the sum over n variables is at most ∏ u_i, and at least ∏ v_i if the grid covers the support for all later variables of positive weight**
    sup sdn  (∏ u_i)² ∏ p_i ≤ hi^n and (∏ v_i)² ∏ p_i ≥ lo^n
  So the square of the sum times the product of the pivots is l^n up to (1 + ε)^n.  The action of the lattice is not treated here; BandP, Band0 and T45 stay open.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.PivFit

namespace PivGrid

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open SU2Char (cN)
open YMChain (Pos)
open BlockSum (sN)
open RiemGrid (c0)
open PivOne (Sq ar gq gq_nn)
open PivGau (Vn JJ pr pc pr_nn jj_mo jj_sc)
open RateInv (cp)
open PivFit (o1 t2 rtx fit)

/-! ## a square root -/

theorem root (y ε : Q) (hy : Pos ratR ratO y) (hε : Pos ratR ratO ε) : ∃ g, ratO.le ratR.zero g ∧ ratO.le y (ratR.mul g g) ∧ ratO.le (ratR.mul g g) (ratR.mul (ratR.add ratR.one ε) y) := by
  have p3 : Pos ratR ratO (ratR.add t2 ratR.one) := HomPos.pos_ge _ (of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ o1 o1) (by
    unfold t2
    lib_ring))
  obtain ⟨τ, tp, t1, t3⟩ := SphPos.qmin ratR.one (ratR.mul (invQ (ratR.add t2 ratR.one)) ε) (HomPos.pos_ge _ (ratO.le_refl _)) (HomPos.pos_mul _ _ (SphPos.inv_pos _ p3) hε)
  have t4 : ratO.le (ratR.mul (ratR.add t2 ratR.one) τ) ε := by
    have a := ExpProdTail.mul_le_l ratR ratO _ p3.1 t3
    have q : ratR.mul (ratR.add t2 ratR.one) (invQ (ratR.add t2 ratR.one)) = ratR.one := mul_invQ _ p3.2
    rw [← ratR.mul_assoc, q, ratR.one_mul] at a
    exact a
  obtain ⟨n0, hn0⟩ := ar τ ratR.one tp
  obtain ⟨a, ha⟩ := ar y (ratR.mul (cN ratR (n0 + 1)) (cN ratR (n0 + 1))) hy
  have Dp : Pos ratR ratO (cN ratR (a + 1)) := cp a
  have D1 : ratO.le ratR.one (cN ratR (a + 1)) := of_cert ratR ratO _ _ _ (c0 a) (by
    show ratR.add (ratR.add ratR.one (cN ratR a)) (ratR.neg ratR.one) = cN ratR a
    generalize cN ratR a = u
    lib_ring)
  have s : ratO.le (ratR.mul (cN ratR (n0 + 1)) (cN ratR (n0 + 1))) (ratR.mul (ratR.mul (cN ratR (a + 1)) (cN ratR (a + 1))) y) := by
    refine ratO.le_trans _ _ _ ha (of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ (PickTw.cN_mo a (a + 1) (Nat.le_succ a))) hy.1)
      (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ Dp.1 (to_sub ratR ratO _ _ D1)) hy.1)) ?_)
    generalize cN ratR (a + 1) = u
    generalize cN ratR a = v
    lib_ring
  obtain ⟨p, np, p2, p3⟩ := rtx _ (n0 + 1) s
  have uq : ratR.mul (cN ratR (a + 1)) (invQ (cN ratR (a + 1))) = ratR.one := mul_invQ _ Dp.2
  have up' := SphPos.inv_pos _ Dp
  have b : ratO.le ratR.one (ratR.mul (cN ratR p) τ) := by
    refine ratO.le_trans _ _ _ hn0 (of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ (PickTw.cN_mo n0 p (Nat.le_trans (Nat.le_succ n0) np))) tp.1) ?_)
    generalize cN ratR p = u
    generalize cN ratR n0 = v
    lib_ring
  have pp := c0 p
  have e1 : cN ratR (p + 1) = ratR.add ratR.one (cN ratR p) := rfl
  rw [e1] at p3
  generalize invQ (cN ratR (a + 1)) = v at uq up'
  generalize cN ratR (a + 1) = u at uq p2 p3
  generalize cN ratR p = w at b pp p2 p3
  refine ⟨ratR.mul (ratR.add ratR.one w) v, ratO.mul_nonneg _ _ (nn_add ratR ratO _ _ o1 pp) up'.1, ?_, ?_⟩
  · refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (TwistGap.sq0 ratR ratO v) (to_sub ratR ratO _ _ p3)) ?_
    refine Eq.symm (Eq.trans (b := ratR.add (ratR.mul (ratR.mul (ratR.add ratR.one w) v) (ratR.mul (ratR.add ratR.one w) v)) (ratR.neg (ratR.mul (ratR.mul (ratR.mul u v) (ratR.mul u v)) y))) (by lib_ring) ?_)
    rw [uq]
    lib_ring
  · have k1 : ratO.le (ratR.add ratR.one w) (ratR.mul (ratR.add ratR.one τ) w) := of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ b) (by lib_ring)
    have k0 := nn_add ratR ratO _ _ o1 pp
    have k2 := GaugeTwo.sq_le _ _ k0 (ratO.le_trans _ _ _ k0 k1) k1
    have k3 : ratO.le (ratR.mul (ratR.add ratR.one τ) (ratR.add ratR.one τ)) (ratR.add ratR.one ε) := by
      refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ t4) (ratO.mul_nonneg _ _ tp.1 (to_sub ratR ratO _ _ t1))) ?_
      unfold t2
      lib_ring
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ (TwistGap.sq0 ratR ratO v) (to_sub ratR ratO _ _ k2))
      (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (TwistGap.sq0 ratR ratO v) (TwistGap.sq0 ratR ratO (ratR.add ratR.one τ))) (to_sub ratR ratO _ _ p2))) (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ k3) hy.1)) ?_
    refine Eq.symm (Eq.trans (b := ratR.add (ratR.add (ratR.mul (ratR.add ratR.one ε) y) (ratR.neg (ratR.mul (ratR.mul (ratR.add ratR.one τ) (ratR.add ratR.one τ)) y)))
      (ratR.add (ratR.neg (ratR.mul (ratR.mul (ratR.add ratR.one w) v) (ratR.mul (ratR.add ratR.one w) v))) (ratR.mul (ratR.mul (ratR.add ratR.one τ) (ratR.add ratR.one τ)) (ratR.mul (ratR.mul (ratR.mul u v) (ratR.mul u v)) y)))) (by lib_ring) ?_)
    rw [uq]
    lib_ring

section
variable (R : Q) (Rp : Pos ratR ratO R) (i : Q) (i0 : ratO.le ratR.zero i) (hi : ratR.mul i (ratR.mul R R) = ratR.one) (M : Nat)

include Rp i0 hi in
/-- **one number for each pivot** -/
theorem fit2 (q0 q1 ε h1 : Q) (p0 : Pos ratR ratO q0) (p1 : ratO.le ratR.zero q1) (pε : Pos ratR ratO ε) (ph : Pos ratR ratO h1) :
    ∃ h X l, Pos ratR ratO h ∧ ratO.le h h1 ∧ ratO.le ratR.zero X ∧ Pos ratR ratO l ∧
      (∀ q, ratO.le q0 q → ratO.le q q1 → ∃ u, ratO.le ratR.zero u ∧ (∀ x n, ratO.le (Sq i M h q x n) u) ∧ ratO.le (ratR.mul (ratR.mul u u) q) (ratR.mul (ratR.add ratR.one ε) l)) ∧
      (∀ q, ratO.le q0 q → ratO.le q q1 → ∃ v, ratO.le ratR.zero v ∧ (∀ x n, ratO.le x (ratR.neg X) → ratO.le X (ratR.add x (ratR.mul (cN ratR n) h)) → ratO.le v (Sq i M h q x n)) ∧ ratO.le l (ratR.mul (ratR.mul v v) q)) := by
  -- δ with (1 + δ)³ ≤ 1 + ε
  obtain ⟨δ, dp, d1, d2⟩ : ∃ δ, Pos ratR ratO δ ∧ ratO.le δ ratR.one ∧ ratO.le (ratR.mul (ratR.mul (ratR.add ratR.one δ) (ratR.add ratR.one δ)) (ratR.add ratR.one δ)) (ratR.add ratR.one ε) := by
    have p7 : Pos ratR ratO (ratR.add (ratR.mul t2 t2) (ratR.add t2 ratR.one)) := HomPos.pos_ge _ (of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (TwistGap.sq0 ratR ratO t2) (nn_add ratR ratO _ _ o1 o1)) (by
      unfold t2
      lib_ring))
    obtain ⟨δ, dp, d1, d3⟩ := SphPos.qmin ratR.one (ratR.mul (invQ (ratR.add (ratR.mul t2 t2) (ratR.add t2 ratR.one))) ε) (HomPos.pos_ge _ (ratO.le_refl _)) (HomPos.pos_mul _ _ (SphPos.inv_pos _ p7) pε)
    have d4 : ratO.le (ratR.mul (ratR.add (ratR.mul t2 t2) (ratR.add t2 ratR.one)) δ) ε := by
      have a := ExpProdTail.mul_le_l ratR ratO _ p7.1 d3
      have q : ratR.mul (ratR.add (ratR.mul t2 t2) (ratR.add t2 ratR.one)) (invQ (ratR.add (ratR.mul t2 t2) (ratR.add t2 ratR.one))) = ratR.one := mul_invQ _ p7.2
      rw [← ratR.mul_assoc, q, ratR.one_mul] at a
      exact a
    refine ⟨δ, dp, d1, of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ d4) (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ dp.1 (to_sub ratR ratO _ _ d1)) (nn_add ratR ratO _ _ (TwistGap.sq0 ratR ratO t2) dp.1))) ?_⟩
    unfold t2
    lib_ring
  have ud : Pos ratR ratO (ratR.add ratR.one δ) := HomPos.pos_ge _ (of_cert ratR ratO _ _ _ dp.1 (by lib_ring))
  obtain ⟨h, X, l, a1, a2, a3, a4, a5, a6⟩ := fit R Rp i i0 hi M q0 q1 δ h1 p0 p1 dp ph
  have uq : ratR.mul (ratR.add ratR.one δ) (invQ (ratR.add ratR.one δ)) = ratR.one := mul_invQ _ ud.2
  have ui := SphPos.inv_pos _ ud
  generalize invQ (ratR.add ratR.one δ) = w at uq ui
  refine ⟨h, X, ratR.mul w l, a1, a2, a3, HomPos.pos_mul _ _ ui a4, ?_, ?_⟩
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
end

/-! ## n variables -/

section
variable (i : Q) (M : Nat) (h c : Q) (N : Nat) (p : Nat → Q) (a : (n : Nat) → Vn Nat n → Q)

/-- the sum over one variable -/
def J1 (f : Nat → Q) : Q := sN ratR f N

theorem mo (f g : Nat → Q) (k : ∀ x, ratO.le (f x) (g x)) : ratO.le (J1 N f) (J1 N g) := GridCmp.sN_mo ratR ratO f g N (fun x _ => k x)

theorem sc (d : Q) (f : Nat → Q) : J1 N (fun x => ratR.mul d (f x)) = ratR.mul d (J1 N f) := GridCmp.sN_c ratR d f N

/-- the weight of n variables -/
def Wi : (n : Nat) → Vn Nat n → Q
  | 0, _ => ratR.one
  | n + 1, z => ratR.mul (Wi n z.2) (gq i M (p n) (ratR.add (ratR.add (a n z.2) c) (ratR.mul (cN ratR z.1) h)))

theorem wi_nn : ∀ (n : Nat) (z : Vn Nat n), ratO.le ratR.zero (Wi i M h c p a n z)
  | 0, _ => o1
  | n + 1, z => ratO.mul_nonneg _ _ (wi_nn n z.2) (gq_nn i M _ _)

/-- the sum over the first variable -/
theorem in1 (n : Nat) (r : Vn Nat n) : J1 N (fun x => Wi i M h c p a (n + 1) (x, r)) = ratR.mul (Wi i M h c p a n r) (Sq i M h (p n) (ratR.add (a n r) c) N) :=
  sc N (Wi i M h c p a n r) (fun x => gq i M (p n) (ratR.add (ratR.add (a n r) c) (ratR.mul (cN ratR x) h)))

/-- **from above** -/
theorem up (u : Nat → Q) (u0 : ∀ k, ratO.le ratR.zero (u k)) : ∀ n, (∀ k, k < n → ∀ x m, ratO.le (Sq i M h (p k) x m) (u k)) → ratO.le (JJ (J1 N) n (Wi i M h c p a n)) (pr u n)
  | 0, _ => ratO.le_refl _
  | n + 1, H => by
    have t := jj_mo (J1 N) (mo N) n (fun r => J1 N (fun x => Wi i M h c p a (n + 1) (x, r))) (fun r => ratR.mul (u n) (Wi i M h c p a n r)) (fun r => by
      show ratO.le (J1 N (fun x => Wi i M h c p a (n + 1) (x, r))) (ratR.mul (u n) (Wi i M h c p a n r))
      rw [in1, ratR.mul_comm (u n)]
      exact ExpProdTail.mul_le_l ratR ratO _ (wi_nn i M h c p a n r) (H n (Nat.lt_succ_self n) _ N))
    rw [jj_sc (J1 N) (mo N) (sc N)] at t
    exact ratO.le_trans _ _ _ t (ExpProdTail.mul_le_l ratR ratO _ (u0 n) (up u u0 n (fun k hk => H k (Nat.lt_succ_of_lt hk))))

/-- **from below** -/
theorem dn (v : Nat → Q) (v0 : ∀ k, ratO.le ratR.zero (v k)) (X : Q) : ∀ n,
    (∀ k, k < n → ∀ x m, ratO.le x (ratR.neg X) → ratO.le X (ratR.add x (ratR.mul (cN ratR m) h)) → ratO.le (v k) (Sq i M h (p k) x m)) →
    (∀ k, k < n → ∀ r : Vn Nat k, Wi i M h c p a k r = ratR.zero ∨ (ratO.le (ratR.add (a k r) c) (ratR.neg X) ∧ ratO.le X (ratR.add (ratR.add (a k r) c) (ratR.mul (cN ratR N) h)))) →
    ratO.le (pr v n) (JJ (J1 N) n (Wi i M h c p a n))
  | 0, _, _ => ratO.le_refl _
  | n + 1, H, C => by
    have t := jj_mo (J1 N) (mo N) n (fun r => ratR.mul (v n) (Wi i M h c p a n r)) (fun r => J1 N (fun x => Wi i M h c p a (n + 1) (x, r))) (fun r => by
      show ratO.le (ratR.mul (v n) (Wi i M h c p a n r)) (J1 N (fun x => Wi i M h c p a (n + 1) (x, r)))
      rw [in1, ratR.mul_comm (v n)]
      cases C n (Nat.lt_succ_self n) r with
      | inl e =>
        rw [e]
        exact R2aAbs.leq ratR ratO _ _ (by
          generalize Sq i M h (p n) (ratR.add (a n r) c) N = s
          generalize v n = w
          lib_ring)
      | inr e => exact ExpProdTail.mul_le_l ratR ratO _ (wi_nn i M h c p a n r) (H n (Nat.lt_succ_self n) _ N e.1 e.2))
    rw [jj_sc (J1 N) (mo N) (sc N)] at t
    exact ratO.le_trans _ _ _ (ExpProdTail.mul_le_l ratR ratO _ (v0 n) (dn v v0 X n (fun k hk => H k (Nat.lt_succ_of_lt hk)) (fun k hk => C k (Nat.lt_succ_of_lt hk)))) t
end

/-! ## the squares -/

/-- the square of the product times the pivots -/
def s2 (u p : Nat → Q) (n : Nat) : Q := ratR.mul (ratR.mul (pr u n) (pr u n)) (pr p n)

theorem s2_s (u p : Nat → Q) (n : Nat) : s2 u p (n + 1) = ratR.mul (ratR.mul (ratR.mul (u n) (u n)) (p n)) (s2 u p n) := by
  show ratR.mul (ratR.mul (ratR.mul (u n) (pr u n)) (ratR.mul (u n) (pr u n))) (ratR.mul (p n) (pr p n)) = ratR.mul _ (ratR.mul (ratR.mul (pr u n) (pr u n)) (pr p n))
  generalize pr u n = a
  generalize pr p n = b
  generalize u n = d
  generalize p n = e
  lib_ring

theorem s2_nn (u p : Nat → Q) (p0 : ∀ k, ratO.le ratR.zero (p k)) (n : Nat) : ratO.le ratR.zero (s2 u p n) := ratO.mul_nonneg _ _ (TwistGap.sq0 ratR ratO _) (pr_nn p p0 n)

theorem s2_0 (u p : Nat → Q) (x : Q) : s2 u p 0 = pc x 0 := by
  show ratR.mul (ratR.mul ratR.one ratR.one) ratR.one = ratR.one
  lib_ring

theorem sup (u p : Nat → Q) (p0 : ∀ k, ratO.le ratR.zero (p k)) (b : Q) (b0 : ratO.le ratR.zero b) : ∀ n, (∀ k, k < n → ratO.le (ratR.mul (ratR.mul (u k) (u k)) (p k)) b) → ratO.le (s2 u p n) (pc b n)
  | 0, _ => R2aAbs.leq ratR ratO _ _ (s2_0 u p b)
  | n + 1, H => by
    rw [s2_s]
    exact PlaqMove.mul_sq ratR ratO _ _ _ _ (ratO.mul_nonneg _ _ (TwistGap.sq0 ratR ratO _) (p0 n)) (pr_nn _ (fun _ => b0) n) (H n (Nat.lt_succ_self n)) (sup u p p0 b b0 n (fun k hk => H k (Nat.lt_succ_of_lt hk)))

theorem sdn (v p : Nat → Q) (p0 : ∀ k, ratO.le ratR.zero (p k)) (b : Q) (b0 : ratO.le ratR.zero b) : ∀ n, (∀ k, k < n → ratO.le b (ratR.mul (ratR.mul (v k) (v k)) (p k))) → ratO.le (pc b n) (s2 v p n)
  | 0, _ => R2aAbs.leq ratR ratO _ _ (s2_0 v p b).symm
  | n + 1, H => by
    rw [s2_s]
    exact PlaqMove.mul_sq ratR ratO _ _ _ _ b0 (s2_nn v p p0 n) (H n (Nat.lt_succ_self n)) (sdn v p p0 b b0 n (fun k hk => H k (Nat.lt_succ_of_lt hk)))

end PivGrid
#print axioms PivGrid.root
#print axioms PivGrid.fit2
#print axioms PivGrid.mo
#print axioms PivGrid.sc
#print axioms PivGrid.wi_nn
#print axioms PivGrid.in1
#print axioms PivGrid.up
#print axioms PivGrid.dn
#print axioms PivGrid.s2_s
#print axioms PivGrid.s2_nn
#print axioms PivGrid.s2_0
#print axioms PivGrid.sup
#print axioms PivGrid.sdn
