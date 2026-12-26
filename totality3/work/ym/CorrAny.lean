/-
  ym/CorrAny — T45, CL1-b3 step 4b, route (4): the connected correlation at any even distance, without eigenvalues.
  P and Q are kernels on a time slice with nonnegative diagonals and two by two minors (the kernels of r and s steps, r and s even).
    dd_nn    P(x,x) Q(y,y) + P(y,y) Q(x,x) − 2 P(x,y) Q(x,y) ≥ 0
    gap2     its integral is 2 (p q − Z),  p = tr P, q = tr Q, Z = ∬ P(x,y) Q(x,y)
    any      **|4 N Z − (2T)² + (a q − b p)²| ≤ 16 c² p q (p q − Z)** for |w| ≤ c, with N = ∬ w(x) w(y) P Q, 2T = ∬ (w(x) + w(y)) P Q,
             a = ∫ w(x) P(x,x), b = ∫ w(x) Q(x,x)
    any_hi   so 4 N Z ≤ (2T)² + 16 c² p q (p q − Z)
    any_kp   the same for the powers of a symmetric kernel;  z_tr: there Z is the trace at r + s steps
  N / Z is the correlation of w at distance r in the period r + s.  For r = s this is ym/GramCorr.  The term (a q − b p)² compares the
  means of w in the periods r and s.  Kernel level, at a fixed truncation.  Lean 4 core only, no axioms.
-/
import ym.WedgeLoss

namespace CorrAny

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing HaarGenP HaarGenI SphPos IntPos LinkOut SlabInt SliceKer SliceFlux
open IntCS (lin ev_lin)
open RadMom (ab ab_add)
open GramCorr (ng self mr int_l wt pv int_two2 Gr av)
open WedgeLoss (spl)

/-! ## numbers -/

theorem of_sq (x y : Q) (hy : ratO.le ratR.zero y) (h : ratO.le (ratR.mul x x) (ratR.mul y y)) : ratO.le x y := by
  cases ratO.le_total x y with
  | inl a => exact a
  | inr a =>
    cases LibSqrtLip.decQ x ratR.zero with
    | isTrue e =>
      rw [e]
      exact hy
    | isFalse e =>
      apply UVRec.of_sub ratR ratO
      have x0 := ratO.le_trans _ _ _ hy a
      apply B2Box.nn_cancel ratR ratO x _ ⟨x0, e⟩
      refine ratO.le_trans _ _ _ (LimLe.add_nn _ _ (UVRec.to_sub ratR ratO _ _ h) (ratO.mul_nonneg _ _ hy (UVRec.to_sub ratR ratO _ _ a))) (R2aAbs.leq ratR ratO _ _ ?_)
      lib_ring

/-- the two geometric means are at most the sum of the crossed products -/
theorem cross (u v p1 p2 q1 q2 : Q) (h1 : ratO.le ratR.zero p1) (h2 : ratO.le ratR.zero p2) (k1 : ratO.le ratR.zero q1) (k2 : ratO.le ratR.zero q2)
    (hu : ratO.le (ratR.mul u u) (ratR.mul p1 p2)) (hv : ratO.le (ratR.mul v v) (ratR.mul q1 q2)) :
    ratO.le (ratR.add (ratR.mul u v) (ratR.mul u v)) (ratR.add (ratR.mul p1 q2) (ratR.mul p2 q1)) := by
  refine of_sq _ _ (LimLe.add_nn _ _ (ratO.mul_nonneg _ _ h1 k2) (ratO.mul_nonneg _ _ h2 k1)) ?_
  have two : ratO.le ratR.zero (ratR.add ratR.one ratR.one) := LimLe.two_pos.1
  have a := mr _ _ _ hu (SphPos.sq0 v)
  have b := mr _ _ _ hv (ratO.mul_nonneg _ _ h1 h2)
  have a' := UVRec.to_sub ratR ratO _ _ a
  have b' := UVRec.to_sub ratR ratO _ _ b
  have s := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ two two) (LimLe.add_nn _ _ a' b')
  have t := SphPos.sq0 (ratR.add (ratR.mul p1 q2) (ratR.neg (ratR.mul p2 q1)))
  apply UVRec.of_sub ratR ratO
  refine ratO.le_trans _ _ _ (LimLe.add_nn _ _ s t) (R2aAbs.leq ratR ratO _ _ ?_)
  lib_ring

/-- the algebra: N2 = 2N, T2 = 2T -/
theorem fin (a b p q Z c N2 T2 : Q) (hc : ratO.le ratR.zero c) (hp : ratO.le ratR.zero p) (hq : ratO.le ratR.zero q) (hZ : ratO.le ratR.zero Z)
    (hG : ratO.le ratR.zero (ratR.add (ratR.mul p q) (ratR.neg Z)))
    (e1 : ab ratR ratO (ratR.add N2 (ratR.neg (ratR.add (ratR.mul a b) (ratR.mul a b)))) (ratR.mul (ratR.mul c c) (ratR.add (ratR.add (ratR.mul p q) (ratR.neg Z)) (ratR.add (ratR.mul p q) (ratR.neg Z)))))
    (e2 : ab ratR ratO (ratR.add T2 (ratR.neg (ratR.add (ratR.mul a q) (ratR.mul b p)))) (ratR.mul c (ratR.add (ratR.add (ratR.mul p q) (ratR.neg Z)) (ratR.add (ratR.mul p q) (ratR.neg Z)))))
    (ha : ab ratR ratO a (ratR.mul c p)) (hb : ab ratR ratO b (ratR.mul c q)) :
    ab ratR ratO (ratR.add (ratR.add (ratR.mul (ratR.add N2 N2) Z) (ratR.neg (ratR.mul T2 T2)))
        (ratR.mul (ratR.add (ratR.mul a q) (ratR.neg (ratR.mul b p))) (ratR.add (ratR.mul a q) (ratR.neg (ratR.mul b p)))))
      (ratR.mul (SU2Char.cN ratR 16) (ratR.mul (ratR.mul (ratR.mul c c) (ratR.mul p q)) (ratR.add (ratR.mul p q) (ratR.neg Z)))) := by
  generalize hGe : ratR.add (ratR.mul p q) (ratR.neg Z) = G at *
  have eZ : Z = ratR.add (ratR.mul p q) (ratR.neg G) := by
    rw [← hGe]
    lib_ring
  have t0 := HomPos.ab_mul2 _ _ _ _ e1 (self _ hZ)
  have t1 := ab_add ratR ratO _ _ _ _ t0 t0
  have m0 := HomPos.ab_mul2 _ _ _ _ (HomPos.ab_mul2 _ _ _ _ ha hb) (self _ hG)
  have m1 := ab_add ratR ratO _ _ _ _ m0 m0
  have t2 := ng _ _ (ab_add ratR ratO _ _ _ _ m1 m1)
  have m2 := HomPos.ab_mul2 _ _ _ _ (ab_add ratR ratO _ _ _ _ (HomPos.ab_mul2 _ _ _ _ ha (self _ hq)) (HomPos.ab_mul2 _ _ _ _ hb (self _ hp))) e2
  have t3 := ng _ _ (ab_add ratR ratO _ _ _ _ m2 m2)
  have t4 := ng _ _ (HomPos.ab_mul2 _ _ _ _ e2 e2)
  have s := ab_add ratR ratO _ _ _ _ (ab_add ratR ratO _ _ _ _ t1 t2) (ab_add ratR ratO _ _ _ _ t3 t4)
  have x1 : ∀ x x' b b' : Q, x = x' → b = b' → ab ratR ratO x b → ab ratR ratO x' b' := fun x x' b b' p q h => by
    rw [← p, ← q]
    exact h
  refine x1 _ _ _ _ ?_ ?_ s
  · rw [eZ]
    lib_ring
  · rw [eZ]
    unfold SU2Char.cN
    lib_ring

/-! ## kernels -/

section
variable (S : Nat)

/-- the two crossed products, and the function of the two blocks -/
def Cr (P R : MP) : MP := lin ratR.one ratR.one (mpMul (pk S 2 1 1 R) (pk S 2 0 0 P)) (mpMul (pk S 2 1 1 P) (pk S 2 0 0 R))
def D2 (P R : MP) : MP := lin ratR.one (ratR.neg (ratR.add ratR.one ratR.one)) (Cr S P R) (mpMul P R)
/-- ∬ P Q -/
def Zp (P R : MP) : Q := integN SU2 haarSU2 (S + S) (mpMul P R)
/-- ∬ w(x) w(y) P Q and ∬ (w(x) + w(y)) P Q -/
def ww (w : MP) : MP := mpMul (pk S 2 1 1 w) (pk S 2 0 0 w)
def ws (w : MP) : MP := lin ratR.one ratR.one (pk S 2 0 0 w) (pk S 2 1 1 w)
def Np (P R w : MP) : Q := integN SU2 haarSU2 (S + S) (mpMul (ww S w) (mpMul P R))
def Tp (P R w : MP) : Q := integN SU2 haarSU2 (S + S) (mpMul (ws S w) (mpMul P R))

theorem ecat (x y : Cf) : x ++ y = cat [x, y] := by
  show x ++ y = x ++ (y ++ [])
  rw [apnil]

theorem d2_val (P R : MP) (x y : Cf) (hx : x.length = S) (hy : y.length = S) : evC SU2.N (D2 S P R) (cat [x, y]) =
    ratR.add (ratR.add (ratR.mul (evC SU2.N R (cat [y, y])) (evC SU2.N P (cat [x, x]))) (ratR.mul (evC SU2.N P (cat [y, y])) (evC SU2.N R (cat [x, x]))))
      (ratR.neg (ratR.add (ratR.mul (evC SU2.N P (cat [x, y])) (evC SU2.N R (cat [x, y]))) (ratR.mul (evC SU2.N P (cat [x, y])) (evC SU2.N R (cat [x, y]))))) := by
  unfold D2 Cr
  rw [ev_lin, ev_lin, evC_mul SU2, evC_mul SU2, evC_mul SU2, (pv S P x y hx hy).1, (pv S P x y hx hy).2, (pv S R x y hx hy).1, (pv S R x y hx hy).2]
  generalize evC SU2.N R (cat [y, y]) = a1
  generalize evC SU2.N P (cat [x, x]) = a2
  generalize evC SU2.N P (cat [y, y]) = a3
  generalize evC SU2.N R (cat [x, x]) = a4
  generalize evC SU2.N P (cat [x, y]) = a5
  generalize evC SU2.N R (cat [x, y]) = a6
  show ratR.add (ratR.mul ratR.one (ratR.add (ratR.mul ratR.one (ratR.mul a1 a2)) (ratR.mul ratR.one (ratR.mul a3 a4)))) (ratR.mul (ratR.neg (ratR.add ratR.one ratR.one)) (ratR.mul a5 a6)) = _
  lib_ring

/-- **the function is nonnegative** -/
theorem dd_nn (P R : MP) (h : Gr S P) (k : Gr S R) (c : Cf) (hc : c.length = S + S) (uc : UC c) : ratO.le ratR.zero (evC SU2.N (D2 S P R) c) := by
  obtain ⟨x, y, e, hx, hy, ux, uy⟩ := spl S c hc uc
  rw [e, ecat, d2_val S P R x y hx hy]
  have q := cross _ _ _ _ _ _ (h x x hx hx ux ux).1 (h y y hy hy uy uy).1 (k x x hx hx ux ux).1 (k y y hy hy uy uy).1 (h x y hx hy ux uy).2 (k x y hx hy ux uy).2
  refine ratO.le_trans _ _ _ (UVRec.to_sub ratR ratO _ _ q) (R2aAbs.leq ratR ratO _ _ ?_)
  lib_ring

/-- the integral against a function F of the two blocks -/
theorem split_int (F P R : MP) : integN SU2 haarSU2 (S + S) (mpMul F (D2 S P R)) =
    ratR.add (integN SU2 haarSU2 (S + S) (mpMul F (Cr S P R))) (ratR.neg (ratR.add (integN SU2 haarSU2 (S + S) (mpMul F (mpMul P R))) (integN SU2 haarSU2 (S + S) (mpMul F (mpMul P R))))) := by
  rw [int_eq (S + S) (mpMul F (D2 S P R)) (lin ratR.one (ratR.neg (ratR.add ratR.one ratR.one)) (mpMul F (Cr S P R)) (mpMul F (mpMul P R))) (fun c _ _ => ?_), int_l]
  · generalize integN SU2 haarSU2 (S + S) (mpMul F (Cr S P R)) = x
    generalize integN SU2 haarSU2 (S + S) (mpMul F (mpMul P R)) = y
    lib_ring
  · unfold D2
    rw [ev_lin, evC_mul SU2 F, evC_mul SU2 F, evC_mul SU2 F, ev_lin]
    generalize evC SU2.N F c = f
    generalize evC SU2.N (Cr S P R) c = u
    generalize evC SU2.N (mpMul P R) c = v
    show ratR.mul f _ = ratR.add (ratR.mul ratR.one (ratR.mul f u)) (ratR.mul (ratR.neg (ratR.add ratR.one ratR.one)) (ratR.mul f v))
    lib_ring

/-- p q − Z -/
def G2 (P R : MP) : Q := ratR.add (ratR.mul (tr S P) (tr S R)) (ratR.neg (Zp S P R))

/-- **the integral of the function** -/
theorem gap2 (P R : MP) : integN SU2 haarSU2 (S + S) (D2 S P R) = ratR.add (G2 S P R) (G2 S P R) := by
  unfold D2 Cr G2 Zp
  rw [int_l, int_l, int_two2, int_two2]
  generalize tr S P = p
  generalize tr S R = q
  generalize integN SU2 haarSU2 (S + S) (mpMul P R) = z
  lib_ring

theorem g2_nn (P R : MP) (h : Gr S P) (k : Gr S R) : ratO.le ratR.zero (G2 S P R) := by
  have q := int_pos _ _ (dd_nn S P R h k)
  rw [gap2] at q
  apply B2Box.nn_cancel ratR ratO _ _ LimLe.two_pos
  refine ratO.le_trans _ _ _ q (R2aAbs.leq ratR ratO _ _ ?_)
  lib_ring

section
variable (P R w : MP) (h : Gr S P) (k : Gr S R) (c : Q) (hw : ∀ x : Cf, x.length = S → UC x → ab ratR ratO (evC SU2.N w (cat [x, x])) c)

theorem cr_ww : integN SU2 haarSU2 (S + S) (mpMul (ww S w) (Cr S P R)) = ratR.add (ratR.mul (av S P w) (av S R w)) (ratR.mul (av S P w) (av S R w)) := by
  have e : integN SU2 haarSU2 (S + S) (mpMul (ww S w) (Cr S P R)) = integN SU2 haarSU2 (S + S) (lin ratR.one ratR.one
      (mpMul (pk S 2 1 1 (mpMul w R)) (pk S 2 0 0 (mpMul w P))) (mpMul (pk S 2 1 1 (mpMul w P)) (pk S 2 0 0 (mpMul w R)))) := int_eq _ _ _ (fun c hc uc => by
    obtain ⟨x, y, e, hx, hy, ux, uy⟩ := spl S c hc uc
    unfold ww Cr
    rw [e, ecat, evC_mul SU2, evC_mul SU2, ev_lin, ev_lin, evC_mul SU2, evC_mul SU2, evC_mul SU2, evC_mul SU2, (pv S w x y hx hy).1, (pv S w x y hx hy).2,
      (pv S P x y hx hy).1, (pv S P x y hx hy).2, (pv S R x y hx hy).1, (pv S R x y hx hy).2, (pv S (mpMul w P) x y hx hy).1, (pv S (mpMul w P) x y hx hy).2,
      (pv S (mpMul w R) x y hx hy).1, (pv S (mpMul w R) x y hx hy).2, evC_mul SU2, evC_mul SU2, evC_mul SU2, evC_mul SU2]
    generalize evC SU2.N w (cat [x, x]) = a1
    generalize evC SU2.N w (cat [y, y]) = a2
    generalize evC SU2.N P (cat [x, x]) = a3
    generalize evC SU2.N P (cat [y, y]) = a4
    generalize evC SU2.N R (cat [x, x]) = a5
    generalize evC SU2.N R (cat [y, y]) = a6
    show ratR.mul (ratR.mul a2 a1) (ratR.add (ratR.mul ratR.one (ratR.mul a6 a3)) (ratR.mul ratR.one (ratR.mul a4 a5))) =
      ratR.add (ratR.mul ratR.one (ratR.mul (ratR.mul a2 a6) (ratR.mul a1 a3))) (ratR.mul ratR.one (ratR.mul (ratR.mul a2 a4) (ratR.mul a1 a5)))
    lib_ring)
  rw [e, int_l, int_two2, int_two2]
  unfold av
  generalize tr S (mpMul w P) = a
  generalize tr S (mpMul w R) = b
  lib_ring

theorem cr_ws : integN SU2 haarSU2 (S + S) (mpMul (ws S w) (Cr S P R)) =
    ratR.add (ratR.add (ratR.mul (av S P w) (tr S R)) (ratR.mul (av S R w) (tr S P))) (ratR.add (ratR.mul (av S P w) (tr S R)) (ratR.mul (av S R w) (tr S P))) := by
  have e : integN SU2 haarSU2 (S + S) (mpMul (ws S w) (Cr S P R)) = integN SU2 haarSU2 (S + S) (lin ratR.one ratR.one
      (lin ratR.one ratR.one (mpMul (pk S 2 1 1 R) (pk S 2 0 0 (mpMul w P))) (mpMul (pk S 2 1 1 P) (pk S 2 0 0 (mpMul w R))))
      (lin ratR.one ratR.one (mpMul (pk S 2 1 1 (mpMul w R)) (pk S 2 0 0 P)) (mpMul (pk S 2 1 1 (mpMul w P)) (pk S 2 0 0 R)))) := int_eq _ _ _ (fun c hc uc => by
    obtain ⟨x, y, e, hx, hy, ux, uy⟩ := spl S c hc uc
    unfold ws Cr
    rw [e, ecat, evC_mul SU2, ev_lin, ev_lin, ev_lin, ev_lin, ev_lin, evC_mul SU2, evC_mul SU2, evC_mul SU2, evC_mul SU2, evC_mul SU2, evC_mul SU2,
      (pv S w x y hx hy).1, (pv S w x y hx hy).2,
      (pv S P x y hx hy).1, (pv S P x y hx hy).2, (pv S R x y hx hy).1, (pv S R x y hx hy).2, (pv S (mpMul w P) x y hx hy).1, (pv S (mpMul w P) x y hx hy).2,
      (pv S (mpMul w R) x y hx hy).1, (pv S (mpMul w R) x y hx hy).2, evC_mul SU2, evC_mul SU2, evC_mul SU2, evC_mul SU2]
    generalize evC SU2.N w (cat [x, x]) = a1
    generalize evC SU2.N w (cat [y, y]) = a2
    generalize evC SU2.N P (cat [x, x]) = a3
    generalize evC SU2.N P (cat [y, y]) = a4
    generalize evC SU2.N R (cat [x, x]) = a5
    generalize evC SU2.N R (cat [y, y]) = a6
    show ratR.mul (ratR.add (ratR.mul ratR.one a1) (ratR.mul ratR.one a2)) (ratR.add (ratR.mul ratR.one (ratR.mul a6 a3)) (ratR.mul ratR.one (ratR.mul a4 a5))) =
      ratR.add (ratR.mul ratR.one (ratR.add (ratR.mul ratR.one (ratR.mul a6 (ratR.mul a1 a3))) (ratR.mul ratR.one (ratR.mul a4 (ratR.mul a1 a5)))))
        (ratR.mul ratR.one (ratR.add (ratR.mul ratR.one (ratR.mul (ratR.mul a2 a6) a3)) (ratR.mul ratR.one (ratR.mul (ratR.mul a2 a4) a5))))
    lib_ring)
  rw [e, int_l, int_l, int_l, int_two2, int_two2, int_two2, int_two2]
  unfold av
  generalize tr S (mpMul w P) = a
  generalize tr S (mpMul w R) = b
  generalize tr S P = p
  generalize tr S R = q
  lib_ring

include hw in
theorem w_bd (c' : Cf) (hc : c'.length = S + S) (uc : UC c') : ab ratR ratO (evC SU2.N (pk S 2 0 0 w) c') c ∧ ab ratR ratO (evC SU2.N (pk S 2 1 1 w) c') c := by
  obtain ⟨x, y, e, hx, hy, ux, uy⟩ := spl S c' hc uc
  rw [e, ecat, (pv S w x y hx hy).1, (pv S w x y hx hy).2]
  exact ⟨hw x hx ux, hw y hy uy⟩

theorem hv (x y b : Q) (h : ab ratR ratO (ratR.add x x) (ratR.add b b)) : ab ratR ratO x b := by
  have t : ∀ u v : Q, ratO.le (ratR.add u u) (ratR.add v v) → ratO.le u v := fun u v a => by
    apply UVRec.of_sub ratR ratO
    apply B2Box.nn_cancel ratR ratO _ _ LimLe.two_pos
    refine ratO.le_trans _ _ _ (UVRec.to_sub ratR ratO _ _ a) (R2aAbs.leq ratR ratO _ _ ?_)
    lib_ring
  refine ⟨t _ _ h.1, t _ _ (ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) h.2)⟩
  lib_ring

include h k hw in
/-- **any distance** -/
theorem any (hc : ratO.le ratR.zero c) (hZ : ratO.le ratR.zero (Zp S P R)) :
    ab ratR ratO (ratR.add (ratR.add (ratR.mul (ratR.add (ratR.add (Np S P R w) (Np S P R w)) (ratR.add (Np S P R w) (Np S P R w))) (Zp S P R)) (ratR.neg (ratR.mul (Tp S P R w) (Tp S P R w))))
        (ratR.mul (ratR.add (ratR.mul (av S P w) (tr S R)) (ratR.neg (ratR.mul (av S R w) (tr S P)))) (ratR.add (ratR.mul (av S P w) (tr S R)) (ratR.neg (ratR.mul (av S R w) (tr S P))))))
      (ratR.mul (SU2Char.cN ratR 16) (ratR.mul (ratR.mul (ratR.mul c c) (ratR.mul (tr S P) (tr S R))) (G2 S P R))) := by
  have e1 := wt (S + S) (ww S w) (D2 S P R) (ratR.mul c c) (fun c' hc uc => by
    unfold ww
    rw [evC_mul SU2]
    exact HomPos.ab_mul2 _ _ _ _ (w_bd S w c hw c' hc uc).2 (w_bd S w c hw c' hc uc).1) (dd_nn S P R h k)
  have e2 := wt (S + S) (ws S w) (D2 S P R) (ratR.add c c) (fun c' hc uc => by
    unfold ws
    rw [ev_lin]
    have q := ab_add ratR ratO _ _ _ _ (w_bd S w c hw c' hc uc).1 (w_bd S w c hw c' hc uc).2
    rw [show ratR.add (ratR.mul ratR.one (evC SU2.N (pk S 2 0 0 w) c')) (ratR.mul ratR.one (evC SU2.N (pk S 2 1 1 w) c')) = ratR.add (evC SU2.N (pk S 2 0 0 w) c') (evC SU2.N (pk S 2 1 1 w) c') by lib_ring]
    exact q) (dd_nn S P R h k)
  rw [split_int, gap2, cr_ww] at e1
  rw [split_int, gap2, cr_ws] at e2
  have f1 := GramCorr.flip _ _ _ e1
  refine fin (av S P w) (av S R w) (tr S P) (tr S R) (Zp S P R) c _ _ hc (GramCorr.tr_nn S P h) (GramCorr.tr_nn S R k) hZ (g2_nn S P R h k) f1 ?_
    (GramCorr.av_bd S P w h c hw) (GramCorr.av_bd S R w k c hw)
  refine hv _ ratR.zero _ ?_
  have f2 := GramCorr.flip _ _ _ e2
  have x1 : ∀ x x' b b' : Q, x = x' → b = b' → ab ratR ratO x b → ab ratR ratO x' b' := fun x x' b b' p q h => by
    rw [← p, ← q]
    exact h
  refine x1 _ _ _ _ ?_ ?_ f2
  · show ratR.add (ratR.add (Tp S P R w) (Tp S P R w)) _ = _
    generalize Tp S P R w = t
    generalize ratR.mul (av S P w) (tr S R) = u
    generalize ratR.mul (av S R w) (tr S P) = v
    lib_ring
  · show ratR.mul (ratR.add c c) (ratR.add (G2 S P R) (G2 S P R)) = ratR.add (ratR.mul c (ratR.add (G2 S P R) (G2 S P R))) (ratR.mul c (ratR.add (G2 S P R) (G2 S P R)))
    generalize G2 S P R = x
    lib_ring

include h k hw in
/-- **the correlation from above** -/
theorem any_hi (hc : ratO.le ratR.zero c) (hZ : ratO.le ratR.zero (Zp S P R)) :
    ratO.le (ratR.mul (ratR.add (ratR.add (Np S P R w) (Np S P R w)) (ratR.add (Np S P R w) (Np S P R w))) (Zp S P R))
      (ratR.add (ratR.mul (Tp S P R w) (Tp S P R w)) (ratR.mul (SU2Char.cN ratR 16) (ratR.mul (ratR.mul (ratR.mul c c) (ratR.mul (tr S P) (tr S R))) (G2 S P R)))) := by
  have q := UVRec.to_sub ratR ratO _ _ (any S P R w h k c hw hc hZ).1
  have r := LimLe.add_nn _ _ q (SphPos.sq0 (ratR.add (ratR.mul (av S P w) (tr S R)) (ratR.neg (ratR.mul (av S R w) (tr S P)))))
  apply UVRec.of_sub ratR ratO
  refine ratO.le_trans _ _ _ r (R2aAbs.leq ratR ratO _ _ ?_)
  generalize ratR.mul (SU2Char.cN ratR 16) (ratR.mul (ratR.mul (ratR.mul c c) (ratR.mul (tr S P) (tr S R))) (G2 S P R)) = b
  generalize ratR.add (ratR.mul (av S P w) (tr S R)) (ratR.neg (ratR.mul (av S R w) (tr S P))) = d
  generalize ratR.mul (ratR.add (ratR.add (Np S P R w) (Np S P R w)) (ratR.add (Np S P R w) (Np S P R w))) (Zp S P R) = m
  generalize Tp S P R w = t
  lib_ring

end

/-- Z for the powers of a kernel -/
theorem z_tr (V : MP) (hV : Sy S V) (n m : Nat) : Zp S (kp S V n) (kp S V m) = tr S (kp S V (n + m + 1)) := by
  rw [tr_ext S _ _ (kp_add S V m n), tr_cmp S _ _ (kp_sym S V hV n)]
  rfl

/-- **the kernels of 2(n+1) and 2(m+1) steps** -/
theorem any_kp (V : MP) (hV : Sy S V) (n m : Nat) (w : MP) (c : Q) (hc : ratO.le ratR.zero c)
    (hw : ∀ x : Cf, x.length = S → UC x → ab ratR ratO (evC SU2.N w (cat [x, x])) c) (hZ : ratO.le ratR.zero (tr S (kp S V (n + n + 1 + (m + m + 1) + 1)))) :
    ratO.le (ratR.mul (ratR.add (ratR.add (Np S (kp S V (n + n + 1)) (kp S V (m + m + 1)) w) (Np S (kp S V (n + n + 1)) (kp S V (m + m + 1)) w))
        (ratR.add (Np S (kp S V (n + n + 1)) (kp S V (m + m + 1)) w) (Np S (kp S V (n + n + 1)) (kp S V (m + m + 1)) w))) (Zp S (kp S V (n + n + 1)) (kp S V (m + m + 1))))
      (ratR.add (ratR.mul (Tp S (kp S V (n + n + 1)) (kp S V (m + m + 1)) w) (Tp S (kp S V (n + n + 1)) (kp S V (m + m + 1)) w))
        (ratR.mul (SU2Char.cN ratR 16) (ratR.mul (ratR.mul (ratR.mul c c) (ratR.mul (tr S (kp S V (n + n + 1))) (tr S (kp S V (m + m + 1))))) (G2 S (kp S V (n + n + 1)) (kp S V (m + m + 1)))))) :=
  any_hi S _ _ w (GramCorr.gr_kp S V hV n) (GramCorr.gr_kp S V hV m) c hw hc (by
    rw [z_tr S V hV]
    exact hZ)

end

end CorrAny

#print axioms CorrAny.of_sq
#print axioms CorrAny.cross
#print axioms CorrAny.fin
#print axioms CorrAny.dd_nn
#print axioms CorrAny.split_int
#print axioms CorrAny.gap2
#print axioms CorrAny.cr_ww
#print axioms CorrAny.cr_ws
#print axioms CorrAny.any
#print axioms CorrAny.any_hi
#print axioms CorrAny.z_tr
#print axioms CorrAny.any_kp
