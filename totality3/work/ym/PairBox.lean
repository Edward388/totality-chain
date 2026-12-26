/-
  ym/PairBox — T45, CL1-b3 step 4b and CL3, route (1), step 13: the mean of a spatial plaquette changes by at most the loss when the time is doubled.
  L is a time slice, T = 2(n+1) steps; A, B are the partition functions of the boxes with T and 2T steps, a, b the insertions of one
  spatial plaquette of the slice at the time 0 in the two boxes (PlaqMean.qp).
    ins_dbl    ∬ w(y) K(x,y)² is the insertion of w in the trace at twice the time
    pair_tr    **|a A − b| ≤ A² − B for the traces, at every truncation**
    qp_bd      the insertions are bounded in the order of truncation
    pair_box   **a A + B ≤ b + A² and b + B ≤ a A + A² in the limit of the truncation**
    pair_eps   if A² ≤ (1 + ε) B then a A ≤ b + ε B and b ≤ a A + ε B
    mean_exp   **on the boxes after a closed one, j doublings of all sides, this holds with ε = ep j, 64.83 ep j = 0.6483^(2^j)**
  For every β ≥ 0 and all sides, with no constant that depends on the volume.  Divided by A² the difference of the means is of the size of
  the loss; that is not the bound C log(side)/volume of PlaqMean.PlaqClose, which stays open.  Lean 4 core only, no axioms.
-/
import ym.TrIns
import ym.ExpCorr

namespace PairBox

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP HaarGenI SphPos IntPos LinkOut SlabInt SliceKer SliceFlux LatKer BoxKer StepAct TimeLay TrunProd TrBox TrFlux LimLe GSeq BoxIter
open TwistGap UnitAct
open TwistBox (St pls YL)
open RadMom (ab ab_add)
open ExpProdE (sumR expR)
open LinkIntegral (pwR)
open ExpRat (cfQ)
open SU2Char (cN)
open GBox (nx InS nG ix Act pl pt stG)
open GramCorr (av Gr Dg Pd Zz Gp pv wt)
open PlaqMean (qp iP iP_val lk)
open BoxDbl (b2 Vm An ta' ta_cl an_bd vsy pr_pos cf_pos)
open ClosedStep (cm sq le_cg cm_le)
open TrIns (wq ia p3 p6 ins_cl tr_w cf_st)

/-! ## the insertion at twice the time -/

theorem ecat (x y : Cf) : x ++ y = cat [x, y] := by
  show x ++ y = x ++ (y ++ [])
  rw [apnil]

section
variable (S : Nat)

theorem ins_dbl (K : MP) (hK : Sy S K) (w : MP) : integN SU2 haarSU2 (S + S) (mpMul (pk S 2 1 1 w) (mpMul K K)) = tr S (mpMul w (cmp S K K)) := by
  rw [int_iL S S]
  refine int_eq S _ _ (fun x hx ux => ?_)
  rw [pk1 S _ x hx, evC_mul SU2, iL_mul S (pk S 2 1 1 w) (mpMul K K) x (evC SU2.N w (cat [x, x])) (fun z hz _ => by
    rw [ecat z x]
    exact (pv S w z x hz hx).2)]
  have e : evC SU2.N (iL S (mpMul K K)) x = evC SU2.N (cmp S K K) (cat [x, x]) := iL_ext S _ _ _ _ (fun z hz uz => by
    rw [cmp_in S K K z x x hz hx hx, hK x z hx hz ux uz, evC_mul SU2, ecat z x]
    rfl)
  rw [e]
  rfl

theorem ins_two (K w : MP) : integN SU2 haarSU2 (S + S) (mpMul (pk S 2 1 1 w) (Pd S K)) = ratR.mul (av S K w) (tr S K) := by
  unfold av
  rw [← GramCorr.int_two2 S K (mpMul w K)]
  refine int_eq _ _ _ (fun c' hc uc => ?_)
  obtain ⟨x, y, e, hx, hy, ux, uy⟩ := split S S c' hc uc
  have ec : c' = cat [x, y] := e.trans (ecat x y)
  unfold Pd
  rw [evC_mul SU2, evC_mul SU2, evC_mul SU2, ec, (pv S w x y hx hy).2, (pv S K x y hx hy).1, (pv S K x y hx hy).2, (pv S (mpMul w K) x y hx hy).2, evC_mul SU2]
  generalize evC SU2.N w (cat [y, y]) = a1
  generalize evC SU2.N K (cat [x, x]) = a3
  generalize evC SU2.N K (cat [y, y]) = a4
  show ratR.mul a1 (ratR.mul a4 a3) = ratR.mul (ratR.mul a1 a4) a3
  lib_ring

/-- **the mean at one and at twice the time, for a kernel** -/
theorem pair_ker (K : MP) (hK : Sy S K) (h : Gr S K) (w : MP) (c : Q) (hw : ∀ x : Cf, x.length = S → UC x → ab ratR ratO (evC SU2.N w (cat [x, x])) c) :
    ab ratR ratO (ratR.add (ratR.mul (av S K w) (tr S K)) (ratR.neg (tr S (mpMul w (cmp S K K))))) (ratR.mul c (Gp S K)) := by
  have q := wt (S + S) (pk S 2 1 1 w) (Dg S K) c (fun c' hc uc => (GramCorr.two_bd S w c hw c' hc uc).1) (GramCorr.dg_nn S K h)
  rw [GramCorr.split_int, GramCorr.gap_eq, ins_two, ins_dbl S K hK] at q
  exact q

end

/-! ## the traces of the box -/

section
variable (L : Tr) (n : Nat) (g : Q) (σ : Tr → Nat × Nat → Q) (hσ : ∀ z p, ab ratR ratO (σ z p) ratR.one)

include hσ in
theorem wq_ab (z : Tr) (hz : In L z) (p : Nat × Nat) (hp : p ∈ pl3) (x : Cf) (hx : x.length = Sl L) (ux : UC x) : ab ratR ratO (evC SU2.N (wq L σ z p) (cat [x, x])) ratR.one := by
  rw [TrIns.wq_val L σ z hz p hp x hx ux]
  have a := ab_mul2 _ _ _ _ (ab_mul2 _ _ _ _ (ab_self _ one_nn) (hσ z p))
    (re4_ab (lq x (li L z p.1)) (lq x (li L (up3 L z p.1) p.2)) (lq x (li L (up3 L z p.2) p.1)) (lq x (li L z p.2)) (lq_un x _ ux) (lq_un x _ ux) (lq_un x _ ux) (lq_un x _ ux))
  rw [show ratR.mul (ratR.mul ratR.one ratR.one) ratR.one = ratR.one by lib_ring] at a
  exact a

/-- the index of 2(n+1) and of 4(n+1) steps -/
abbrev t1 (n : Nat) : Nat := n + n + 1
abbrev t2 (n : Nat) : Nat := t1 n + t1 n + 1

include hσ in
/-- **the two insertions and the loss, at every truncation** -/
theorem pair_tr (z : Tr) (hz : In L z) (p : Nat × Nat) (hp : p ∈ pl3) (m : Nat) :
    ab ratR ratO (ratR.add (ratR.mul (ia L (t1 n) g σ z p m) (ta' L g σ (t1 n) m)) (ratR.neg (ia L (t2 n) g σ z p m)))
      (ratR.add (ratR.mul (ta' L g σ (t1 n) m) (ta' L g σ (t1 n) m)) (ratR.neg (ta' L g σ (t2 n) m))) := by
  have vs := vsy L g σ m
  have q := pair_ker (Sl L) (kp (Sl L) (Vm L g σ m) (t1 n)) (kp_sym _ _ vs _) (GramCorr.gr_kp _ _ vs n) (wq L σ z p) ratR.one (wq_ab L σ hσ z hz p hp)
  rw [ratR.one_mul, ← tr_w (Sl L) (wq L σ z p) _ _ (kp_add (Sl L) (Vm L g σ m) (t1 n) (t1 n))] at q
  unfold Gp at q
  rw [GramCorr.zz_tr (Sl L) (Vm L g σ m) vs n] at q
  have p0 := (pr_pos _ (cf_pos (od m)) (t1 n + 1)).1
  have r := RadMom.ab_mul ratR ratO _ _ _ (ratO.mul_nonneg _ _ p0 p0) q
  have e : pr (fun _ => cfQ (od m)) (t2 n + 1) = ratR.mul (pr (fun _ => cfQ (od m)) (t1 n + 1)) (pr (fun _ => cfQ (od m)) (t1 n + 1)) := by
    rw [show t2 n + 1 = t1 n + 1 + (t1 n + 1) by
      show t1 n + t1 n + 1 + 1 = _
      lib_nat, pr_add]
  unfold ia ta'
  rw [e]
  unfold av at r ⊢
  generalize pr (fun _ => cfQ (od m)) (t1 n + 1) = c at r ⊢
  generalize tr (Sl L) (mpMul (wq L σ z p) (kp (Sl L) (Vm L g σ m) (t1 n))) = x1 at r ⊢
  generalize tr (Sl L) (kp (Sl L) (Vm L g σ m) (t1 n)) = x2 at r ⊢
  have r1 : ab ratR ratO (ratR.mul (ratR.mul c c) (ratR.add (ratR.mul x1 x2) (ratR.neg (tr (Sl L) (mpMul (wq L σ z p) (kp (Sl L) (Vm L g σ m) (t2 n)))))))
    (ratR.mul (ratR.mul c c) (ratR.add (ratR.mul x2 x2) (ratR.neg (tr (Sl L) (kp (Sl L) (Vm L g σ m) (t2 n)))))) := r
  generalize tr (Sl L) (mpMul (wq L σ z p) (kp (Sl L) (Vm L g σ m) (t2 n))) = x3 at r1 ⊢
  generalize tr (Sl L) (kp (Sl L) (Vm L g σ m) (t2 n)) = x4 at r1 ⊢
  rw [show ratR.add (ratR.mul (ratR.mul c x1) (ratR.mul c x2)) (ratR.neg (ratR.mul (ratR.mul c c) x3)) = ratR.mul (ratR.mul c c) (ratR.add (ratR.mul x1 x2) (ratR.neg x3)) by lib_ring,
    show ratR.add (ratR.mul (ratR.mul c x2) (ratR.mul c x2)) (ratR.neg (ratR.mul (ratR.mul c c) x4)) = ratR.mul (ratR.mul c c) (ratR.add (ratR.mul x2 x2) (ratR.neg x4)) by lib_ring]
  exact r1

end

/-! ## the insertions are bounded -/

/-- **one bound for all orders** -/
theorem qp_bd (s : St) (σ : St → Nat × Nat → Q) (hσ : ∀ z p, ab ratR ratO (σ z p) ratR.one) (β : Q) (hβ : ratO.le ratR.zero β) (z : St) (hz : InS s z) (p : Nat × Nat) (hp : p ∈ pls) :
    Bd (qp s σ β z p) := by
  have pb : ∀ (b : Q), ratO.le ratR.zero b → ∀ (u : St → Nat → H4 Q), (∀ z μ, qn ratR (u z μ) = ratR.one) → ∀ (z : St) (p : Nat × Nat), ab ratR ratO (pt s σ b u z p) (ratR.mul (ratR.mul b ratR.one) ratR.one) :=
    fun b hb u hu z p => ab_mul2 _ _ _ _ (ab_mul2 _ _ _ _ (ab_self b hb) (hσ z p)) (re4_ab _ _ _ _ (hu _ _) (hu _ _) (hu _ _) (hu _ _))
  let X : Q := ss (fun _ => ss (fun _ => ratR.mul (ratR.mul β ratR.one) ratR.one) pls) (stG s)
  have xb : ∀ u : St → Nat → H4 Q, (∀ z μ, qn ratR (u z μ) = ratR.one) → ab ratR ratO (Act s σ β u) X := fun u hu =>
    ab_ss _ _ _ (fun z _ => ab_ss _ _ _ (fun p _ => pb β hβ u hu z p))
  have X0 : ratO.le ratR.zero X := RadMom.ab_nn ratR ratO _ _ (xb (fun _ _ => ⟨ratR.one, ⟨ratR.zero, ratR.zero, ratR.zero⟩⟩) (fun _ _ => RectStokes.qo_un ratR))
  obtain ⟨N1, h1⟩ := ZNGBound.expR_unif X X0
  have k : ∀ m, ab ratR ratO (qp s σ β z p m) (ratR.add (expR ratR cfQ N1 X) (ratR.add ratR.one ratR.one)) := fun m => by
    refine int_ab _ _ _ (fun c hc uc => ?_)
    rw [iP_val s σ β m z hz p hp c hc uc, show ratR.mul (cfQ (od m)) (cN ratR (od m)) = cfQ (2 * m + 1) from cf_st (2 * m + 1)]
    have a := ab_mul2 _ _ _ _ (pb ratR.one one_nn (fun z μ => lq c (ix s z μ)) (fun _ _ => lq_un c _ uc) z p)
      (RadMom.ab_le ratR ratO _ _ _ (ab_exp (2 * m + 1) _ _ (xb (fun z μ => lq c (ix s z μ)) (fun _ _ => lq_un c _ uc))) (h1 (2 * m + 1)))
    rw [← e_norm] at a
    generalize ratR.add (expR ratR cfQ N1 X) (ratR.add ratR.one ratR.one) = b at a ⊢
    generalize cfQ (2 * m + 1) = x1 at a ⊢
    generalize pt s σ ratR.one (fun z μ => lq c (ix s z μ)) z p = x2 at a ⊢
    generalize PolyJensen.E ratR (Act s σ β (fun z μ => lq c (ix s z μ))) (2 * m + 1) = x3 at a ⊢
    rw [show ratR.mul x1 (ratR.mul x2 x3) = ratR.mul x2 (ratR.mul x1 x3) by lib_ring, show b = ratR.mul (ratR.mul (ratR.mul ratR.one ratR.one) ratR.one) b by lib_ring]
    exact a
  exact ⟨_, RadMom.ab_nn ratR ratO _ _ (k 0), k⟩

/-! ## the boxes -/

section
variable (L : Tr) (n : Nat) (g : Q) (σ : Tr → Nat × Nat → Q) (hg : ratO.le ratR.zero g) (hσ : ∀ z p, ab ratR ratO (σ z p) ratR.one)

/-- the insertion of the plaquette (z, p) at the time 0 in the box with t + 1 steps -/
abbrev qs (t : Nat) (z : Tr) (p : Nat × Nat) : Sq := qp (bx L t) (sg4 L σ (fun _ => no)) (b2 g) (z4 z 0) p

include hg hσ in
/-- **the mean of a spatial plaquette under the doubling of the time** -/
theorem pair_box (z : Tr) (hz : In L z) (p : Nat × Nat) (hp : p ∈ pl3) :
    Le (fun m => ratR.add (ratR.mul (qs L g σ (t1 n) z p m) (An L g σ (t1 n) m)) (An L g σ (t2 n) m))
      (fun m => ratR.add (qs L g σ (t2 n) z p m) (ratR.mul (An L g σ (t1 n) m) (An L g σ (t1 n) m))) ∧
    Le (fun m => ratR.add (qs L g σ (t2 n) z p m) (An L g σ (t2 n) m))
      (fun m => ratR.add (ratR.mul (qs L g σ (t1 n) z p m) (An L g σ (t1 n) m)) (ratR.mul (An L g σ (t1 n) m) (An L g σ (t1 n) m))) := by
  have c1 := ins_cl L (t1 n) g σ hg hσ z hz p hp
  have c2 := ins_cl L (t2 n) g σ hg hσ z hz p hp
  have a1 := ta_cl L g σ hg hσ (t1 n)
  have a2 := ta_cl L g σ hg hσ (t2 n)
  have b1 := an_bd L g σ hg hσ (t1 n)
  have q1 := qp_bd (bx L (t1 n)) (sg4 L σ (fun _ => no)) (BoxDbl.sg4_ab L σ hσ _) (b2 g) (BoxDbl.b2_nn g hg) (z4 z 0) ⟨hz.1, hz.2.1, hz.2.2, Nat.succ_pos _⟩ p (p6 p hp)
  have m1 := mul_cl _ _ _ _ c1 a1 q1 b1
  have m2 := mul_cl _ _ _ _ a1 a1 b1 b1
  constructor
  · refine le_tr _ _ _ _ (fun m => ?_) (add_cl _ _ _ _ m1 a2) (add_cl _ _ _ _ c2 m2)
    refine UVRec.of_cert ratR ratO _ _ _ (UVRec.to_sub ratR ratO _ _ (pair_tr L n g σ hσ z hz p hp m).1) ?_
    generalize ratR.mul (ia L (t1 n) g σ z p m) (ta' L g σ (t1 n) m) = x1
    generalize ia L (t2 n) g σ z p m = x2
    generalize ta' L g σ (t1 n) m = x3
    generalize ta' L g σ (t2 n) m = x4
    lib_ring
  · refine le_tr _ _ _ _ (fun m => ?_) (add_cl _ _ _ _ c2 a2) (add_cl _ _ _ _ m1 m2)
    refine UVRec.of_cert ratR ratO _ _ _ (UVRec.to_sub ratR ratO _ _ (pair_tr L n g σ hσ z hz p hp m).2) ?_
    generalize ratR.mul (ia L (t1 n) g σ z p m) (ta' L g σ (t1 n) m) = x1
    generalize ia L (t2 n) g σ z p m = x2
    generalize ta' L g σ (t1 n) m = x3
    generalize ta' L g σ (t2 n) m = x4
    lib_ring

include hg hσ in
/-- **with a bound of the loss** -/
theorem pair_eps (z : Tr) (hz : In L z) (p : Nat × Nat) (hp : p ∈ pl3) (ε : Q) (h : Le (sq (An L g σ (t1 n))) (cm (ratR.add ratR.one ε) (An L g σ (t2 n)))) :
    Le (fun m => ratR.mul (qs L g σ (t1 n) z p m) (An L g σ (t1 n) m)) (fun m => ratR.add (qs L g σ (t2 n) z p m) (ratR.mul ε (An L g σ (t2 n) m))) ∧
    Le (qs L g σ (t2 n) z p) (fun m => ratR.add (ratR.mul (qs L g σ (t1 n) z p m) (An L g σ (t1 n) m)) (ratR.mul ε (An L g σ (t2 n) m))) := by
  have q := pair_box L n g σ hg hσ z hz p hp
  have nz : Le (fun m => ratR.neg (An L g σ (t2 n) m)) (fun m => ratR.neg (An L g σ (t2 n) m)) := le_ref _
  constructor
  · refine le_cg _ _ _ _ (fun m => ?_) (fun m => ?_) (le_add _ _ _ _ (le_tran _ _ _ q.1 (le_add _ _ _ _ (le_ref (qs L g σ (t2 n) z p)) h)) nz)
    · generalize ratR.mul (qs L g σ (t1 n) z p m) (An L g σ (t1 n) m) = x1
      generalize An L g σ (t2 n) m = x2
      lib_ring
    · show ratR.add (ratR.add (qs L g σ (t2 n) z p m) (ratR.mul (ratR.add ratR.one ε) (An L g σ (t2 n) m))) (ratR.neg (An L g σ (t2 n) m)) = _
      generalize qs L g σ (t2 n) z p m = x1
      generalize An L g σ (t2 n) m = x2
      lib_ring
  · refine le_cg _ _ _ _ (fun m => ?_) (fun m => ?_) (le_add _ _ _ _ (le_tran _ _ _ q.2 (le_add _ _ _ _ (le_ref (fun m => ratR.mul (qs L g σ (t1 n) z p m) (An L g σ (t1 n) m))) h)) nz)
    · show ratR.add (ratR.add (qs L g σ (t2 n) z p m) (An L g σ (t2 n) m)) (ratR.neg (An L g σ (t2 n) m)) = qs L g σ (t2 n) z p m
      generalize qs L g σ (t2 n) z p m = x1
      generalize An L g σ (t2 n) m = x2
      lib_ring
    · show ratR.add (ratR.add (ratR.mul (qs L g σ (t1 n) z p m) (An L g σ (t1 n) m)) (ratR.mul (ratR.add ratR.one ε) (An L g σ (t2 n) m))) (ratR.neg (An L g σ (t2 n) m)) = _
      generalize ratR.mul (qs L g σ (t1 n) z p m) (An L g σ (t1 n) m) = x1
      generalize An L g σ (t2 n) m = x2
      lib_ring

end

/-- **the boxes after a closed one** -/
theorem mean_exp (g : Q) (hg : ratO.le ratR.zero g) (n : Nat) (h : ClosedCyc.Start g (n, n, n, n)) (j : Nat) (z : Tr) (hz : In (ExpCorr.sl (ClosedCyc.dn n j)) z)
    (p : Nat × Nat) (hp : p ∈ pl3) :
    Le (fun m => ratR.mul (qs (ExpCorr.sl (ClosedCyc.dn n j)) g FluxSwap.s0 (t1 (ClosedCyc.dn n j)) z p m) (An (ExpCorr.sl (ClosedCyc.dn n j)) g FluxSwap.s0 (t1 (ClosedCyc.dn n j)) m))
      (fun m => ratR.add (qs (ExpCorr.sl (ClosedCyc.dn n j)) g FluxSwap.s0 (t2 (ClosedCyc.dn n j)) z p m) (ratR.mul (ExpLoss.ep j) (An (ExpCorr.sl (ClosedCyc.dn n j)) g FluxSwap.s0 (t2 (ClosedCyc.dn n j)) m))) ∧
    Le (qs (ExpCorr.sl (ClosedCyc.dn n j)) g FluxSwap.s0 (t2 (ClosedCyc.dn n j)) z p)
      (fun m => ratR.add (ratR.mul (qs (ExpCorr.sl (ClosedCyc.dn n j)) g FluxSwap.s0 (t1 (ClosedCyc.dn n j)) z p m) (An (ExpCorr.sl (ClosedCyc.dn n j)) g FluxSwap.s0 (t1 (ClosedCyc.dn n j)) m))
        (ratR.mul (ExpLoss.ep j) (An (ExpCorr.sl (ClosedCyc.dn n j)) g FluxSwap.s0 (t2 (ClosedCyc.dn n j)) m))) :=
  pair_eps _ _ g FluxSwap.s0 hg FluxSwap.s0_ab z hz p hp (ExpLoss.ep j) (ExpCorr.time_of g (ClosedCyc.dn n j) (ExpLoss.ep j) (ExpLoss.exp_loss g hg n h j))

end PairBox

#print axioms PairBox.ins_dbl
#print axioms PairBox.pair_ker
#print axioms PairBox.pair_tr
#print axioms PairBox.qp_bd
#print axioms PairBox.pair_box
#print axioms PairBox.pair_eps
#print axioms PairBox.mean_exp
