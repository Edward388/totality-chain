/-
  ym/TrIns — T45, CL1-b3 step 4b, route (1), step 13: a spatial plaquette inserted in the trace over the time steps and in the partition function.
  L is a time slice, n + 1 the number of time steps, wq the plaquette (z, p) of the slice as a polynomial in the links of the slice.
    ins_unroll  the trace of a product of kernels with a function w of the last slice inserted is one integral over all links
    int_w       two integrands with the same factor of size at most 1 and close second factors have close integrals
    w_val       the inserted function is the plaquette (z, p) of the box at the time 0
    ins_cl      **the normalised insertion GramCorr.av of the plaquette in the trace of n + 1 steps, and the insertion PlaqMean.qp of the
                same plaquette in the box with n + 1 time steps, have the same limit in the order of truncation**
  So the means of a spatial plaquette of the lattice are the means of a slice function under the transfer kernel, to which the exact
  identities of ym/PairMean apply.  The planes with a time direction are not treated here.  Lean 4 core only, no axioms.
-/
import ym.PlaqMean
import ym.PairMean

namespace TrIns

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP HaarGenI SphPos IntPos LinkOut SlabInt PermLink SliceKer SliceTwist LatKer Recode BoxKer StepAct Unroll TimeLay TrunProd TrBox TrFlux LimLe GSeq BoxIter
open TwistGap UnitAct IntStar
open TwistBox (St inc inc_lt rg rg_lt pls YL)
open LinkSign (sgB)
open RadMom (ab ab_add)
open ExpProdE (prodR sumR expR)
open LinkIntegral (pwR)
open ExpRat (cfQ)
open SU2Char (cN)
open GBox (nx InS nG ix C4 ccast Act pl pt act_ext lq_eq)
open GramCorr (av)
open PlaqMean (qp iP iP_val lk re4_cg)
open YMChain (Pos)
open BoxDbl (b2 Vm)

/-! ## elementary -/

theorem uc_ap : ∀ a b : Cf, UC a → UC b → UC (a ++ b)
  | [], _, _, hb => hb
  | σ :: a, b, ha, hb => fun τ hτ => by
    cases hτ with
    | head => exact ha σ (List.Mem.head _)
    | tail _ h => exact uc_ap a b (fun ρ hρ => ha ρ (List.Mem.tail _ hρ)) hb τ h

theorem al (a b c : Q) : ratR.add (ratR.mul a b) (ratR.neg (ratR.mul a c)) = ratR.mul a (ratR.add b (ratR.neg c)) := by lib_ring

theorem up1 (x y d : Q) (h : ratO.le (ratR.add x (ratR.neg y)) d) : ratO.le x (ratR.add y d) := by
  refine UVRec.of_cert ratR ratO _ _ _ (UVRec.to_sub ratR ratO _ _ h) ?_
  lib_ring

theorem dn1 (x y d : Q) (h : ratO.le x (ratR.add y d)) : ratO.le (ratR.add x (ratR.neg y)) d := by
  refine UVRec.of_cert ratR ratO _ _ _ (UVRec.to_sub ratR ratO _ _ h) ?_
  lib_ring

theorem up2 (x y d : Q) (h : ratO.le (ratR.neg (ratR.add x (ratR.neg y))) d) : ratO.le y (ratR.add x d) := by
  refine UVRec.of_cert ratR ratO _ _ _ (UVRec.to_sub ratR ratO _ _ h) ?_
  lib_ring

theorem dn2 (x y d : Q) (h : ratO.le y (ratR.add x d)) : ratO.le (ratR.neg (ratR.add x (ratR.neg y))) d := by
  refine UVRec.of_cert ratR ratO _ _ _ (UVRec.to_sub ratR ratO _ _ h) ?_
  lib_ring

theorem pw_ab (x b : Q) (h : ab ratR ratO x b) : ∀ k, ab ratR ratO (pwR ratR x k) (pwR ratR b k)
  | 0 => ab_self _ one_nn
  | k + 1 => ab_mul2 _ _ _ _ (pw_ab x b h k) h

theorem sum_ab (x : Nat → Q) (b : Q) (h : ∀ i, ab ratR ratO (x i) b) : ∀ n, ab ratR ratO (sumR ratR x n) (sumR ratR (fun _ => b) n)
  | 0 => ab_self _ (ratO.le_refl _)
  | n + 1 => ab_add ratR ratO _ _ _ _ (sum_ab x b h n) (h n)

/-- the constant of the insertion at the order N + 1 -/
theorem cf_st (N : Nat) : ratR.mul (cfQ (N + 1)) (cN ratR (N + 1)) = cfQ N := by
  have a := fc_cf N
  have b : ratR.mul (ratR.mul (cN ratR (N + 1)) (fc N)) (cfQ (N + 1)) = ratR.one := fc_cf (N + 1)
  generalize cfQ (N + 1) = x at b ⊢
  generalize cN ratR (N + 1) = c at b ⊢
  generalize cfQ N = y at a ⊢
  generalize fc N = f at a b
  refine Eq.trans (b := ratR.mul (ratR.mul x c) (ratR.mul f y)) ?_ (Eq.trans (b := ratR.mul (ratR.mul (ratR.mul c f) x) y) (by lib_ring) ?_)
  · rw [a]
    lib_ring
  · rw [b]
    lib_ring

/-- **a common factor of size at most 1** -/
theorem int_w (n : Nat) (F H : MP) (w f h : Cf → Q) (δ : Q)
    (hw : ∀ c : Cf, c.length = n → UC c → ab ratR ratO (w c) ratR.one)
    (hd : ∀ c : Cf, c.length = n → UC c → ab ratR ratO (ratR.add (f c) (ratR.neg (h c))) δ)
    (hF : ∀ c : Cf, c.length = n → UC c → evC SU2.N F c = ratR.mul (w c) (f c))
    (hH : ∀ c : Cf, c.length = n → UC c → evC SU2.N H c = ratR.mul (w c) (h c)) :
    ab ratR ratO (ratR.add (integN SU2 haarSU2 n F) (ratR.neg (integN SU2 haarSU2 n H))) δ := by
  have k : ∀ c : Cf, c.length = n → UC c → ab ratR ratO (ratR.add (evC SU2.N F c) (ratR.neg (evC SU2.N H c))) δ := fun c hc uc => by
    have q := ab_mul2 _ _ _ _ (hw c hc uc) (hd c hc uc)
    rw [ratR.one_mul, ← al, ← hF c hc uc, ← hH c hc uc] at q
    exact q
  exact ⟨dn1 _ _ _ (int_le_add n F H δ (fun c hc uc => up1 _ _ _ (k c hc uc).1)), dn2 _ _ _ (int_le_add n H F δ (fun c hc uc => up2 _ _ _ (k c hc uc).2))⟩

/-! ## the insertion in a product of kernels -/

section
variable (M S : Nat) (F : Nat → MP)

/-- w read in the last slice of a configuration of the trace -/
def Wx (n : Nat) (w : MP) : MP := rd (D M S n + S) [(D M S n, S), (D M S n, S)] w

theorem wx_val (n : Nat) (w : MP) (a x : Cf) (ha : a.length = D M S n) (hx : x.length = S) : evC SU2.N (Wx M S n w) (a ++ x) = evC SU2.N w (cat [x, x]) := by
  have g : ∀ e, gt (a ++ x) (D M S n + e) = gt x e := fun e => by
    have q := gt_hi a x e
    rw [ha] at q
    exact q
  exact rd_val w (a ++ x) _ ((LinkSign.len_app a x).trans (by rw [ha, hx])) [(D M S n, S), (D M S n, S)] [x, x] ⟨hx, fun e _ => g e, hx, fun e _ => g e, trivial⟩

/-- **the insertion as one integral over all links** -/
theorem ins_unroll (n : Nat) (w : MP) : tr S (mpMul w (kq M S F n)) = integN SU2 haarSU2 (D M S n + S) (mpMul (Wx M S n w) (Rt M S F n)) := by
  rw [int_iL S (D M S n)]
  refine int_eq S _ _ (fun x hx ux => ?_)
  rw [pk1 S _ x hx, evC_mul SU2, iL_mul (D M S n) _ _ x _ (fun u hu _ => wx_val M S n w u x hu hx), unroll M S F n x x hx hx ux ux]
  have e : evC SU2.N (iL (D M S n) (Rq M S F n)) (cat [x, x]) = evC SU2.N (iL (D M S n) (Rt M S F n)) x := by
    rw [iL_fz, iL_fz]
    refine int_eq _ _ _ (fun a ha _ => ?_)
    rw [fz_val _ _ a _ ha, fz_val _ _ a _ ha, rt_val M S F n a x ha hx]
    rfl
  rw [e]
  rfl

theorem tr_w (w A B : MP) (h : VE S A B) : tr S (mpMul w A) = tr S (mpMul w B) := tr_ext S _ _ (fun x y hx hy ux uy => by
  rw [evC_mul SU2, evC_mul SU2, h x y hx hy ux uy])

end

/-! ## the plaquette -/

section
variable (L : Tr) (n : Nat) (g : Q) (σ : Tr → Nat × Nat → Q)

/-- the spatial plaquette (z, p) in the links of the slice -/
def wq (z : Tr) (p : Nat × Nat) : MP := YL 2 ratR.one [pq L σ z p]

theorem p3 (p : Nat × Nat) (hp : p ∈ pl3) : p.1 < 3 ∧ p.2 < 3 :=
  pl3_all (fun p => p.1 < 3 ∧ p.2 < 3) ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ p hp

theorem p6 (p : Nat × Nat) (hp : p ∈ pl3) : p ∈ pls :=
  pl3_all (fun p => p ∈ pls) (List.Mem.head _) (List.Mem.tail _ (List.Mem.head _)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) p hp

theorem wq_val (z : Tr) (hz : In L z) (p : Nat × Nat) (hp : p ∈ pl3) (x : Cf) (hx : x.length = L.1 * L.2.1 * L.2.2 * 3) (ux : UC x) :
    evC SU2.N (wq L σ z p) (cat [x, x]) = ratR.mul (ratR.mul ratR.one (σ z p))
      (re4 (lq x (li L z p.1)) (lq x (li L (up3 L z p.1) p.2)) (lq x (li L (up3 L z p.2) p.1)) (lq x (li L z p.2))) := by
  have b := p3 p hp
  have l1 := li_lt L z p.1 hz b.1
  have l2 := li_lt L _ p.2 (up3_in L z hz p.1) b.2
  have l3 := li_lt L _ p.1 (up3_in L z hz p.2) b.1
  have l4 := li_lt L z p.2 hz b.2
  have q : ∀ d, d < L.1 * L.2.1 * L.2.2 * 3 → lq (cat [x, x]) d = lq x d := fun d hd => lq_lo x (x ++ []) d (by
    rw [hx]
    exact hd)
  have up : ∀ d, d < L.1 * L.2.1 * L.2.2 * 3 → d < (cat [x, x]).length := fun d hd => by
    show d < (x ++ (x ++ [])).length
    rw [LinkSign.len_app, hx]
    exact Nat.lt_of_lt_of_le hd (Nat.le_add_right _ _)
  have v : evC SU2.N (YL 2 ratR.one [pq L σ z p]) (cat [x, x]) = ss (tm ratR.one (lq (cat [x, x]))) [pq L σ z p] :=
    yl_val ratR.one (cat [x, x]) (uc_ap x (x ++ []) ux (uc_ap x [] ux uc_nil)) _ (fun e he => by
      cases he with
      | head => exact ⟨up _ l1, up _ l2, up _ l3, up _ l4⟩
      | tail _ h' => exact nomatch h')
  unfold wq
  rw [v, GBox.ss_one]
  exact congrArg (ratR.mul (ratR.mul ratR.one (σ z p))) (re4_cg (q _ l1) (q _ l2) (q _ l3) (q _ l4))

theorem sg_sp (ε : Nat → Nat → Bool) (z : Tr) (j : Nat) (p : Nat × Nat) (hp : p ∈ pl3) : sg4 L σ ε (z4 z j) p = σ z p :=
  pl3_all (fun p => sg4 L σ ε (z4 z j) p = σ z p) rfl rfl rfl p hp

/-- **the inserted function is the plaquette of the box at the time 0** -/
theorem w_val (z : Tr) (hz : In L z) (p : Nat × Nat) (hp : p ∈ pl3) (ε : Nat → Nat → Bool) (c : Cf)
    (hc : c.length = D (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) n + L.1 * L.2.1 * L.2.2 * 3) (uc : UC c) :
    evC SU2.N (Wx (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) n (wq L σ z p)) c = pt (bx L n) (sg4 L σ ε) ratR.one (uc4 L n c) (z4 z 0) p := by
  obtain ⟨a, x, e, ha, hx, _, ux⟩ := split (D (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) n) (L.1 * L.2.1 * L.2.2 * 3) c hc uc
  have b := p3 p hp
  have q : ∀ y μ, In L y → μ < 3 → lq x (li L y μ) = uc4 L n c (z4 y 0) μ := fun y μ hy hμ => by
    have hl := li_lt L y μ hy hμ
    have l := (cT L n).lt (z4 y 0, μ) ⟨⟨hy.1, hy.2.1, hy.2.2, Nat.succ_pos n⟩, Nat.lt_succ_of_lt hμ⟩
    unfold uc4
    refine lq_eq c x _ _ (by rw [hc]; exact l) (by rw [hx]; exact hl) ?_
    rw [en_x L n y n 0 rfl μ hμ, ← d_eq, e]
    have g := gt_hi a x (li L y μ)
    rw [ha] at g
    exact g
  have v : evC SU2.N (Wx (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) n (wq L σ z p)) c = evC SU2.N (wq L σ z p) (cat [x, x]) := by
    rw [e]
    exact wx_val _ _ n (wq L σ z p) a x ha hx
  rw [v, wq_val L σ z hz p hp x hx ux]
  show _ = ratR.mul (ratR.mul ratR.one (sg4 L σ ε (z4 z 0) p)) (re4 (uc4 L n c (z4 z 0) p.1) (uc4 L n c (nx (bx L n) (z4 z 0) p.1) p.2) (uc4 L n c (nx (bx L n) (z4 z 0) p.2) p.1) (uc4 L n c (z4 z 0) p.2))
  rw [sg_sp L σ ε z 0 p hp, show nx (bx L n) (z4 z 0) p.1 = z4 (up3 L z p.1) 0 from nx3 L (n + 1) z 0 p.1 b.1, show nx (bx L n) (z4 z 0) p.2 = z4 (up3 L z p.2) 0 from nx3 L (n + 1) z 0 p.2 b.2,
    q z p.1 hz b.1, q _ p.2 (up3_in L z hz p.1) b.2, q _ p.1 (up3_in L z hz p.2) b.1, q z p.2 hz b.2]

variable (hg : ratO.le ratR.zero g) (hσ : ∀ z p, ab ratR ratO (σ z p) ratR.one)

/-- the normalised insertion in the trace of n + 1 steps -/
def ia (z : Tr) (p : Nat × Nat) : Sq := fun m => ratR.mul (pr (fun _ => cfQ (od m)) (n + 1)) (av (Sl L) (kp (Sl L) (Vm L g σ m) n) (wq L σ z p))

set_option maxHeartbeats 2000000 in
include hg hσ in
/-- **the insertion of a spatial plaquette in the trace and in the box** -/
theorem ins_cl (z : Tr) (hz : In L z) (p : Nat × Nat) (hp : p ∈ pl3) :
    Eq2 (ia L n g σ z p) (qp (bx L n) (sg4 L σ (fun _ => no)) (b2 g) (z4 z 0) p) := fun δ hδ => by
  obtain ⟨e, he, e2⟩ := half δ hδ
  have b0 := by_nn L g hg σ hσ
  have X0 : ratO.le ratR.zero (sumR ratR (fun _ => bY L g) (n + 1)) := ExpProdTail.sumR_nn ratR ratO _ (fun _ => b0) (n + 1)
  obtain ⟨N0, h0⟩ := TruncErr.T_small (bY L g) e (to_nn _ b0) (to_nn e he.1) he.2 n
  obtain ⟨N1, h1⟩ := ExpSmall.tail_small (sumR ratR (fun _ => bY L g) (n + 1)) e (to_nn _ X0) (to_nn e he.1) he.2
  refine ⟨N0 + N1, fun i => ?_⟩
  have t0 : ratO.le (Er (od (N0 + N1 + i)) (n + 1) (fun _ => bY L g)) e := by
    have a := h0 (N0 + (N1 + N1) + (i + i) + 2)
    rw [show N0 + (N0 + (N1 + N1) + (i + i) + 2) = od (N0 + N1 + i) by
      show _ = 2 * (N0 + N1 + i) + 2
      lib_nat] at a
    exact a
  have t1 : ratO.le (ratR.mul (cfQ (od (N0 + N1 + i))) (pwR ratR (sumR ratR (fun _ => bY L g) (n + 1)) (od (N0 + N1 + i)))) e := by
    have a := (h1 (N1 + (N0 + N0) + (i + i) + 2)).2
    rw [show N1 + (N1 + (N0 + N0) + (i + i) + 2) = od (N0 + N1 + i) by
      show _ = 2 * (N0 + N1 + i) + 2
      lib_nat, ExpRat.et_eq] at a
    exact a
  generalize N0 + N1 + i = m at t0 t1 ⊢
  have hz4 : InS (bx L n) (z4 z 0) := ⟨hz.1, hz.2.1, hz.2.2, Nat.succ_pos n⟩
  obtain ⟨H, hH, hv⟩ := recode_ex (ccast (nB L n) (C4 (bx L n))) (cT L n) (iP (bx L n) (sg4 L σ (fun _ => no)) (b2 g) m [lk (bx L n) (sg4 L σ (fun _ => no)) (z4 z 0) p])
  have r := int_w (D (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) n + L.1 * L.2.1 * L.2.2 * 3)
    (mpMul (mpC (pr (fun _ => cfQ (od m)) (n + 1))) (mpMul (Wx (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) n (wq L σ z p)) (Rt (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) (FB L n (od m) g σ (fun _ => no)) n))) H
    (fun c => pt (bx L n) (sg4 L σ (fun _ => no)) ratR.one (uc4 L n c) (z4 z 0) p)
    (fun c => prodR ratR cfQ (od m) (fun k => Yj L n g σ (fun _ => no) (uc4 L n c) (n - k)) (n + 1))
    (fun c => expR ratR cfQ (2 * m + 1) (Act (bx L n) (sg4 L σ (fun _ => no)) (b2 g) (uc4 L n c))) (ratR.add e e)
    (fun c _ uc => by
      have a := ab_mul2 _ _ _ _ (ab_mul2 _ _ _ _ (ab_self _ one_nn) (BoxDbl.sg4_ab L σ hσ (fun _ => no) (z4 z 0) p))
        (re4_ab (uc4 L n c (z4 z 0) p.1) (uc4 L n c (nx (bx L n) (z4 z 0) p.1) p.2) (uc4 L n c (nx (bx L n) (z4 z 0) p.2) p.1) (uc4 L n c (z4 z 0) p.2) (lq_un c _ uc) (lq_un c _ uc) (lq_un c _ uc) (lq_un c _ uc))
      rw [show ratR.mul (ratR.mul ratR.one ratR.one) ratR.one = ratR.one by lib_ring] at a
      exact a)
    (fun c _ uc => by
      have xb : ∀ k, ab ratR ratO (Yj L n g σ (fun _ => no) (uc4 L n c) (n - k)) (bY L g) := fun k => yj_ab L n g hg σ hσ _ _ (fun z μ => lq_un c _ uc) (n - k)
      have s := step_act L n g σ (fun _ => no) (uc4 L n c) (fun k => Yj L n g σ (fun _ => no) (uc4 L n c) (n - k)) (fun k j e => by
        show Yj L n g σ (fun _ => no) (uc4 L n c) (n - k) = _
        rw [sub_of n k j e])
      have p1 := RadMom.ab_le ratR ratO _ _ _ (prod_close (od m) (n + 1) _ (fun _ => bY L g) xb) t0
      have p2 := RadMom.ab_le ratR ratO _ _ _ (ab_mul2 _ _ _ _ (ab_self _ (ExpRat.cfQ_nn (od m))) (pw_ab _ _ (sum_ab _ _ xb (n + 1)) (od m))) t1
      have q := ab_add ratR ratO _ _ _ _ p1 p2
      unfold Er at q
      rw [s] at q
      have l : expR ratR cfQ (od m) (Act (bx L n) (sg4 L σ (fun _ => no)) (b2 g) (uc4 L n c)) =
        ratR.add (expR ratR cfQ (2 * m + 1) (Act (bx L n) (sg4 L σ (fun _ => no)) (b2 g) (uc4 L n c))) (ratR.mul (cfQ (od m)) (pwR ratR (Act (bx L n) (sg4 L σ (fun _ => no)) (b2 g) (uc4 L n c)) (od m))) := rfl
      rw [l] at q
      revert q
      generalize prodR ratR cfQ (od m) (fun k => Yj L n g σ (fun _ => no) (uc4 L n c) (n - k)) (n + 1) = x1
      generalize expR ratR cfQ (2 * m + 1) (Act (bx L n) (sg4 L σ (fun _ => no)) (b2 g) (uc4 L n c)) = x2
      generalize ratR.mul (cfQ (od m)) (pwR ratR (Act (bx L n) (sg4 L σ (fun _ => no)) (b2 g) (uc4 L n c)) (od m)) = x3
      intro q
      rw [show ratR.add x1 (ratR.neg x2) = ratR.add (ratR.add x1 (ratR.neg (ratR.add x2 x3))) x3 by lib_ring]
      exact q)
    (fun c hc uc => by
      rw [TrBox.ev_sc, evC_mul SU2, w_val L n σ z hz p hp (fun _ => no) c hc uc, rt_box L n (od m) g σ (fun _ => no) (fun _ => no_su _) (fun _ => no_flat _) c hc uc, ← pr_norm]
      generalize pr (fun _ => cfQ (od m)) (n + 1) = x1
      generalize pt (bx L n) (sg4 L σ (fun _ => no)) ratR.one (uc4 L n c) (z4 z 0) p = x2
      generalize pr (fun k => PolyJensen.E ratR (Yj L n g σ (fun _ => no) (uc4 L n c) (n - k)) (od m)) (n + 1) = x3
      show ratR.mul x1 (ratR.mul x2 x3) = ratR.mul x2 (ratR.mul x1 x3)
      lib_ring)
    (fun c hc uc => by
      obtain ⟨c', hc', uc', hk, ev⟩ := hv c hc uc
      have b := TwistBox.pls_lt p (p6 p hp)
      have u : ∀ y μ, InS (bx L n) y → μ < 4 → lq c' (ix (bx L n) y μ) = uc4 L n c y μ := fun y μ hy hμ => by
        refine lq_eq c c' _ _ ?_ ?_ (hk (y, μ) ⟨hy, hμ⟩).symm
        · rw [hc]
          exact (cT L n).lt (y, μ) ⟨hy, hμ⟩
        · rw [hc', ← nB L n]
          exact GBox.ix_lt _ y μ hy hμ
      have a1 : Act (bx L n) (sg4 L σ (fun _ => no)) (b2 g) (fun z μ => lq c' (ix (bx L n) z μ)) = Act (bx L n) (sg4 L σ (fun _ => no)) (b2 g) (uc4 L n c) := act_ext _ _ _ _ _ u
      have a2 : pt (bx L n) (sg4 L σ (fun _ => no)) ratR.one (fun z μ => lq c' (ix (bx L n) z μ)) (z4 z 0) p = pt (bx L n) (sg4 L σ (fun _ => no)) ratR.one (uc4 L n c) (z4 z 0) p :=
        congrArg (ratR.mul (ratR.mul ratR.one (sg4 L σ (fun _ => no) (z4 z 0) p))) (re4_cg (u _ p.1 hz4 b.1) (u _ p.2 (GBox.nx_in _ _ hz4 _) b.2) (u _ p.1 (GBox.nx_in _ _ hz4 _) b.1) (u _ p.2 hz4 b.2))
      rw [ev, iP_val (bx L n) _ (b2 g) m (z4 z 0) hz4 p (p6 p hp) c' (hc'.trans (nB L n).symm) uc', a1, a2, ← e_norm,
        show ratR.mul (cfQ (od m)) (cN ratR (od m)) = cfQ (2 * m + 1) from cf_st (2 * m + 1)]
      generalize cfQ (2 * m + 1) = x1
      generalize pt (bx L n) (sg4 L σ (fun _ => no)) ratR.one (uc4 L n c) (z4 z 0) p = x2
      generalize PolyJensen.E ratR (Act (bx L n) (sg4 L σ (fun _ => no)) (b2 g) (uc4 L n c)) (2 * m + 1) = x3
      lib_ring)
  have s1 : integN SU2 haarSU2 (D (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) n + L.1 * L.2.1 * L.2.2 * 3)
      (mpMul (mpC (pr (fun _ => cfQ (od m)) (n + 1))) (mpMul (Wx (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) n (wq L σ z p)) (Rt (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) (FB L n (od m) g σ (fun _ => no)) n))) =
      ia L n g σ z p m := by
    refine (HaarGenE.integN_smul SU2 haarSU2 _ _ _).trans (congrArg (ratR.mul (pr (fun _ => cfQ (od m)) (n + 1))) ?_)
    rw [← ins_unroll]
    exact tr_w _ _ _ _ (kq_plain (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) _ _ n (fun _ _ => step_no _ _ (od m) g _ _))
  have s2 : integN SU2 haarSU2 (D (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) n + L.1 * L.2.1 * L.2.2 * 3) H = qp (bx L n) (sg4 L σ (fun _ => no)) (b2 g) (z4 z 0) p m := by
    unfold qp
    rw [nB L n]
    exact hH
  rw [s1, s2, e2] at r
  exact r

end

end TrIns

#print axioms TrIns.cf_st
#print axioms TrIns.int_w
#print axioms TrIns.ins_unroll
#print axioms TrIns.wq_val
#print axioms TrIns.w_val
#print axioms TrIns.ins_cl
