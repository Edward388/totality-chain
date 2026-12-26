/-
  ym/TimeIns — T45, CL1-b3 step 4b and CL3, route (1), step 17: a time plaquette inserted in the trace over the time steps and in the box.
  L is a time slice, r + 2 the number of time steps, (z, μ) a link of the slice, and the plaquette is the one in the plane (μ, 3) at (z, 0).
    tr_rt      the trace of a product of kernels as one integral over all links
    step_box   the values of a step of the box: its weight and its time plaquettes
    rt_ins     the integrand with the plaquette inserted in the first step is the plaquette times the integrand of the trace
    tkw_tr     the trace with the inserted step is the trace of the kernel StepIns.kw against the powers of the step kernel
    tins_cl    **the normalised trace of the inserted kernel against r + 1 steps, and the insertion PlaqMean.qp of the time plaquette in the
               box with r + 2 time steps, have the same limit in the order of truncation**
  With ym/TrIns every plane is now covered.  Lean 4 core only, no axioms.
-/
import ym.TrIns
import ym.StepIns

namespace TimeIns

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
open PlaqMean (qp iP iP_val lk re4_cg)
open YMChain (Pos)
open BoxDbl (b2 Vm)
open StepIns (tw tw_val kw)
open TrIns (int_w cf_st pw_ab sum_ab)

section
variable (M S : Nat) (F : Nat → MP)

/-- the trace as one integral -/
theorem tr_rt (n : Nat) : tr S (kq M S F n) = integN SU2 haarSU2 (D M S n + S) (Rt M S F n) := by
  rw [int_iL S (D M S n)]
  refine int_eq S _ _ (fun x hx ux => ?_)
  rw [pk1 S _ x hx, unroll M S F n x x hx hx ux ux, iL_fz, iL_fz]
  refine int_eq _ _ _ (fun a ha _ => ?_)
  rw [fz_val _ _ a _ ha, fz_val _ _ a _ ha, rt_val M S F n a x ha hx]
  rfl

end

theorem p_mem : ∀ μ, μ < 3 → (μ, 3) ∈ pls :=
  lt3 (fun μ => (μ, 3) ∈ pls) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))

theorem pr_xt (a b : Nat → Q) : ∀ n, (∀ k, k < n → a k = b k) → pr a n = pr b n
  | 0, _ => rfl
  | n + 1, h => by
    show ratR.mul (pr a n) (a n) = ratR.mul (pr b n) (b n)
    rw [pr_xt a b n (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

/-- one factor inserted in a product at the last place -/
theorem pr_ins (a : Nat → Q) (P : Q) (n : Nat) : pr (fun k => ratR.mul (cond (Nat.beq (n - k) 0) P ratR.one) (a k)) (n + 1) = ratR.mul P (pr a (n + 1)) := by
  show ratR.mul (pr (fun k => ratR.mul (cond (Nat.beq (n - k) 0) P ratR.one) (a k)) n) (ratR.mul (cond (Nat.beq (n - n) 0) P ratR.one) (a n)) = ratR.mul P (ratR.mul (pr a n) (a n))
  rw [pr_xt _ a n (fun k hk => by
    obtain ⟨e, he⟩ := LibNatSub.le_ex (show k + 1 ≤ n from hk)
    rw [sub_of n k (e + 1) (by rw [he]; lib_nat)]
    exact ratR.one_mul _), sub_of n n 0 rfl]
  show ratR.mul (pr a n) (ratR.mul P (a n)) = _
  generalize pr a n = x
  generalize a n = y
  lib_ring

theorem cat3 (t x y : Cf) : cat [t, x, y] = t ++ (x ++ y) := by
  show t ++ (x ++ (y ++ [])) = _
  rw [apnil]

theorem ci (b : Bool) (A B : MP) (P e : Q) (c : Cf) (h : b = true → evC SU2.N (mpMul A B) c = ratR.mul P e) (h' : evC SU2.N B c = e) :
    evC SU2.N (cond b (mpMul A B) B) c = ratR.mul (cond b P ratR.one) e := by
  cases b with
  | true => exact h rfl
  | false => exact h'.trans (ratR.one_mul e).symm

section
variable (L : Tr) (n N : Nat) (g : Q) (σ : Tr → Nat × Nat → Q)

/-- the time plaquette over the link (z, μ) -/
def tz (z : Tr) (μ : Nat) : Nat × Nat × Nat := (li L z μ, si L z, si L (up3 L z μ))

/-- the steps with the plaquette inserted in the first one -/
def FI (τ : Nat × Nat × Nat) (k : Nat) : MP :=
  cond (Nat.beq (n - k) 0) (mpMul (tw (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) τ) (FB L n N g σ (fun _ => no) k)) (FB L n N g σ (fun _ => no) k)

theorem tz_lt (z : Tr) (hz : In L z) (μ : Nat) (hμ : μ < 3) : (tz L z μ).1 < L.1 * L.2.1 * L.2.2 * 3 ∧ (tz L z μ).2.1 < L.1 * L.2.1 * L.2.2 ∧ (tz L z μ).2.2 < L.1 * L.2.1 * L.2.2 :=
  ⟨li_lt L z μ hz hμ, si_lt L z hz, si_lt L _ (up3_in L z hz μ)⟩

/-- **the values of one step of the box** -/
theorem step_box (c : Cf) (hc : c.length = D (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) n + L.1 * L.2.1 * L.2.2 * 3) (k j : Nat) (e : k + j = n) (t x y : Cf)
    (ht : t.length = L.1 * L.2.1 * L.2.2) (hx : x.length = L.1 * L.2.1 * L.2.2 * 3) (hy : y.length = L.1 * L.2.1 * L.2.2 * 3) (ut : UC t) (ux : UC x) (uy : UC y)
    (gt1 : ∀ i, i < L.1 * L.2.1 * L.2.2 → gt t i = gt c (j * (L.1 * L.2.1 * L.2.2) + i))
    (gt2 : ∀ i, i < L.1 * L.2.1 * L.2.2 * 3 → gt x i = gt c ((n + 1) * (L.1 * L.2.1 * L.2.2) + k * (L.1 * L.2.1 * L.2.2 * 3) + i))
    (gt3 : ∀ e, inc (n + 1) j + e = n → ∀ i, i < L.1 * L.2.1 * L.2.2 * 3 → gt y i = gt c ((n + 1) * (L.1 * L.2.1 * L.2.2) + e * (L.1 * L.2.1 * L.2.2 * 3) + i)) :
    evC SU2.N (FB L n N g σ (fun _ => no) k) (cat [t, x, y]) = PolyJensen.E ratR (Yj L n g σ (fun _ => no) (uc4 L n c) (n - k)) N ∧
      ∀ z μ, In L z → μ < 3 → re4 (lq x (tz L z μ).1) (lq t (tz L z μ).2.2) (lq y (tz L z μ).1) (lq t (tz L z μ).2.1) = pl (bx L n) (uc4 L n c) (z4 z j) μ 3 := by
  have hj : j < n + 1 := by
    rw [← e]
    exact Nat.lt_succ_of_le (Nat.le_add_left j k)
  have hj' := inc_lt (n + 1) j hj
  obtain ⟨e', he'⟩ := LibNatSub.le_ex (Nat.le_of_lt_succ hj')
  have qx : ∀ (i k' : Nat) (v : Cf), k' + i = n → v.length = L.1 * L.2.1 * L.2.2 * 3 → (∀ d, d < L.1 * L.2.1 * L.2.2 * 3 → gt v d = gt c ((n + 1) * (L.1 * L.2.1 * L.2.2) + k' * (L.1 * L.2.1 * L.2.2 * 3) + d)) →
      ∀ z μ, In L z → μ < 3 → lq v (li L z μ) = uc4 L n c (z4 z i) μ := fun i k' v hk hv hgt z μ hz hμ => by
    have hi : i < n + 1 := by
      rw [← hk]
      exact Nat.lt_succ_of_le (Nat.le_add_left i k')
    have l := (cT L n).lt (z4 z i, μ) ⟨⟨hz.1, hz.2.1, hz.2.2, hi⟩, Nat.lt_succ_of_lt hμ⟩
    unfold uc4
    refine lq_eq c v _ _ (by rw [hc]; exact l) (by rw [hv]; exact li_lt L z μ hz hμ) ?_
    rw [en_x L n z k' i hk μ hμ]
    exact (hgt _ (li_lt L z μ hz hμ)).symm
  have qt : ∀ z, In L z → lq t (si L z) = uc4 L n c (z4 z j) 3 := fun z hz => by
    have l := (cT L n).lt (z4 z j, 3) ⟨⟨hz.1, hz.2.1, hz.2.2, hj⟩, show 3 < 4 by decide⟩
    unfold uc4
    refine lq_eq c t _ _ (by rw [hc]; exact l) (by rw [ht]; exact si_lt L z hz) ?_
    rw [en_t L n z j]
    exact (gt1 _ (si_lt L z hz)).symm
  have hx4 := qx j k x e hx gt2
  have hy4 := qx (inc (n + 1) j) e' y (by rw [Nat.add_comm]; exact he'.symm) hy (gt3 e' he'.symm)
  refine ⟨?_, fun z μ hz hμ => ?_⟩
  · show evC SU2.N (Fe (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) N g (Ps L σ) (Ts L) ((fun _ => no) (n - k))) (cat [t, x, y]) = PolyJensen.E ratR (Yj L n g σ (fun _ => no) (uc4 L n c) (n - k)) N
    rw [sub_of n k j e, step_val (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) N g (Ps L σ) (Ts L) (ps_lt L σ) (ts_lt L) no (no_su _) (no_flat _) t x y ht hx hy ut ux uy,
      sp_eq L n g σ (uc4 L n c) j (lq x) hx4, sp_eq L n g σ (uc4 L n c) (inc (n + 1) j) (lq y) hy4, st_eq L n g (fun _ => no) (uc4 L n c) j t x y hx4 hy4 qt]
    rfl
  · show re4 (lq x (li L z μ)) (lq t (si L (up3 L z μ))) (lq y (li L z μ)) (lq t (si L z)) = re4 (uc4 L n c (z4 z j) μ) (uc4 L n c (nx (bx L n) (z4 z j) μ) 3) (uc4 L n c (z4 z (inc (n + 1) j)) μ) (uc4 L n c (z4 z j) 3)
    rw [hx4 z μ hz hμ, hy4 z μ hz hμ, qt z hz, qt _ (up3_in L z hz μ), show nx (bx L n) (z4 z j) μ = z4 (up3 L z μ) j from nx3 L (n + 1) z j μ hμ]

set_option maxHeartbeats 2000000 in
/-- **the integrand with the inserted plaquette** -/
theorem rt_ins (z : Tr) (hz : In L z) (μ : Nat) (hμ : μ < 3) (c : Cf) (hc : c.length = D (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) n + L.1 * L.2.1 * L.2.2 * 3) (uc : UC c) :
    evC SU2.N (Rt (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) (FI L n N g σ (tz L z μ)) n) c =
      ratR.mul (pt (bx L n) (sg4 L σ (fun _ => no)) ratR.one (uc4 L n c) (z4 z 0) (μ, 3)) (pr (fun k => PolyJensen.E ratR (Yj L n g σ (fun _ => no) (uc4 L n c) (n - k)) N) (n + 1)) := by
  rw [← pr_ins]
  refine lay_val (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) _ n c hc uc _ (fun k j e t x y ht hx hy ut ux uy gt1 gt2 gt3 => ?_)
  obtain ⟨v, w⟩ := step_box L n N g σ c hc k j e t x y ht hx hy ut ux uy gt1 gt2 gt3
  have s := sub_of n k j e
  unfold FI
  refine ci _ _ _ _ _ _ (fun hb => ?_) v
  cases j with
  | succ j =>
    rw [s] at hb
    exact Bool.noConfusion hb
  | zero =>
    rw [evC_mul SU2, v, cat3, tw_val (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) (tz L z μ) (tz_lt L z hz μ hμ) t x y ht hx hy ut ux uy, w z μ hz hμ]
    rfl

end

section
variable (L : Tr) (r : Nat) (g : Q) (σ : Tr → Nat × Nat → Q)

/-- the kernel of one step with the plaquette inserted -/
def Wm (m : Nat) (z : Tr) (μ : Nat) : MP := kw (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) (od m) g (Ps L σ) (Ts L) (tz L z μ)

theorem fe_no (N : Nat) (t x y : Cf) (ht : t.length = L.1 * L.2.1 * L.2.2) (hx : x.length = L.1 * L.2.1 * L.2.2 * 3) (hy : y.length = L.1 * L.2.1 * L.2.2 * 3) (ut : UC t) (ux : UC x) (uy : UC y) :
    evC SU2.N (Fe (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) N g (Ps L σ) (Ts L) no) (cat [t, x, y]) = evC SU2.N (Fk (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) N g (Ps L σ) (Ts L)) (t ++ (x ++ y)) := by
  rw [step_val _ _ N g (Ps L σ) (Ts L) (ps_lt L σ) (ts_lt L) no (no_su _) (no_flat _) t x y ht hx hy ut ux uy, act_val _ _ N g (Ps L σ) (Ts L) (ps_lt L σ) (ts_lt L) t x y ht hx hy ut ux uy]
  refine congrArg (fun q => PolyJensen.E ratR (ratR.add _ (ratR.add _ q)) N) (ss_ext _ _ _ (fun τ _ => ?_))
  exact congrArg (ratR.mul (ratR.mul g (ratR.add ratR.one ratR.one))) (ratR.one_mul _)

set_option maxHeartbeats 2000000 in
/-- **the trace with the inserted step** -/
theorem tkw_tr (m : Nat) (z : Tr) (μ : Nat) : tr (L.1 * L.2.1 * L.2.2 * 3) (kq (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) (FI L (r + 1) (od m) g σ (tz L z μ)) (r + 1)) =
    tr (Sl L) (cmp (Sl L) (Wm L g σ m z μ) (kp (Sl L) (Vm L g σ m) r)) := by
  refine tr_ext _ _ _ (cmp_ext _ _ _ _ _ ?_ (kq_plain (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) _ _ r (fun k hk => ?_)))
  · have e : FI L (r + 1) (od m) g σ (tz L z μ) (r + 1) = mpMul (tw (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) (tz L z μ)) (Fe (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) (od m) g (Ps L σ) (Ts L) no) := by
      unfold FI
      rw [sub_of (r + 1) (r + 1) 0 rfl]
      rfl
    rw [e]
    intro x y hx hy ux uy
    unfold Wm kw
    refine iL_ext _ _ _ _ _ (fun t ht ut => ?_)
    have q := fe_no L g σ (od m) t x y ht hx hy ut ux uy
    have cc : t ++ cat [x, y] = cat [t, x, y] := rfl
    rw [cc, evC_mul SU2, evC_mul SU2, q, cat3]
  · obtain ⟨e, he⟩ := LibNatSub.le_ex hk
    have e1 : FI L (r + 1) (od m) g σ (tz L z μ) k = Fe (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) (od m) g (Ps L σ) (Ts L) no := by
      unfold FI
      rw [sub_of (r + 1) k (e + 1) (by rw [he]; rfl)]
      rfl
    rw [e1]
    exact step_no _ _ (od m) g _ _

variable (hg : ratO.le ratR.zero g) (hσ : ∀ z p, ab ratR ratO (σ z p) ratR.one)

/-- the normalised insertion in the trace of r + 2 steps -/
def ita (z : Tr) (μ : Nat) : Sq := fun m => ratR.mul (pr (fun _ => cfQ (od m)) (r + 1 + 1)) (tr (Sl L) (cmp (Sl L) (Wm L g σ m z μ) (kp (Sl L) (Vm L g σ m) r)))

set_option maxHeartbeats 2000000 in
include hg hσ in
/-- **the insertion of a time plaquette in the trace and in the box** -/
theorem tins_cl (z : Tr) (hz : In L z) (μ : Nat) (hμ : μ < 3) :
    Eq2 (ita L r g σ z μ) (qp (bx L (r + 1)) (sg4 L σ (fun _ => no)) (b2 g) (z4 z 0) (μ, 3)) := fun δ hδ => by
  have s0 : ∀ m, integN SU2 haarSU2 (D (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) (r + 1) + L.1 * L.2.1 * L.2.2 * 3)
      (mpMul (mpC (pr (fun _ => cfQ (od m)) (r + 1 + 1))) (Rt (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) (FI L (r + 1) (od m) g σ (tz L z μ)) (r + 1))) = ita L r g σ z μ m := fun m => by
    refine (HaarGenE.integN_smul SU2 haarSU2 _ _ _).trans (congrArg (ratR.mul (pr (fun _ => cfQ (od m)) (r + 1 + 1))) ?_)
    rw [← tr_rt]
    exact tkw_tr L r g σ m z μ
  generalize ita L r g σ z μ = X at s0 ⊢
  revert s0
  generalize r + 1 = n
  intro s0
  have hp := p_mem μ hμ
  generalize hpp : (μ, 3) = p at hp ⊢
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
  have rr := int_w (D (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) n + L.1 * L.2.1 * L.2.2 * 3)
    (mpMul (mpC (pr (fun _ => cfQ (od m)) (n + 1))) (Rt (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) (FI L n (od m) g σ (tz L z μ)) n)) H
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
      rw [TrBox.ev_sc, rt_ins L n (od m) g σ z hz μ hμ c hc uc, hpp, ← pr_norm]
      generalize pr (fun _ => cfQ (od m)) (n + 1) = x1
      generalize pt (bx L n) (sg4 L σ (fun _ => no)) ratR.one (uc4 L n c) (z4 z 0) p = x2
      generalize pr (fun k => PolyJensen.E ratR (Yj L n g σ (fun _ => no) (uc4 L n c) (n - k)) (od m)) (n + 1) = x3
      show ratR.mul x1 (ratR.mul x2 x3) = ratR.mul x2 (ratR.mul x1 x3)
      lib_ring)
    (fun c hc uc => by
      obtain ⟨c', hc', uc', hk, ev⟩ := hv c hc uc
      have b := TwistBox.pls_lt p hp
      have u : ∀ y μ, InS (bx L n) y → μ < 4 → lq c' (ix (bx L n) y μ) = uc4 L n c y μ := fun y μ hy hμ => by
        refine lq_eq c c' _ _ ?_ ?_ (hk (y, μ) ⟨hy, hμ⟩).symm
        · rw [hc]
          exact (cT L n).lt (y, μ) ⟨hy, hμ⟩
        · rw [hc', ← nB L n]
          exact GBox.ix_lt _ y μ hy hμ
      have a1 : Act (bx L n) (sg4 L σ (fun _ => no)) (b2 g) (fun z μ => lq c' (ix (bx L n) z μ)) = Act (bx L n) (sg4 L σ (fun _ => no)) (b2 g) (uc4 L n c) := act_ext _ _ _ _ _ u
      have a2 : pt (bx L n) (sg4 L σ (fun _ => no)) ratR.one (fun z μ => lq c' (ix (bx L n) z μ)) (z4 z 0) p = pt (bx L n) (sg4 L σ (fun _ => no)) ratR.one (uc4 L n c) (z4 z 0) p :=
        congrArg (ratR.mul (ratR.mul ratR.one (sg4 L σ (fun _ => no) (z4 z 0) p))) (re4_cg (u _ p.1 hz4 b.1) (u _ p.2 (GBox.nx_in _ _ hz4 _) b.2) (u _ p.1 (GBox.nx_in _ _ hz4 _) b.1) (u _ p.2 hz4 b.2))
      rw [ev, iP_val (bx L n) _ (b2 g) m (z4 z 0) hz4 p hp c' (hc'.trans (nB L n).symm) uc', a1, a2, ← e_norm,
        show ratR.mul (cfQ (od m)) (cN ratR (od m)) = cfQ (2 * m + 1) from cf_st (2 * m + 1)]
      generalize cfQ (2 * m + 1) = x1
      generalize pt (bx L n) (sg4 L σ (fun _ => no)) ratR.one (uc4 L n c) (z4 z 0) p = x2
      generalize PolyJensen.E ratR (Act (bx L n) (sg4 L σ (fun _ => no)) (b2 g) (uc4 L n c)) (2 * m + 1) = x3
      lib_ring)
  have s2 : integN SU2 haarSU2 (D (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) n + L.1 * L.2.1 * L.2.2 * 3) H = qp (bx L n) (sg4 L σ (fun _ => no)) (b2 g) (z4 z 0) p m := by
    unfold qp
    rw [nB L n]
    exact hH
  rw [s0, s2, e2] at rr
  exact rr

end

end TimeIns

#print axioms TimeIns.tr_rt
#print axioms TimeIns.step_box
#print axioms TimeIns.rt_ins
#print axioms TimeIns.tkw_tr
#print axioms TimeIns.tins_cl
