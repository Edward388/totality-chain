/-
  ym/BoxDbl — T45, CL1-b3, step 4b, route 3, step 3-4d: the doubling of a side for the partition functions of the box.
  L = (L1, L2, L3) are the sides of a slice, n + 1 the number of time steps, β = 2 g, σ the signs of the spatial plaquettes.
    An, Cn     the partition functions of the box (L, n + 1) without and with the flux through the plane (0, 3)
    an_conv    An (n + m + 1)² ≤ An (2 n + 1) An (2 m + 1)      up to vanishing errors (ym/LimLe), for all signs σ
    an_dbl     An (4 n + 3) ≤ An (2 n + 1)²
    Entry      the entry condition of the repeated doubling for the partition functions
    ratio_lim  **if Entry holds with θ < θ', then after j doublings of the time side (1 − θ'^(2^j)) An ≤ (1 + θ'^(2^j)) Cn**
  No constant depends on the sides.  Entry is a hypothesis.  Lean 4 core only, no axioms.
-/
import ym.GSeq

namespace BoxDbl

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing SliceKer SliceFlux SliceTwist LatKer BoxKer StepAct TrunProd TrBox TrFlux LimLe GSeq BoxIter SliceIter
open TwistBox (St)
open RadMom (ab)
open ExpRat (cfQ)
open TimeLay (pr)
open YMChain (Pos)
open GBox (InS)

/-! ## more on sequences -/

theorem le_ev (a b : Sq) (h : ∃ m, ∀ i, ratO.le (a (m + i)) (b (m + i))) : Le a b := fun δ hδ => by
  obtain ⟨m, hm⟩ := h
  refine ⟨m, fun i => ?_⟩
  apply UVRec.of_sub ratR ratO
  refine ratO.le_trans _ _ _ (LimLe.add_nn _ _ (UVRec.to_sub ratR ratO _ _ (hm i)) hδ.1) (R2aAbs.leq ratR ratO _ _ ?_)
  lib_ring

theorem eq_ref (a : Sq) : Eq2 a a := fun δ hδ => ⟨0, fun i => by
  rw [show ratR.add (a (0 + i)) (ratR.neg (a (0 + i))) = ratR.zero by lib_ring]
  exact RadMom.ab_zero ratR ratO δ hδ.1⟩

theorem bd_const (c : Q) : Bd (fun _ => c) := by
  cases ratO.le_total ratR.zero c with
  | inl h => exact ⟨c, h, fun _ => ab_self c h⟩
  | inr h =>
    have h' : ratO.le ratR.zero (ratR.neg c) := by
      refine ratO.le_trans _ _ _ (UVRec.to_sub ratR ratO _ _ h) (R2aAbs.leq ratR ratO _ _ ?_)
      lib_ring
    refine ⟨ratR.neg c, h', fun _ => ?_⟩
    have a := ab_neg _ _ (ab_self _ h')
    rw [show ratR.neg (ratR.neg c) = c by lib_ring] at a
    exact a

theorem cl_const (c : Q) (a z : Sq) (h : Eq2 a z) (hz : Bd z) : Eq2 (fun m => ratR.mul c (a m)) (fun m => ratR.mul c (z m)) := mul_cl (fun _ => c) a (fun _ => c) z (eq_ref _) h (bd_const c) hz

/-- eventually exact inequalities pass to close sequences -/
theorem le_tr' (a b z w : Sq) (h : ∃ m, ∀ i, ratO.le (a (m + i)) (b (m + i))) (ha : Eq2 a z) (hb : Eq2 b w) : Le z w :=
  le_tran z a w (eq_ge a z ha) (le_tran a b w (le_ev a b h) (eq_le b w hb))

/-! ## the constants -/

theorem cf_pos (N : Nat) : Pos ratR ratO (cfQ N) := ⟨ExpRat.cfQ_nn N, fun e => by
  have h := fc_cf N
  rw [e] at h
  exact ExpRat.one_ne (h.symm.trans (by
    generalize fc N = a
    lib_ring))⟩

theorem pr_pos (c : Q) (hc : Pos ratR ratO c) : ∀ n, Pos ratR ratO (pr (fun _ => c) n)
  | 0 => one_pos
  | n + 1 => HomPos.pos_mul _ _ (pr_pos c hc n) hc

theorem swp (c p t : Q) : ratR.mul c (ratR.mul p t) = ratR.mul p (ratR.mul c t) := by lib_ring

section
variable (L : Tr) (g : Q) (σ : Tr → Nat × Nat → Q)

/-- 2 g -/
abbrev b2 (g : Q) : Q := ratR.mul g (ratR.add ratR.one ratR.one)

/-- the partition function of n + 1 time steps -/
def An (n : Nat) : Sq := zn (bx L n) (sg4 L σ (fun _ => no)) (b2 g)

/-- the same with the flux through the plane (0, 3) -/
def Cn (n : Nat) : Sq := zn (bx L n) (sg4 L σ (e0 L)) (b2 g)

/-- the kernel at the order of truncation of the index m -/
abbrev Vm (m : Nat) : MP := Vb L m g σ
abbrev Um (m : Nat) : MP := Ub L m g σ

theorem sg4_ab (hσ : ∀ z p, ab ratR ratO (σ z p) ratR.one) (ε : Nat → Nat → Bool) (z : St) (p : Nat × Nat) : ab ratR ratO (sg4 L σ ε z p) ratR.one := by
  unfold sg4
  cases Nat.beq p.2 3 with
  | true => exact ab_sg _
  | false => exact hσ _ _

/-- the traces -/
def ta' (n : Nat) : Sq := fun m => ratR.mul (pr (fun _ => cfQ (od m)) (n + 1)) (tr (Sl L) (kp (Sl L) (Vm L g σ m) n))
def tc' (n : Nat) : Sq := fun m => ratR.mul (pr (fun _ => cfQ (od m)) (n + 1 + 1)) (tr (Sl L) (cmp (Sl L) (Um L g σ m) (kp (Sl L) (Vm L g σ m) n)))

variable (hg : ratO.le ratR.zero g) (hσ : ∀ z p, ab ratR ratO (σ z p) ratR.one)

include hg in
theorem b2_nn : ratO.le ratR.zero (b2 g) := ratO.mul_nonneg _ _ hg LimLe.two_pos.1

include hg hσ in
theorem an_bd (n : Nat) : Bd (An L g σ n) := zn_bd _ _ (sg4_ab L σ hσ _) _ (b2_nn g hg)

include hg hσ in
theorem cn_bd (n : Nat) : Bd (Cn L g σ n) := zn_bd _ _ (sg4_ab L σ hσ _) _ (b2_nn g hg)

theorem eq_pt (a a' z : Sq) (e : ∀ m, a m = a' m) (h : Eq2 a z) : Eq2 a' z := fun δ hδ => by
  obtain ⟨m, hm⟩ := h δ hδ
  refine ⟨m, fun i => ?_⟩
  rw [← e]
  exact hm i

include hg hσ in
theorem ta_cl (n : Nat) : Eq2 (ta' L g σ n) (An L g σ n) :=
  eq_pt _ _ _ (fun m => congrArg (ratR.mul (pr (fun _ => cfQ (od m)) (n + 1))) (tr_plain L n (od m) g σ)) (tn_cl L n g hg σ hσ (fun _ => no) (fun _ => no_su _) (fun _ => no_flat _))

include hg hσ in
theorem tc_cl (n : Nat) : Eq2 (tc' L g σ n) (Cn L g σ (n + 1)) :=
  eq_pt _ _ _ (fun m => congrArg (ratR.mul (pr (fun _ => cfQ (od m)) (n + 1 + 1))) (tr_flux L n (od m) g σ)) (tn_cl L (n + 1) g hg σ hσ (e0 L) (e0_su L) (e0_flat L σ))

theorem vsy (m : Nat) : Sy (Sl L) (Vm L g σ m) := ker_sy _ _ _ g _ _ (ps_lt L σ) (ts_lt L)

/-! ## the time side for all signs -/

theorem sc_conv (p a b t t1 t2 : Q) (e : p = ratR.mul a b) (h : ratO.le (ratR.mul t t) (ratR.mul t1 t2)) :
    ratO.le (ratR.mul (ratR.mul p t) (ratR.mul p t)) (ratR.mul (ratR.mul (ratR.mul a a) t1) (ratR.mul (ratR.mul b b) t2)) := by
  rw [e]
  apply UVRec.of_sub ratR ratO
  refine ratO.le_trans _ _ _ (ratO.mul_nonneg _ _ (SphPos.sq0 (ratR.mul a b)) (UVRec.to_sub ratR ratO _ _ h)) (R2aAbs.leq ratR ratO _ _ ?_)
  lib_ring

include hg hσ in
/-- **log-convexity in the time side** -/
theorem an_conv (n k : Nat) : Le (fun m => ratR.mul (An L g σ (n + k + 1) m) (An L g σ (n + k + 1) m)) (fun m => ratR.mul (An L g σ (n + n + 1) m) (An L g σ (k + k + 1) m)) := by
  refine le_tr (fun m => ratR.mul (ta' L g σ (n + k + 1) m) (ta' L g σ (n + k + 1) m)) (fun m => ratR.mul (ta' L g σ (n + n + 1) m) (ta' L g σ (k + k + 1) m)) _ _ (fun m => ?_)
    (mul_cl _ _ _ _ (ta_cl L g σ hg hσ _) (ta_cl L g σ hg hσ _) (an_bd L g σ hg hσ _) (an_bd L g σ hg hσ _))
    (mul_cl _ _ _ _ (ta_cl L g σ hg hσ _) (ta_cl L g σ hg hσ _) (an_bd L g σ hg hσ _) (an_bd L g σ hg hσ _))
  have q := sc_conv (pr (fun _ => cfQ (od m)) (n + k + 1 + 1)) (pr (fun _ => cfQ (od m)) (n + 1)) (pr (fun _ => cfQ (od m)) (k + 1)) _ _ _
    (by rw [show n + k + 1 + 1 = n + 1 + (k + 1) by lib_nat, pr_add]) (log_conv (Sl L) (Vm L g σ m) (vsy L g σ m) n k)
  rw [← pr_add, ← pr_add, show n + 1 + (n + 1) = n + n + 1 + 1 by lib_nat, show k + 1 + (k + 1) = k + k + 1 + 1 by lib_nat] at q
  exact q

include hg hσ in
/-- **doubling of the time side** -/
theorem an_dbl (n : Nat) : Le (An L g σ (n + n + 1 + (n + n + 1) + 1)) (fun m => ratR.mul (An L g σ (n + n + 1) m) (An L g σ (n + n + 1) m)) := by
  refine le_tr (ta' L g σ (n + n + 1 + (n + n + 1) + 1)) (fun m => ratR.mul (ta' L g σ (n + n + 1) m) (ta' L g σ (n + n + 1) m)) _ _ (fun m => ?_)
    (ta_cl L g σ hg hσ _) (mul_cl _ _ _ _ (ta_cl L g σ hg hσ _) (ta_cl L g σ hg hσ _) (an_bd L g σ hg hσ _) (an_bd L g σ hg hσ _))
  show ratO.le (ratR.mul (pr (fun _ => cfQ (od m)) (n + n + 1 + (n + n + 1) + 1 + 1)) _) (ratR.mul (ratR.mul (pr (fun _ => cfQ (od m)) (n + n + 1 + 1)) _) (ratR.mul (pr (fun _ => cfQ (od m)) (n + n + 1 + 1)) _))
  rw [show n + n + 1 + (n + n + 1) + 1 + 1 = n + n + 1 + 1 + (n + n + 1 + 1) by lib_nat, pr_add]
  refine ratO.le_trans _ _ _ (LimLe.le_mulr _ _ _ (SphPos.sq0 _) (SliceDbl.tr_dbl (Sl L) (Vm L g σ m) (vsy L g σ m) n)) (R2aAbs.leq ratR ratO _ _ ?_)
  lib_ring

/-! ## the two flux sectors -/

/-- the sectors at 2 (r + 1) time steps -/
def Xa (r : Nat) : Sq := fun m => ratR.add (An L g σ (r + r + 1) m) (Cn L g σ (r + r + 1) m)
def Ya (r : Nat) : Sq := fun m => ratR.add (An L g σ (r + r + 1) m) (ratR.mul (ratR.neg ratR.one) (Cn L g σ (r + r + 1) m))

/-- the traces of the sectors, normalised -/
def xt (r : Nat) : Sq := fun m => ratR.mul (pr (fun _ => cfQ (od m)) (r + r + 1 + 1)) (X (Sl L) (Vm L g σ m) (Um L g σ m) r)
def yt (r : Nat) : Sq := fun m => ratR.mul (pr (fun _ => cfQ (od m)) (r + r + 1 + 1)) (Y (Sl L) (Vm L g σ m) (Um L g σ m) r)

include hg hσ in
theorem xt_cl (r : Nat) : Eq2 (xt L g σ r) (Xa L g σ r) :=
  eq_pt _ _ _ (fun m => by
    show ratR.add (ta' L g σ (r + r + 1) m) (tc' L g σ (r + r) m) = ratR.mul _ (ratR.add (tr (Sl L) (kp (Sl L) (Vm L g σ m) (r + r + 1))) (ratR.mul ratR.one (tr (Sl L) (cmp (Sl L) (Um L g σ m) (kp (Sl L) (Vm L g σ m) (r + r))))))
    unfold ta' tc'
    lib_ring) (add_cl _ _ _ _ (ta_cl L g σ hg hσ (r + r + 1)) (tc_cl L g σ hg hσ (r + r)))

include hg hσ in
theorem yt_cl (r : Nat) : Eq2 (yt L g σ r) (Ya L g σ r) :=
  eq_pt _ _ _ (fun m => by
    show ratR.add (ta' L g σ (r + r + 1) m) (ratR.mul (ratR.neg ratR.one) (tc' L g σ (r + r) m)) = ratR.mul _ (ratR.add (tr (Sl L) (kp (Sl L) (Vm L g σ m) (r + r + 1))) (ratR.mul (ratR.neg ratR.one) (tr (Sl L) (cmp (Sl L) (Um L g σ m) (kp (Sl L) (Vm L g σ m) (r + r))))))
    unfold ta' tc'
    lib_ring) (add_cl _ _ _ _ (ta_cl L g σ hg hσ (r + r + 1)) (cl_const _ _ _ (tc_cl L g σ hg hσ (r + r)) (cn_bd L g σ hg hσ _)))

include hg hσ in
theorem xa_bd (r : Nat) : Bd (Xa L g σ r) := bd_add _ _ (an_bd L g σ hg hσ _) (cn_bd L g σ hg hσ _)

include hg hσ in
theorem ya_bd (r : Nat) : Bd (Ya L g σ r) := bd_add _ _ (an_bd L g σ hg hσ _) (bd_mul _ _ (bd_const _) (cn_bd L g σ hg hσ _))

/-- the entry condition for the partition functions at 4 (r + 1) time steps -/
def Entry (θ : Q) (r : Nat) : Prop :=
  Le (fun m => ratR.mul (Ya L g σ (r + r + 1) m) (ratR.mul (Xa L g σ r m) (Xa L g σ r m))) (fun m => ratR.mul (ratR.add θ θ) (ratR.mul (Xa L g σ (r + r + 1) m) (Xa L g σ (r + r + 1) m)))

variable (hL : 1 < L.1 ∧ 1 < L.2.1 ∧ 1 < L.2.2)

include hL in
theorem xa_sq (r m : Nat) : ratO.le ratR.one (ratR.mul (Xa L g σ r m) (Xa L g σ r m)) := by
  have b : Big (bx L (r + r + 1)) := ⟨hL.1, hL.2.1, hL.2.2, Nat.succ_lt_succ (Nat.succ_pos _)⟩
  have p := zn_low _ b (sg4 L σ (fun _ => no)) (b2 g) m
  have q := zn_low _ b (sg4 L σ (e0 L)) (b2 g) m
  have x : ratO.le ratR.one (Xa L g σ r m) := by
    refine ratO.le_trans _ _ _ ?_ (ratO.add_le_add _ _ _ _ p (ratO.le_trans _ _ _ one_nn q))
    exact R2aAbs.leq ratR ratO _ _ (by lib_ring)
  exact mul_ge _ _ x x

include hg hσ hL in
/-- the entry condition passes to the traces, with any larger θ -/
theorem entry_tr (θ θ' : Q) (hθ : Pos ratR ratO (ratR.add θ' (ratR.neg θ))) (r : Nat) (h : Entry L g σ θ r) :
    ∃ m0, ∀ i, En (Sl L) (Vm L g σ (m0 + i)) (Um L g σ (m0 + i)) θ' r := by
  have c1 := mul_cl _ _ _ _ (yt_cl L g σ hg hσ (r + r + 1)) (mul_cl _ _ _ _ (xt_cl L g σ hg hσ r) (xt_cl L g σ hg hσ r) (xa_bd L g σ hg hσ r) (xa_bd L g σ hg hσ r))
    (ya_bd L g σ hg hσ _) (bd_mul _ _ (xa_bd L g σ hg hσ r) (xa_bd L g σ hg hσ r))
  have c2 := cl_const (ratR.add θ' θ') _ _ (mul_cl _ _ _ _ (xt_cl L g σ hg hσ (r + r + 1)) (xt_cl L g σ hg hσ (r + r + 1)) (xa_bd L g σ hg hσ _) (xa_bd L g σ hg hσ _))
    (bd_mul _ _ (xa_bd L g σ hg hσ (r + r + 1)) (xa_bd L g σ hg hσ (r + r + 1)))
  obtain ⟨m1, h1⟩ := le_tran _ _ _ (eq_le _ _ c1) h _ hθ
  obtain ⟨m2, h2⟩ := eq_ge _ _ c2 _ hθ
  refine ⟨m1 + m2, fun i => ?_⟩
  have p := h1 (m2 + i)
  have q := h2 (m1 + i)
  rw [← (two_ix m1 m2 i).1] at p
  rw [← (two_ix m1 m2 i).2] at q
  generalize m1 + m2 + i = m at p q ⊢
  have s := ratO.mul_nonneg _ _ (LimLe.add_nn _ _ hθ.1 hθ.1) (UVRec.to_sub ratR ratO _ _ (xa_sq L g σ hL (r + r + 1) m))
  have t := ratO.add_le_add _ _ _ _ (ratO.add_le_add _ _ _ _ p q) s
  have k : ratO.le (ratR.mul (yt L g σ (r + r + 1) m) (ratR.mul (xt L g σ r m) (xt L g σ r m))) (ratR.mul (ratR.add θ' θ') (ratR.mul (xt L g σ (r + r + 1) m) (xt L g σ (r + r + 1) m))) := by
    apply UVRec.of_sub ratR ratO
    refine ratO.le_trans _ _ _ (UVRec.to_sub ratR ratO _ _ t) (R2aAbs.leq ratR ratO _ _ ?_)
    show _ = _
    dsimp only
    lib_ring
  have a0 := pr_pos _ (cf_pos (od m)) (r + r + 1 + 1)
  have e : pr (fun _ => cfQ (od m)) (r + r + 1 + (r + r + 1) + 1 + 1) = ratR.mul (pr (fun _ => cfQ (od m)) (r + r + 1 + 1)) (pr (fun _ => cfQ (od m)) (r + r + 1 + 1)) := by
    rw [show r + r + 1 + (r + r + 1) + 1 + 1 = r + r + 1 + 1 + (r + r + 1 + 1) by lib_nat, pr_add]
  unfold yt xt at k
  rw [e] at k
  unfold En
  generalize pr (fun _ => cfQ (od m)) (r + r + 1 + 1) = a at k a0
  have aa := HomPos.pos_mul _ _ a0 a0
  refine DblStep.of_id _ _ _ _ (HomPos.pos_mul _ _ aa aa) ?_ (UVRec.to_sub ratR ratO _ _ k)
  lib_ring

include hg hσ hL in
/-- **repeated doubling of the time side for the ratio of the partition functions** -/
theorem ratio_lim (θ θ' : Q) (hθ : Pos ratR ratO (ratR.add θ' (ratR.neg θ))) (θ0 : ratO.le ratR.zero θ') (r : Nat) (h : Entry L g σ θ r) (j : Nat) :
    Le (fun m => ratR.mul (ratR.add ratR.one (ratR.neg (sqi θ' j))) (An L g σ (ri r j + ri r j + 1 + (ri r j + ri r j + 1) + 1) m))
      (fun m => ratR.mul (ratR.add ratR.one (sqi θ' j)) (Cn L g σ (ri r j + ri r j + 1 + (ri r j + ri r j + 1) + 1) m)) := by
  obtain ⟨m0, hm⟩ := entry_tr L g σ hg hσ hL θ θ' hθ r h
  refine le_tr' _ _ _ _ ⟨m0, fun i => ?_⟩ (cl_const _ _ _ (ta_cl L g σ hg hσ _) (an_bd L g σ hg hσ _)) (cl_const _ _ _ (tc_cl L g σ hg hσ _) (cn_bd L g σ hg hσ _))
  have a := box_ratio L (m0 + i) g σ θ' θ0 r (hm i) j
  have b := LimLe.le_mulr _ _ _ (pr_pos _ (cf_pos (od (m0 + i))) (ri r j + ri r j + 1 + (ri r j + ri r j + 1) + 1 + 1)).1 a
  refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) (ratO.le_trans _ _ _ b (R2aAbs.leq ratR ratO _ _ ?_))
  · exact swp _ _ _
  · exact (swp _ _ _).symm

end

end BoxDbl

#print axioms BoxDbl.le_tr'
#print axioms BoxDbl.pr_pos
#print axioms BoxDbl.an_conv
#print axioms BoxDbl.an_dbl
#print axioms BoxDbl.xt_cl
#print axioms BoxDbl.entry_tr
#print axioms BoxDbl.ratio_lim
