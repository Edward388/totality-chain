/-
  ym/SmallVol — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-8b2): the volume of the small fields of a block.
  The configuration is 1 on the first m links (the tree), x on the next j (the holonomies) and y on the last n; g = q(1 − ρ E) is the
  polynomial weight of ym/PolySg.
    prod_lo    1 − ρ Σ_i (1 − re p_i) ≤ Π_i (1 − ρ (1 − re p_i))
    small_vol  **Σ_y w(y) g(1, x, y) ≤ M' Z^r**,  Z = Σ_u w(u) (1 − ρ (1 − re u))^M a sum over one link, for every x, if r plaquettes
               p_1, …, p_r of the slice and links l_1, …, l_r among the last n are given with l_i once in p_i and in no later p_j
  With r = n this is the volume of a ball of radius about (ρ M)^(−1/2) in every one of the n links.  The list of plaquettes is a hypothesis
  here (Pe of ym/LinkVol); Z is not bounded here.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.LinkVol
import ym.GqPoly
import ym.TreeHol
import ym.HolLoss
import ym.SliceCut

namespace SmallVol

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (of_cert to_sub nn_add)
open TwistGap SheetSum GaussSum CellLoss FlatStep GroupMv PairCube CubeMono PolyInv SliceGp LinkInv PolyMap PolyLoss JointPoly
open SU2Char (cN)
open FlatLoss (join)
open SliceTK (jq_pn)
open GqPoly (dk one_sub pw_pn)
open LinkVol (s1 s1_at s1_ne vl_o Pe pf Z1)
open TreeHol (vl_jl vl_jr)
open SliceCut (pt3)
open PolySg (gq uq)

/-! ## the links of the block -/

theorem spl : ∀ m i : Nat, i < m ∨ ∃ d, i = m + d
  | 0, i => Or.inr ⟨i, (Nat.zero_add i).symm⟩
  | _ + 1, 0 => Or.inl (Nat.succ_pos _)
  | m + 1, i + 1 => by
    cases spl m i with
    | inl h => exact Or.inl (Nat.succ_lt_succ h)
    | inr h =>
      obtain ⟨d, e⟩ := h
      refine Or.inr ⟨d, ?_⟩
      rw [e, Nat.succ_add]

section
variable (n j m : Nat) (x : Cf ratR j)

theorem at_k (y : Cf ratR n) (k : Nat) : vl ratR (n + j + m) (pt3 n j m x y) (m + j + k) = vl ratR n y k :=
  (congrArg (vl ratR (n + j + m) (pt3 n j m x y)) (Nat.add_assoc m j k)).trans ((vl_jr (n + j) m _ _ (j + k)).trans (vl_jr n j x y k))

theorem mv_at (y : Cf ratR n) (k : Nat) (u : Un ratR) (h : k < n) :
    vl ratR (n + j + m) (pt3 n j m x ((cfG ratR n).mu y (s1 ratR n k u))) (m + j + k) = qm ratR (vl ratR (n + j + m) (pt3 n j m x y) (m + j + k)) u.1 := by
  rw [at_k, at_k, vl_mu, s1_at ratR u n k h]

theorem mv_ne (y : Cf ratR n) (k : Nat) (u : Un ratR) (i : Nat) (h : i ≠ m + j + k) :
    vl ratR (n + j + m) (pt3 n j m x ((cfG ratR n).mu y (s1 ratR n k u))) i = vl ratR (n + j + m) (pt3 n j m x y) i := by
  cases spl m i with
  | inl a => exact (vl_jl (n + j) m _ _ i a).trans (vl_jl (n + j) m _ _ i a).symm
  | inr a =>
    obtain ⟨d, e⟩ := a
    subst e
    refine (vl_jr (n + j) m _ _ d).trans (Eq.trans ?_ (vl_jr (n + j) m _ _ d).symm)
    cases spl j d with
    | inl b => exact (vl_jl n j _ _ d b).trans (vl_jl n j _ _ d b).symm
    | inr b =>
      obtain ⟨c, e⟩ := b
      subst e
      refine (vl_jr n j _ _ c).trans (Eq.trans ?_ (vl_jr n j _ _ c).symm)
      have hc : c ≠ k := fun q => h (by rw [q, Nat.add_assoc])
      rw [vl_mu, s1_ne ratR u n k c hc]
      exact RectStokes.qm_one ratR _
end

/-! ## the product -/

section
variable (ρ : Q) (ρ0 : ratO.le ratR.zero ρ) (ρ2 : ratO.le (ratR.add ρ ρ) ratR.one) (X : Nat → H4 Q) (ux : ∀ i, qn ratR (X i) = ratR.one)

/-- 1 − ρ (1 − t) -/
def f0 (t : Q) : Q := ratR.add ratR.one (ratR.neg (ratR.mul ρ (ratR.add ratR.one (ratR.neg t))))
/-- its power -/
def fM (M : Nat) (t : Q) : Q := PolyCut.pw ratR (f0 ρ t) M

include ux in
theorem pl_ge (p : Nat × Nat × Nat × Nat) : ratO.le ratR.zero (ratR.add ratR.one (pl ratR X p)) := by
  have uq : ∀ z : H4 Q, qn ratR z = ratR.one → qn ratR (qc ratR z) = ratR.one := fun z h => (RectStokes.qn_qc ratR z).trans h
  have um := RectStokes.un_mul ratR
  exact (TrunStep.wb _ (um _ _ (um _ _ (um _ _ (ux p.1) (ux p.2.1)) (uq _ (ux p.2.2.1))) (uq _ (ux p.2.2.2)))).1

include ρ0 ρ2 ux in
theorem f0_nn (p : Nat × Nat × Nat × Nat) : ratO.le ratR.zero (f0 ρ (pl ratR X p)) := by
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ ρ2) (ratO.mul_nonneg _ _ ρ0 (pl_ge X ux p))) ?_
  unfold f0
  generalize pl ratR X p = t
  lib_ring

include ρ0 ux in
theorem f0_le (p : Nat × Nat × Nat × Nat) : ratO.le (f0 ρ (pl ratR X p)) ratR.one := by
  refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ ρ0 (to_sub ratR ratO _ _ (ShiftCut.pl_le1 X ux p))) ?_
  unfold f0
  generalize pl ratR X p = t
  lib_ring

include ρ0 ρ2 ux in
/-- **the product and the sum** -/
theorem prod_lo : ∀ r : List (Nat × (Nat × Nat × Nat × Nat)), ratO.le ratR.zero (pf ratR (f0 ρ) X r) ∧ ratO.le (pf ratR (f0 ρ) X r) ratR.one ∧
    ratO.le (ratR.add ratR.one (ratR.neg (ratR.mul ρ (sm ratR (fun q => ratR.add ratR.one (ratR.neg (pl ratR X q.2))) r)))) (pf ratR (f0 ρ) X r)
  | [] => ⟨one_nn, ratO.le_refl _, of_cert ratR ratO _ _ _ (ratO.le_refl ratR.zero) (by
      show ratR.add ratR.one (ratR.neg (ratR.add ratR.one (ratR.neg (ratR.mul ρ ratR.zero)))) = ratR.zero
      lib_ring)⟩
  | q :: r => by
    obtain ⟨a, b, c⟩ := prod_lo r
    have p0 := f0_nn ρ ρ0 ρ2 X ux q.2
    have p1 := f0_le ρ ρ0 X ux q.2
    refine ⟨ratO.mul_nonneg _ _ p0 a, ?_, ?_⟩
    · refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ p1) (ratO.mul_nonneg _ _ p0 (to_sub ratR ratO _ _ b))) ?_
      show ratR.add ratR.one (ratR.neg (ratR.mul (f0 ρ (pl ratR X q.2)) (pf ratR (f0 ρ) X r))) = _
      generalize pf ratR (f0 ρ) X r = z
      generalize f0 ρ (pl ratR X q.2) = t
      lib_ring
    · refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ c) (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ p1) (to_sub ratR ratO _ _ b))) ?_
      show ratR.add (ratR.mul (f0 ρ (pl ratR X q.2)) (pf ratR (f0 ρ) X r)) (ratR.neg (ratR.add ratR.one (ratR.neg (ratR.mul ρ
        (ratR.add (ratR.add ratR.one (ratR.neg (pl ratR X q.2))) (sm ratR (fun q => ratR.add ratR.one (ratR.neg (pl ratR X q.2))) r)))))) = _
      generalize pf ratR (f0 ρ) X r = z
      generalize sm ratR (fun q => ratR.add ratR.one (ratR.neg (pl ratR X q.2))) r = s
      unfold f0
      generalize pl ratR X q.2 = t
      lib_ring

theorem pw_one : ∀ M, PolyCut.pw ratR ratR.one M = ratR.one
  | 0 => rfl
  | M + 1 => by
    show ratR.mul ratR.one (PolyCut.pw ratR ratR.one M) = ratR.one
    rw [pw_one M, ratR.one_mul]

theorem pw_mu (a b : Q) : ∀ M, PolyCut.pw ratR (ratR.mul a b) M = ratR.mul (PolyCut.pw ratR a M) (PolyCut.pw ratR b M)
  | 0 => (ratR.one_mul _).symm
  | M + 1 => by
    show ratR.mul (ratR.mul a b) (PolyCut.pw ratR (ratR.mul a b) M) = ratR.mul (ratR.mul a (PolyCut.pw ratR a M)) (ratR.mul b (PolyCut.pw ratR b M))
    rw [pw_mu a b M]
    generalize PolyCut.pw ratR a M = c
    generalize PolyCut.pw ratR b M = d
    lib_ring

theorem pw_pf (M : Nat) : ∀ r : List (Nat × (Nat × Nat × Nat × Nat)), PolyCut.pw ratR (pf ratR (f0 ρ) X r) M = pf ratR (fM ρ M) X r
  | [] => pw_one M
  | q :: r => by
    show PolyCut.pw ratR (ratR.mul (f0 ρ (pl ratR X q.2)) (pf ratR (f0 ρ) X r)) M = ratR.mul (PolyCut.pw ratR (f0 ρ (pl ratR X q.2)) M) (pf ratR (fM ρ M) X r)
    rw [pw_mu, pw_pf M r]
end

/-! ## the degree -/

theorem dk_mo (D : Nat) : ∀ a b, a ≤ b → dk D a ≤ dk D b := fun a b h => by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_add_left _ _)

section
variable (n : Nat) (ρ : Q) (M : Nat)

theorem fM_pn (D : Nat) (F : Cf ratR n → Q) (h : PN D n F) : PN (dk D M) n (fun z => fM ρ M (F z)) :=
  pw_pn n D _ (one_sub n D _ (pn_sc D n ρ _ (one_sub n D _ h))) M

theorem pl_pn (p : Nat × Nat × Nat × Nat) : PN 4 n (fun z => pl ratR (vl ratR n z) p) := by
  have c := jq_vl n
  exact jq_pn n 4 _ (jq_mu 3 1 n _ _ (jq_mu 2 1 n _ _ (jq_mu 1 1 n _ _ (c p.1) (c p.2.1)) (jq_qc 1 n _ (c p.2.2.1))) (jq_qc 1 n _ (c p.2.2.2))) 0

theorem pf_pn : ∀ r : List (Nat × (Nat × Nat × Nat × Nat)), PN (dk (dk 4 M) r.length) n (fun z => pf ratR (fM ρ M) (vl ratR n z) r)
  | [] => pn_c 0 ratR.one n
  | q :: r => pn_mu (dk 4 M) _ n _ _ (fM_pn n ρ M 4 _ (pl_pn n q.2)) (pf_pn r)

/-- the function of one link -/
theorem fM_pd : Pd (dk 4 M) (fun u : Un ratR => fM ρ M u.1.w) :=
  (fM_pn 1 ρ M 4 _ (pn_le 1 4 (by decide) 1 _ (jq_pn 1 1 _ (jq_vl 1 0) 0))).1 ()
end

/-! ## the volume -/

section
variable (n j m : Nat) (P : List (Nat × Nat × Nat × Nat)) (ρ : Q) (ρ0 : ratO.le ratR.zero ρ) (ρ2 : ratO.le (ratR.add ρ ρ) ratR.one)
  (hρ : ratO.le (ratR.mul ρ (ratR.add (cN ratR P.length) (cN ratR P.length))) ratR.one) (M M' : Nat)
variable (w1 : Un ratR → Q) (l1 : List (Un ratR)) (w0 : ∀ u, ratO.le ratR.zero (w1 u)) (w11 : sm ratR w1 l1 = ratR.one)
  (E : Nat) (hq : ∀ f, Pd E f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f)
variable (r : List (Nat × (Nat × Nat × Nat × Nat))) (hr : Pe n (m + j) r)
  (hs : ∀ h : Nat × Nat × Nat × Nat → Q, (∀ p, ratO.le ratR.zero (h p)) → ratO.le (sm ratR (fun q => h q.2) r) (sm ratR h P))
  (hE1 : dk 4 M ≤ E) (hE : dk (dk 4 M) r.length ≤ E)

include ρ0 ρ2 hs in
/-- the weight and the product -/
theorem uq_pf (z : Cf ratR (n + j + m)) : ratO.le (uq (n + j + m) P ρ z) (pf ratR (f0 ρ) (vl ratR (n + j + m) z) r) := by
  have ux := vl_un ratR (n + j + m) z
  have p := (prod_lo ρ ρ0 ρ2 (vl ratR (n + j + m) z) ux r).2.2
  have s := hs (fun p => ratR.add ratR.one (ratR.neg (pl ratR (vl ratR (n + j + m) z) p))) (fun p => to_sub ratR ratO _ _ (ShiftCut.pl_le1 _ ux p))
  have e : sm ratR (fun p => ratR.add ratR.one (ratR.neg (pl ratR (vl ratR (n + j + m) z) p))) P = SliceCut.df (n + j + m) P z := by
    refine (sm_ad ratR (fun _ => ratR.one) (fun p => ratR.neg (pl ratR (vl ratR (n + j + m) z) p)) P).trans ?_
    have a : sm ratR (fun p => ratR.neg (pl ratR (vl ratR (n + j + m) z) p)) P = ratR.neg (sm ratR (pl ratR (vl ratR (n + j + m) z)) P) := by
      refine (sm_cg ratR _ (fun p => ratR.mul (ratR.neg ratR.one) (pl ratR (vl ratR (n + j + m) z) p)) (fun p => ?_) P).trans ?_
      · generalize pl ratR (vl ratR (n + j + m) z) p = t
        lib_ring
      · rw [sm_sc]
        generalize sm ratR (pl ratR (vl ratR (n + j + m) z)) P = t
        lib_ring
    rw [a, FlatStep.sm_ct]
    unfold SliceCut.df
    generalize sm ratR (pl ratR (vl ratR (n + j + m) z)) P = t
    generalize cN ratR P.length = c
    lib_ring
  rw [e] at s
  refine ratO.le_trans _ _ _ ?_ p
  refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ ρ0 (to_sub ratR ratO _ _ s)) ?_
  unfold PolySg.uq
  generalize SliceCut.df (n + j + m) P z = t
  generalize sm ratR (fun q => ratR.add ratR.one (ratR.neg (pl ratR (vl ratR (n + j + m) z) q.2))) r = c
  lib_ring

include ρ0 ρ2 hρ w0 w11 hq hr hs hE1 hE in
/-- **the volume of the small fields of a block** -/
theorem small_vol (x : Cf ratR j) : ratO.le (I ratR (wn w1 n) (ln l1 n) (fun y => gq (n + j + m) P ρ M M' (pt3 n j m x y)))
    (ratR.mul (cN ratR M') (PolyCut.pw ratR (Z1 ratR w1 l1 (fM ρ M)) r.length)) := by
  have st : ∀ y, ratO.le (gq (n + j + m) P ρ M M' (pt3 n j m x y)) (ratR.mul (cN ratR M') (pf ratR (fM ρ M) (vl ratR (n + j + m) (pt3 n j m x y)) r)) := fun y => by
    have u0 := PolySg.uq_nn (n + j + m) P ρ ρ0 hρ (pt3 n j m x y)
    have u1 := PolySg.uq_le1 (n + j + m) P ρ ρ0 (pt3 n j m x y)
    have a := PolyCut.q_up ratR ratO one_nn _ u0 u1 M M'
    have b := PolyCut.pw_mo ratR ratO one_nn _ _ u0 (uq_pf n j m P ρ ρ0 ρ2 r hs (pt3 n j m x y)) M
    rw [pw_pf] at b
    exact ratO.le_trans _ _ _ a (ExpProdTail.mul_le_l ratR ratO _ (SU2CharExp.cN_nn ratR ratO one_nn M') b)
  have H := conf w1 l1 E hq n
  have pi := LinkVol.prod_int ratR n (m + j) w1 l1 w11 (fM ρ M) (hq _ (pd_le _ E hE1 _ (fM_pd ρ M))).1 (wn w1 n) (ln l1 n) (wn_one w1 l1 w11 n)
    (fun y => vl ratR (n + j + m) (pt3 n j m x y)) (fun y i => vl_un ratR _ _ i) (fun y k u hk => mv_at n j m x y k u hk) (fun y k u i hi => mv_ne n j m x y k u i hi)
    r hr (fun r' h' => (H _ (pn_le _ E (Nat.le_trans (dk_mo _ _ _ h') hE) n _
      (HolLoss.pn_joiny _ n j x _ (HolLoss.pn_joiny _ (n + j) m (cfG ratR m).on _ (pf_pn (n + j + m) ρ M r'))))).1)
  rw [← pi, ← I_c]
  exact sm_mo ratR ratO _ _ _ (fun y _ => ExpProdTail.mul_le_l ratR ratO _ (wn_nn w1 w0 n y) (st y))
end

end SmallVol

#print axioms SmallVol.mv_ne
#print axioms SmallVol.prod_lo
#print axioms SmallVol.pf_pn
#print axioms SmallVol.small_vol
