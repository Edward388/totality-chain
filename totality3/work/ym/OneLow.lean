/-
  ym/OneLow — T45, CL1-b2x, step 3: the partition function of the box with the twist of the single plane (1,2) from below.
    int_le      ∫ F' ≤ ∫ F when F' at c is at most F at V·c for every configuration c of unit quaternions
    tan_pt      the tangent of the truncated exponential of even order, at rational numbers
    act_sum     β Σ_p s_p w_p(V·U) ≥ β P − 8β Σ (1 − w_l(U)), w_l = (1 + re U_l)/2, over the links of all plaquettes
    one_low     **E_N(βP (1 − 96/(4j+98))) M_j^L ≤ N! Z(β)**, P plaquettes, L links, M_j = ∫ w^(2(j+23)) of polynomial size in 1/j
  The minimal action of this box is 0, so there is no loss like the 2/3 of ym/TwoUp.  No certificates: only values at unit
  configurations.  Lean 4 core only, no axioms.
-/
import ym.BgPlaq
import ym.TwoUp
import ym.WilPart

namespace OneLow

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.PartH Open.YangMillsC.RatORing HaarGenP HaarGenI IntPos UnitAct LeftInv BgPlaq
open SphPos hiding nP
open Open.YangMillsC.HaarScale (Lsub)
open GaussQuat (qL)
open LinkGauge (plqS)
open PlaqAlg PlaqCert PlaqW TwistGap SheetSum TwistBox RpPlaq RpTwist BoxFlux RpLim LinkW LinkTri WilPart
open LinkIntegral (pwR)
open TwoUp (ee ev_nn)

/-! ## the integral after the shift -/

theorem mom_mono (P P' : MP) (hP : MPIdent.VarsLt 4 P) (hP' : MPIdent.VarsLt 4 P') (h : ∀ ρ, n4 ρ = ratR.one → ratO.le (evP ρ P') (evP ρ P)) :
    ratO.le (momP P') (momP P) := by
  apply UVRec.of_sub ratR ratO
  rw [← momP_neg_add]
  refine sph_pos _ (MPIdent.vl_app hP (MPIdent.vl_scale _ (m := []) (fun _ k => nomatch k) hP')) (fun ρ hρ => ?_)
  rw [ev_neg_add]
  exact UVRec.to_sub ratR ratO _ _ (h ρ hρ)

theorem int_le (V : Nat → Nat → Q) (hV : ∀ b, n4 (V b) = ratR.one) : ∀ (n i : Nat) (F F' : MP),
    (∀ rs : List (Nat → Q), rs.length = n → UL rs → ratO.le (evC SU2.N F' (cf rs)) (evC SU2.N F (cf (mv V i rs)))) →
    ratO.le (integN SU2 haarSU2 n F') (integN SU2 haarSU2 n F)
  | 0, i, F, F', h => by
    rw [integN_zeroC, integN_zeroC]
    exact h [] rfl (fun _ k => nomatch k)
  | n + 1, i, F, F', h => by
    rw [integN_succ, integN_succ]
    refine int_le V hV n (i + 1) (partC SU2 haarSU2 F) (partC SU2 haarSU2 F') (fun rs hl hu => ?_)
    rw [ev_partC SU2 haarSU2 HaarOKSU2.haar_ok, ev_partC SU2 haarSU2 HaarOKSU2.haar_ok]
    have vA : MPIdent.VarsLt 4 (subst quatSub (specH SU2.N (restV SU2 (cf (mv V (i + 1) rs))) F)) := MPIdent.vl_subst MPIdent.vl_quat _
    have r := mom_rot (V i) (hV i) _ vA
    have g : ratO.le (momP (subst quatSub (specH SU2.N (restV SU2 (cf rs)) F')))
        (momP (subst (Lsub (qL ratR (V i 0) (V i 1) (V i 2) (V i 3))) (subst quatSub (specH SU2.N (restV SU2 (cf (mv V (i + 1) rs))) F)))) := by
      refine mom_mono _ _ (MPIdent.vl_subst (fun k => HaarInv.vl_L _ k) _) (MPIdent.vl_subst MPIdent.vl_quat _) (fun ρ hρ => ?_)
      rw [evP_subst ρ (Lsub _)]
      have t := h (ρ :: rs) (congrArg Nat.succ hl) (fun σ hσ => by
        cases hσ with
        | head => exact hρ
        | tail _ k => exact hu σ k)
      refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (ev_part F' ρ (cf rs))) (ratO.le_trans _ _ _ t (R2aAbs.leq ratR ratO _ _ ?_))
      exact (ev_part F (lm (V i) ρ) (cf (mv V (i + 1) rs))).symm
    exact ratO.le_trans _ _ _ g (R2aAbs.leq ratR ratO _ _ r)

/-! ## scalar facts -/

/-- **the tangent of the truncated exponential** -/
theorem tan_pt (y a : Q) (m : Nat) : ratO.le (ratR.add (PolyJensen.E ratR a (2 * m + 2))
      (ratR.mul (SU2Char.cN ratR (2 * m + 2)) (ratR.mul (ratR.add y (ratR.neg a)) (PolyJensen.E ratR a (2 * m + 1))))) (PolyJensen.E ratR y (2 * m + 2)) := by
  apply UVRec.of_sub ratR ratO
  exact PolyJensen.tangent_E ratR (fun _ : Unit → Q => True) (fun f : Unit → Q => ∀ u, ratO.le ratR.zero (f u))
    (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial) (fun _ => trivial)
    (fun f g e h u => by rw [← e u]; exact h u) (fun f g h h' u => UVRec.nn_add ratR ratO _ _ (h u) (h' u))
    (fun f _ u => sq0 (f u)) (fun _ => y) (fun _ => a) trivial trivial m ()

/-- 0 ≤ x ≤ 1 -/
def U01 (x : Q) : Prop := ratO.le ratR.zero x ∧ ratO.le x ratR.one

theorem u_mul (x y : Q) (hx : U01 x) (hy : U01 y) : U01 (ratR.mul x y) :=
  ⟨ratO.mul_nonneg _ _ hx.1 hy.1, UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ (UVRec.to_sub ratR ratO _ _ hx.2)
    (ratO.mul_nonneg _ _ hx.1 (UVRec.to_sub ratR ratO _ _ hy.2))) (by lib_ring)⟩

theorem u_one : U01 ratR.one := ⟨one_nn, ratO.le_refl _⟩

theorem u_pw (x : Q) (hx : U01 x) : ∀ n, U01 (pwR ratR x n)
  | 0 => u_one
  | n + 1 => u_mul _ _ (u_pw x hx n) hx

/-! ## the link weights at a unit configuration -/

section
variable (k : Nat)

/-- the certified integral over the links of the box, used here for its algebra only -/
abbrev HB := HaarGenE.haarGen SU2 haarSU2 HaarOKSU2.haar_ok (nL k)

theorem wl_val (c : List (Nat → Q)) (b : Nat) (hb : b < c.length) (h : UC c) :
    evC SU2.N (wL 2 b) c = ratR.mul LinkWSU2.hq (ratR.add ratR.one (lq c b).w) := by
  have r := rep_link c b hb h
  show evP (valOf 8 c) (wL 2 b) = _
  rw [ev_wL]
  have t : rtr 2 (Lv (valOf 8 c) 2 b) = ratR.add (lq c b).w (lq c b).w := by
    unfold rtr Lv
    rw [sQ2, r.e00, r.e11]
  rw [t, LinkWSU2.n2]
  unfold LinkWSU2.hq four
  generalize ki 2 = z
  generalize (lq c b).w = w
  lib_ring

theorem wl_u (c : List (Nat → Q)) (b : Nat) (hb : b < c.length) (h : UC c) : U01 (evC SU2.N (wL 2 b) c) := by
  have a := TwoUp.un_ab (lq c b) (lq_un c b h)
  rw [wl_val c b hb h]
  have n1 := ratO.mul_nonneg _ _ LinkWSU2.hq_nn (TwoUp.one_add _ a)
  have n2 := ratO.mul_nonneg _ _ LinkWSU2.hq_nn (UVRec.to_sub ratR ratO _ _ a.1)
  refine ⟨n1, UVRec.of_cert ratR ratO _ _ _ n2 ?_⟩
  generalize (lq c b).w = w
  refine Eq.trans (b := ratR.add (ratR.add LinkWSU2.hq LinkWSU2.hq) (ratR.neg (ratR.mul LinkWSU2.hq (ratR.add ratR.one w)))) (by rw [LinkWSU2.hq2]) ?_
  generalize LinkWSU2.hq = q
  lib_ring

/-- the product weight Q -/
def Qw (j : Nat) : MP := PeakProd.Pq ratR ratO (HB k) (qL SU2 haarSU2 HaarOKSU2.haar_ok (nL k) j) (nL k)

theorem pq_u (j : Nat) (c : List (Nat → Q)) (hl : c.length = nL k) (h : UC c) : ∀ n, n ≤ nL k →
    U01 ((HB k).ev (PeakProd.Pq ratR ratO (HB k) (qL SU2 haarSU2 HaarOKSU2.haar_ok (nL k) j) n) c)
  | 0, _ => by
    have e : (HB k).ev (PeakProd.Pq ratR ratO (HB k) (qL SU2 haarSU2 HaarOKSU2.haar_ok (nL k) j) 0) c = ratR.one := (HB k).ev_const ratR.one c
    rw [e]
    exact u_one
  | n + 1, hn => by
    have e := (HB k).ev_mul (PeakProd.Pq ratR ratO (HB k) (qL SU2 haarSU2 HaarOKSU2.haar_ok (nL k) j) n) (qL SU2 haarSU2 HaarOKSU2.haar_ok (nL k) j n) c
    have e2 : (HB k).ev (qL SU2 haarSU2 HaarOKSU2.haar_ok (nL k) j n) c = pwR ratR (evC SU2.N (wL 2 n) c) j := JensenHaar.ev_pw ratR ratO (HB k) (wL 2 n) c j
    show U01 ((HB k).ev ((HB k).mul (PeakProd.Pq ratR ratO (HB k) (qL SU2 haarSU2 HaarOKSU2.haar_ok (nL k) j) n) (qL SU2 haarSU2 HaarOKSU2.haar_ok (nL k) j n)) c)
    rw [e, e2]
    exact u_mul _ _ (pq_u j c hl h n (Nat.le_of_succ_le hn)) (u_pw _ (wl_u c n (by rw [hl]; exact hn) h) j)

/-! ## the action -/

/-- the plaquettes without their signs -/
def ns (l : List (Q × Nat × Nat × Nat × Nat)) : List (Nat × Nat × Nat × Nat) := l.map (fun e => e.2)

theorem sl_lks (f : Nat → Q) : ∀ l : List (Q × Nat × Nat × Nat × Nat),
    sl f (lks (ns l)) = sl (fun e => ratR.add (ratR.add (ratR.add (f e.2.1) (f e.2.2.1)) (f e.2.2.2.1)) (f e.2.2.2.2)) l
  | [] => rfl
  | e :: l => by
    show ratR.add (f e.2.1) (ratR.add (f e.2.2.1) (ratR.add (f e.2.2.2.1) (ratR.add (f e.2.2.2.2) (sl f (lks (ns l)))))) =
      ratR.add (ratR.add (ratR.add (ratR.add (f e.2.1) (f e.2.2.1)) (f e.2.2.2.1)) (f e.2.2.2.2)) (sl (fun e => ratR.add (ratR.add (ratR.add (f e.2.1) (f e.2.2.1)) (f e.2.2.2.1)) (f e.2.2.2.2)) l)
    rw [sl_lks f l]
    generalize sl _ l = x
    lib_ring

theorem sl_plq (s : St → Nat × Nat → Q) (f : Q × Nat × Nat × Nat × Nat → Q) :
    sl f (plqS s k) = SS k (fun z p => f (s z p, idx k z p.1, idx k (up k z p.1) p.2, idx k (up k z p.2) p.1, idx k z p.2)) := by
  unfold plqS SS
  rw [sl_fm]
  refine sl_ext _ _ _ (fun z _ => ?_)
  rw [sl_fm]
  exact sl_ext _ _ _ (fun p _ => sl_one _ _)

theorem sl_len {A : Type} : ∀ l : List A, sl (fun _ => ratR.one) l = SU2Char.cN ratR l.length
  | [] => rfl
  | _ :: l => by
    show ratR.add ratR.one (sl (fun _ => ratR.one) l) = ratR.add ratR.one (SU2Char.cN ratR l.length)
    rw [sl_len l]

theorem ns_len : ∀ l, (ns l).length = l.length
  | [] => rfl
  | _ :: l => congrArg Nat.succ (ns_len l)

theorem ns_mem (q : Nat × Nat × Nat × Nat) : ∀ l, q ∈ ns l → ∃ e, e ∈ l ∧ e.2 = q
  | [], h => nomatch h
  | a :: l, h => by
    cases h with
    | head => exact ⟨a, List.Mem.head _, rfl⟩
    | tail _ h =>
      obtain ⟨e, he, r⟩ := ns_mem q l h
      exact ⟨e, List.Mem.tail _ he, r⟩

/-- the links of all plaquettes, with repetition -/
def LS : List Nat := lks (ns (plqS (sg F1) k))

theorem ls_len : SU2Char.cN ratR (LS k).length = ratR.mul (SU2Char.cN ratR 4) (nP k) := by
  unfold LS
  rw [lks_len, SU2CharExp.cN_mul]
  refine congrArg (ratR.mul (SU2Char.cN ratR 4)) ?_
  rw [ns_len, ← sl_len]
  exact sl_plq k (sg F1) (fun _ => ratR.one)

theorem ls_lt : ∀ l, l ∈ LS k → l < nL k := by
  refine lks_lt (nL k) _ (fun q hq => ?_)
  obtain ⟨e, he, r⟩ := ns_mem q _ hq
  rw [← r]
  exact LinkGauge.plqS_lt (sg F1) k e he

/-- the weighted sum over the links -/
theorem ev_sumW (a : Q) (c : List (Nat → Q)) : ∀ l : List Nat, (HB k).ev (PeakProd.sumW ratR ratO (HB k) (wL 2) a l) c =
    ratR.mul a (sl (fun b => ratR.add ratR.one (ratR.neg (evC SU2.N (wL 2 b) c))) l)
  | [] => by
    refine ((HB k).ev_const ratR.zero c).trans ?_
    show ratR.zero = ratR.mul a ratR.zero
    lib_ring
  | b :: l => by
    have a1 := (HB k).ev_add ((HB k).mul ((HB k).const a) (PeakProd.cm ratR ratO (HB k) (wL 2 b))) (PeakProd.sumW ratR ratO (HB k) (wL 2) a l) c
    have a2 := (HB k).ev_mul ((HB k).const a) (PeakProd.cm ratR ratO (HB k) (wL 2 b)) c
    have a3 := (HB k).ev_const a c
    have a4 := PeakProd.ev_cm ratR ratO (HB k) (wL 2 b) c
    show (HB k).ev ((HB k).add ((HB k).mul ((HB k).const a) (PeakProd.cm ratR ratO (HB k) (wL 2 b))) (PeakProd.sumW ratR ratO (HB k) (wL 2) a l)) c = _
    rw [a1, a2, a3, a4, ev_sumW a c l]
    show ratR.add (ratR.mul a (ratR.add ratR.one (ratR.neg (evC SU2.N (wL 2 b) c)))) _ = ratR.mul a (ratR.add (ratR.add ratR.one (ratR.neg (evC SU2.N (wL 2 b) c))) _)
    lib_ring

/-- the signed plaquette sum of the singly twisted box -/
def S1 (c : List (Nat → Q)) : Q := SS k (fun z p => ratR.mul (sg F1 z p) (Wv SU2.N k (valOf 8 c) z p))

theorem ev_w1 (β : Q) (N : Nat) (c : List (Nat → Q)) : evC SU2.N (Ep (YL SU2.N β (plqS (sg F1) k)) N) c = ee N (ratR.mul β (S1 k c)) := by
  show evP (valOf 8 c) (Ep (YL SU2.N β (plqS (sg F1) k)) N) = _
  rw [ev_Ep, ev_YS]
  rfl

/-- 1 − re U = 2 (1 − w) -/
theorem w_two (c : List (Nat → Q)) (b : Nat) (hb : b < c.length) (h : UC c) : ratR.add ratR.one (ratR.neg (lq c b).w) =
    ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one (ratR.neg (evC SU2.N (wL 2 b) c))) := by
  rw [wl_val c b hb h]
  have q := LinkWSU2.hq2
  generalize (lq c b).w = w
  generalize LinkWSU2.hq = r at q ⊢
  refine Eq.trans (b := ratR.add (ratR.add ratR.one ratR.one) (ratR.neg (ratR.mul (ratR.add r r) (ratR.add ratR.one w)))) ?_ (by lib_ring)
  rw [q]
  lib_ring

/-- **the action near the background, summed over the box** -/
theorem act_sum (β : Q) (hβ : ratO.le ratR.zero β) (rs : List (Nat → Q)) (hl : rs.length = nL k) (hu : UL rs) :
    ratO.le (ratR.add (ratR.mul β (nP k)) (ratR.neg ((HB k).ev (PeakProd.sumW ratR ratO (HB k) (wL 2) (b8 β) (LS k)) (cf rs))))
      (ratR.mul β (S1 k (cf (mv (VB k) 0 rs)))) := by
  have hc : (cf rs).length = nL k := by rw [len_cf, hl]
  have uc := uc_cf rs hu
  have p : ratO.le (SS k (fun z p => ratR.add ratR.one (ratR.neg (ratR.mul (sg F1 z p) (Wv SU2.N k (valOf 8 (cf (mv (VB k) 0 rs))) z p)))))
      (SS k (fun z p => ratR.mul (four (ratR.add ratR.one ratR.one)) (ratR.add (ratR.add (ratR.add (ratR.add ratR.one (ratR.neg (evC SU2.N (wL 2 (idx k z p.1)) (cf rs))))
        (ratR.add ratR.one (ratR.neg (evC SU2.N (wL 2 (idx k (up k z p.1) p.2)) (cf rs))))) (ratR.add ratR.one (ratR.neg (evC SU2.N (wL 2 (idx k (up k z p.2) p.1)) (cf rs)))))
        (ratR.add ratR.one (ratR.neg (evC SU2.N (wL 2 (idx k z p.2)) (cf rs))))))) := by
    unfold SS
    refine sl_le _ _ _ (fun z hz => sl_le _ _ _ (fun p hp => ?_))
    have iz := sts_in k z hz
    have h4 := pls_lt p hp
    refine ratO.le_trans _ _ _ (act_bg k rs hl hu z p iz hp) (R2aAbs.leq ratR ratO _ _ ?_)
    rw [w_two (cf rs) _ (by rw [hc]; exact idx_lt k _ _ iz h4.1) uc, w_two (cf rs) _ (by rw [hc]; exact idx_lt k _ _ (up_in k z iz _) h4.2) uc,
      w_two (cf rs) _ (by rw [hc]; exact idx_lt k _ _ (up_in k z iz _) h4.1) uc, w_two (cf rs) _ (by rw [hc]; exact idx_lt k _ _ iz h4.2) uc]
    dsimp only
    show ratR.mul (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.zero)))) _ = _
    generalize evC SU2.N (wL 2 (idx k z p.1)) (cf rs) = a
    generalize evC SU2.N (wL 2 (idx k (up k z p.1) p.2)) (cf rs) = b
    generalize evC SU2.N (wL 2 (idx k (up k z p.2) p.1)) (cf rs) = c
    generalize evC SU2.N (wL 2 (idx k z p.2)) (cf rs) = d
    unfold four
    lib_ring
  rw [SS_add k (fun _ _ => ratR.one) (fun z p => ratR.neg (ratR.mul (sg F1 z p) (Wv SU2.N k (valOf 8 (cf (mv (VB k) 0 rs))) z p))), ss_neg] at p
  change ratO.le (ratR.add (nP k) (ratR.neg (S1 k (cf (mv (VB k) 0 rs))))) _ at p
  have e : (HB k).ev (PeakProd.sumW ratR ratO (HB k) (wL 2) (b8 β) (LS k)) (cf rs) =
      ratR.mul β (SS k (fun z p => ratR.mul (four (ratR.add ratR.one ratR.one)) (ratR.add (ratR.add (ratR.add (ratR.add ratR.one (ratR.neg (evC SU2.N (wL 2 (idx k z p.1)) (cf rs))))
        (ratR.add ratR.one (ratR.neg (evC SU2.N (wL 2 (idx k (up k z p.1) p.2)) (cf rs))))) (ratR.add ratR.one (ratR.neg (evC SU2.N (wL 2 (idx k (up k z p.2) p.1)) (cf rs)))))
        (ratR.add ratR.one (ratR.neg (evC SU2.N (wL 2 (idx k z p.2)) (cf rs))))))) := by
    rw [ev_sumW]
    unfold LS
    rw [sl_lks, sl_plq]
    unfold SS
    refine Eq.trans ?_ (congrArg (ratR.mul β) ((sl_ext _ _ _ (fun z _ => sl_mul _ _ _)).trans (sl_mul _ _ _)).symm)
    unfold b8
    generalize sl _ (sts k) = x
    generalize four (ratR.add ratR.one ratR.one) = f
    lib_ring
  rw [e]
  refine UVRec.of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ hβ (UVRec.to_sub ratR ratO _ _ p)) ?_
  generalize S1 k (cf (mv (VB k) 0 rs)) = x
  generalize nP k = P
  generalize SS k _ = y
  lib_ring

/-! ## the lower bound -/

/-- the exponent βP (1 − loss) -/
def aL (β : Q) (j : Nat) : Q := ratR.mul (ratR.mul β (nP k)) (ratR.add ratR.one (ratR.neg (loss j)))

theorem aL_nn (β : Q) (hβ : ratO.le ratR.zero β) (j : Nat) : ratO.le ratR.zero (aL k β j) :=
  ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ hβ (TwoUp.nP_nn k)) (loss_le j)

/-- Q² (E(a) + N E'(a) (βP − S − a)) -/
def Fl (β : Q) (j m : Nat) : MP :=
  (HB k).mul ((HB k).mul (Qw k (j + 23)) (Qw k (j + 23))) ((HB k).add ((HB k).const (ratR.add (PolyJensen.E ratR (aL k β j) (2 * m + 2))
      (ratR.mul (ratR.mul (SU2Char.cN ratR (2 * m + 2)) (PolyJensen.E ratR (aL k β j) (2 * m + 1))) (ratR.add (ratR.mul β (nP k)) (ratR.neg (aL k β j))))))
    ((HB k).neg ((HB k).mul ((HB k).const (ratR.mul (SU2Char.cN ratR (2 * m + 2)) (PolyJensen.E ratR (aL k β j) (2 * m + 1))))
      (PeakProd.sumW ratR ratO (HB k) (wL 2) (b8 β) (LS k)))))

theorem ev_Fl (β : Q) (j m : Nat) (c : List (Nat → Q)) : (HB k).ev (Fl k β j m) c =
    ratR.mul (ratR.mul ((HB k).ev (Qw k (j + 23)) c) ((HB k).ev (Qw k (j + 23)) c)) (ratR.add (PolyJensen.E ratR (aL k β j) (2 * m + 2))
      (ratR.mul (ratR.mul (SU2Char.cN ratR (2 * m + 2)) (PolyJensen.E ratR (aL k β j) (2 * m + 1)))
        (ratR.add (ratR.add (ratR.mul β (nP k)) (ratR.neg ((HB k).ev (PeakProd.sumW ratR ratO (HB k) (wL 2) (b8 β) (LS k)) c))) (ratR.neg (aL k β j))))) := by
  unfold Fl
  generalize PeakProd.sumW ratR ratO (HB k) (wL 2) (b8 β) (LS k) = S
  generalize Qw k (j + 23) = q
  generalize PolyJensen.E ratR (aL k β j) (2 * m + 2) = e2
  generalize ratR.mul (SU2Char.cN ratR (2 * m + 2)) (PolyJensen.E ratR (aL k β j) (2 * m + 1)) = e1
  generalize ratR.mul β (nP k) = b
  generalize aL k β j = a
  rw [(HB k).ev_mul ((HB k).mul q q), (HB k).ev_mul q q, (HB k).ev_add, (HB k).ev_const, (HB k).ev_neg, (HB k).ev_mul ((HB k).const e1) S, (HB k).ev_const]
  generalize (HB k).ev q c = x
  generalize (HB k).ev S c = s
  lib_ring

/-- the lower code is below the weight at every moved unit configuration -/
theorem Fl_pt (β : Q) (hβ : ratO.le ratR.zero β) (j m : Nat) (rs : List (Nat → Q)) (hl : rs.length = nL k) (hu : UL rs) :
    ratO.le ((HB k).ev (Fl k β j m) (cf rs)) (ratR.mul (qN (factN (2 * m + 2))) (ee (2 * m + 2) (ratR.mul β (S1 k (cf (mv (VB k) 0 rs)))))) := by
  have a := act_sum k β hβ rs hl hu
  have q := pq_u k (j + 23) (cf rs) (by rw [len_cf, hl]) (uc_cf rs hu) (nL k) (Nat.le_refl _)
  change U01 ((HB k).ev (Qw k (j + 23)) (cf rs)) at q
  have q2 := u_mul _ _ q q
  have t := tan_pt (ratR.mul β (S1 k (cf (mv (VB k) 0 rs)))) (aL k β j) m
  have en : ratO.le ratR.zero (ratR.mul (qN (factN (2 * m + 2))) (ee (2 * m + 2) (ratR.mul β (S1 k (cf (mv (VB k) 0 rs)))))) :=
    ratO.mul_nonneg _ _ (ActLim.fact_cN_pos _).1 (ev_nn _ m)
  rw [ExpGain.E_ex (ratR.mul β (S1 k (cf (mv (VB k) 0 rs)))) (2 * m + 2)] at t
  change ratO.le _ (ratR.mul (qN (factN (2 * m + 2))) (ee (2 * m + 2) (ratR.mul β (S1 k (cf (mv (VB k) 0 rs)))))) at t
  have c1 := ratO.mul_nonneg _ _ (B2Box.cN_nn ratR ratO one_nn (2 * m + 2)) (PeakZ.E_nn ratR ratO one_nn _ (aL_nn k β hβ j) (2 * m + 1))
  rw [ev_Fl]
  generalize ratR.mul ((HB k).ev (Qw k (j + 23)) (cf rs)) ((HB k).ev (Qw k (j + 23)) (cf rs)) = u at q2 ⊢
  generalize ratR.mul (qN (factN (2 * m + 2))) (ee (2 * m + 2) (ratR.mul β (S1 k (cf (mv (VB k) 0 rs))))) = v at t en ⊢
  generalize ratR.mul β (S1 k (cf (mv (VB k) 0 rs))) = y at a t
  generalize (HB k).ev (PeakProd.sumW ratR ratO (HB k) (wL 2) (b8 β) (LS k)) (cf rs) = s at a ⊢
  generalize PolyJensen.E ratR (aL k β j) (2 * m + 2) = e2 at t ⊢
  generalize PolyJensen.E ratR (aL k β j) (2 * m + 1) = e1 at t c1 ⊢
  generalize SU2Char.cN ratR (2 * m + 2) = n at t c1 ⊢
  generalize aL k β j = x at t ⊢
  generalize ratR.mul β (nP k) = b at a ⊢
  have r1 := ratO.mul_nonneg _ _ q2.1 (UVRec.to_sub ratR ratO _ _ t)
  have r2 := ratO.mul_nonneg _ _ q2.1 (ratO.mul_nonneg _ _ c1 (UVRec.to_sub ratR ratO _ _ a))
  have r3 := ratO.mul_nonneg _ _ (UVRec.to_sub ratR ratO _ _ q2.2) en
  exact UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ (UVRec.nn_add ratR ratO _ _ r1 r2) r3) (by lib_ring)

theorem int_Fl (β : Q) (j m : Nat) : (HB k).I (Fl k β j m) =
    ratR.mul (PolyJensen.E ratR (aL k β j) (2 * m + 2)) (pwR ratR (haarSU2 (w0p 2 (2 * (j + 23)))) (nL k)) := by
  have hM : ∀ i, i < nL k → (HB k).I ((HB k).mul (qL SU2 haarSU2 HaarOKSU2.haar_ok (nL k) (j + 23) i) (qL SU2 haarSU2 HaarOKSU2.haar_ok (nL k) (j + 23) i)) =
      haarSU2 (w0p 2 (2 * (j + 23))) := fun i hi => (int_q SU2 haarSU2 HaarOKSU2.haar_ok (nL k) (j + 23) i hi).1
  have hc : ∀ i, i < nL k → (HB k).I ((HB k).mul ((HB k).mul (qL SU2 haarSU2 HaarOKSU2.haar_ok (nL k) (j + 23) i) (qL SU2 haarSU2 HaarOKSU2.haar_ok (nL k) (j + 23) i))
      (PeakProd.cm ratR ratO (HB k) (wL 2 i))) = ratR.mul (LinkWSU2.cc (2 * (j + 23))) (haarSU2 (w0p 2 (2 * (j + 23)))) := fun i hi =>
    (int_q SU2 haarSU2 HaarOKSU2.haar_ok (nL k) (j + 23) i hi).2.trans (LinkWSU2.w_gap (2 * (j + 23)))
  have hq := at_qL SU2 haarSU2 HaarOKSU2.haar_ok (nL k) (j + 23)
  have i1 : (HB k).I ((HB k).mul (Qw k (j + 23)) (Qw k (j + 23))) = _ := PeakProd.peak_one ratR ratO (HB k) _ hq _ hM (nL k) (Nat.le_refl _)
  have i2 : (HB k).I ((HB k).mul ((HB k).mul (Qw k (j + 23)) (Qw k (j + 23))) (PeakProd.sumW ratR ratO (HB k) (wL 2) (b8 β) (LS k))) = _ :=
    PeakProd.I_sumW ratR ratO (HB k) (wL 2) (b8 β) _ _ (LS k) (fun l hl =>
      PeakProd.peak_at ratR ratO (HB k) _ (wL 2) hq (at_wL SU2 haarSU2 HaarOKSU2.haar_ok (nL k)) _ _ hM hc (nL k) (Nat.le_refl _) l (ls_lt k l hl))
  have s : ratR.mul (ratR.mul (SU2Char.cN ratR 4) (nP k)) (ratR.mul (b8 β) (LinkWSU2.cc (2 * (j + 23)))) = ratR.mul (ratR.mul β (nP k)) (loss j) := by
    unfold b8 loss four
    show ratR.mul (ratR.mul (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.zero)))) _) _ = _
    generalize nP k = p
    generalize LinkWSU2.cc (2 * (j + 23)) = c
    lib_ring
  rw [ls_len] at i2
  unfold Fl
  generalize PeakProd.sumW ratR ratO (HB k) (wL 2) (b8 β) (LS k) = S at i2 ⊢
  generalize Qw k (j + 23) = q at i1 i2 ⊢
  generalize PolyJensen.E ratR (aL k β j) (2 * m + 2) = e2
  generalize ratR.mul (SU2Char.cN ratR (2 * m + 2)) (PolyJensen.E ratR (aL k β j) (2 * m + 1)) = e1
  rw [(HB k).I_ext _ ((HB k).add ((HB k).mul ((HB k).const (ratR.add e2 (ratR.mul e1 (ratR.add (ratR.mul β (nP k)) (ratR.neg (aL k β j)))))) ((HB k).mul q q))
      ((HB k).neg ((HB k).mul ((HB k).const e1) ((HB k).mul ((HB k).mul q q) S)))) (fun c => by
        rw [(HB k).ev_mul ((HB k).mul q q), (HB k).ev_add, (HB k).ev_add, (HB k).ev_neg, (HB k).ev_neg, (HB k).ev_mul ((HB k).const e1) S,
          (HB k).ev_mul _ ((HB k).mul q q), (HB k).ev_mul ((HB k).const e1) ((HB k).mul ((HB k).mul q q) S), (HB k).ev_mul ((HB k).mul q q) S, (HB k).ev_const, (HB k).ev_const]
        generalize (HB k).ev ((HB k).mul q q) c = x
        generalize (HB k).ev S c = y
        generalize ratR.add (ratR.mul β (nP k)) (ratR.neg (aL k β j)) = z
        lib_ring), (HB k).I_add, HaarE.I_neg ratR ratO (HB k), (HB k).I_smul, (HB k).I_smul, i1, i2]
  generalize pwR ratR (haarSU2 (w0p 2 (2 * (j + 23)))) (nL k) = M
  refine Eq.trans (b := ratR.add (ratR.mul (ratR.add e2 (ratR.mul e1 (ratR.add (ratR.mul β (nP k)) (ratR.neg (aL k β j))))) M)
    (ratR.neg (ratR.mul e1 (ratR.mul (ratR.mul (ratR.mul (SU2Char.cN ratR 4) (nP k)) (ratR.mul (b8 β) (LinkWSU2.cc (2 * (j + 23))))) M)))) ?_ ?_
  · generalize ratR.mul (SU2Char.cN ratR 4) (nP k) = u
    generalize b8 β = v
    generalize LinkWSU2.cc (2 * (j + 23)) = w
    generalize ratR.add (ratR.mul β (nP k)) (ratR.neg (aL k β j)) = z
    lib_ring
  · rw [s]
    unfold aL
    generalize ratR.mul β (nP k) = z
    generalize loss j = l
    lib_ring

/-- **the singly twisted partition function from below** -/
theorem one_low (β : Q) (hβ : ratO.le ratR.zero β) (j m : Nat) :
    ratO.le (ratR.mul (PolyJensen.E ratR (aL k β j) (2 * m + 2)) (pwR ratR (haarSU2 (w0p 2 (2 * (j + 23)))) (nL k)))
      (ratR.mul (qN (factN (2 * m + 2))) (zt SU2 haarSU2 (sg F1) k β (2 * m + 2))) := by
  have a := int_le (VB k) (vb_un k) (nL k) 0 (mpScale (qN (factN (2 * m + 2))) [] (Ep (YL SU2.N β (plqS (sg F1) k)) (2 * m + 2))) (Fl k β j m) (fun rs hl hu => by
    rw [HaarGenE.evC_scale0 SU2, ev_w1]
    exact Fl_pt k β hβ j m rs hl hu)
  rw [HaarGenS.integN_scale] at a
  rw [← int_Fl k β j m]
  exact a

end

end OneLow

#print axioms OneLow.int_le
#print axioms OneLow.tan_pt
#print axioms OneLow.act_sum
#print axioms OneLow.Fl_pt
#print axioms OneLow.int_Fl
#print axioms OneLow.one_low
