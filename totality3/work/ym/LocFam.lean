/-
  ym/LocFam — T45C-g5 step g5-9d: the translates and the mirror images of a local observable, and their products, are
  families in the sense of ym/BoxConv (one observable in all large periodic boxes), so their Wilson expectations
  converge along the boxes.  A local observable is a finite list of links (times at most m, spatial coordinates below
  w) and for every box of half size at least w a polynomial on these links, bounded by 1, the polynomials of two boxes
  having the same value at corresponding evaluations (Loc).
    Pc             an observable in every box with a covering set of n plaquettes near the origin
    fam_pc         a family from one such piece: at most 4n · 24 plaquettes touch its support
    fam_pc2        the product of two pieces
    Loc            local observables
    pc_lo, pc_hi   **S^a F₀ and θ S^a F₀ are such pieces**
  Lean 4 core only, no axioms.
-/
import ym.LocBox
import ym.ObsClus
import ym.STouchS
import ym.CertSubL

namespace LocFam

open YMChain hiding Site sites up planes tsh
open Closure Factor Seeds Degree Reach Indep Poly HaarE HaarPolyE DupAlgHE LibRat LibRing Open.YangMills Open.YangMillsC
  Open.YangMillsC.Lem Open.YangMillsC.RatORing SiteSum TorusSites TorusDeg TorusFar TorusSh WilsonMatch GapWilson BoxMap
  PlaqMap BoxComp NearMask TorusRefl LinkShift LinkMask TorusSlab ThetaShiftP LocBox LatQuad ObsClus

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

/-- an observable in every box of half size at least h₀, covered by n plaquettes at distance at most D from the origin -/
structure Pc (n h0 D : Nat) (S : Nat → List (Site × (Dir × Dir))) (X : Nat → MP) : Prop where
  ne : ∀ H, h0 ≤ H → ∃ b t, S H = b :: t
  len : ∀ H, h0 ≤ H → (S H).length = n
  near : ∀ H, h0 ≤ H → ∀ b, memL b (S H) → InBoxB H b.1 ∧ dT H D b.1 (o4 H)
  cov : ∀ H, h0 ≤ H → BlockDep.VarsIn (2 * G.N * G.N) ((maskOf H (nLinks H) (S H)).map nzb) (X H)
  bd : ∀ H, h0 ≤ H → BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) ratR.one (X H)
  vars : ∀ H, h0 ≤ H → BlockDep.VarsIn (2 * G.N * G.N) (AreaUpper.tr (nLinks H)) (X H)
  same : ∀ H d, h0 ≤ H → Same G H d (X H) (X (H + d))

theorem pc_len (n h0 D : Nat) (S : Nat → List (Site × (Dir × Dir))) (X : Nat → MP) (pc : Pc G h hh n h0 D S X) (H : Nat)
    (hH : h0 ≤ H) : (maskOf H (nLinks H) (S H)).length = nLinks H := by
  obtain ⟨b, t, e⟩ := pc.ne H hH
  rw [e]
  exact mask_len H (nLinks H) b t

theorem pc_start (n h0 D : Nat) (S : Nat → List (Site × (Dir × Dir))) (X : Nat → MP) (pc : Pc G h hh n h0 D S X) (H : Nat)
    (hH : h0 ≤ H) (a : Site × (Dir × Dir)) (ha : InBoxB H a.1)
    (t : touch (vecT (nLinks H) (quadOf H a)) (maskOf H (nLinks H) (S H)) = true) : dT H (D + 2) a.1 (o4 H) := by
  obtain ⟨b, hb, t'⟩ := touch_mask H (nLinks H) _ _ t
  have q := pc.near H hH b hb
  exact start_one H D b q.1 q.2 a ha t'

/-- **the family of one piece** -/
theorem fam_pc (n h0 D : Nat) (S : Nat → List (Site × (Dir × Dir))) (X : Nat → MP) (pc : Pc G h hh n h0 D S X) :
    BoxConv.Fam G h hh (4 * n * 24) h0 D (fun H => maskOf H (nLinks H) (S H)) X where
  ob := fun H hH => {
    len := pc_len G h hh n h0 D S X pc H hH
    deg := by
      rw [PV_eq]
      refine Nat.le_trans (deg_bound _ _) (Nat.le_trans (deg_uniform _ 24 (linkdeg_le24 H (nLinks H)) 0 _) ?_)
      refine Nat.mul_le_mul_right 24 ?_
      have s := STouchS.supp_mask H (nLinks H) (S H)
      rw [pc.len H hH] at s
      exact s
    bd := pc.bd H hH
    dep := BlockDep.dep_blocks G.N _ _ (pc.cov H hH)
    start := fun a ha t => pc_start G h hh n h0 D S X pc H hH a ha t }
  vars := pc.vars
  same := pc.same

/-- **the family of the product of two pieces** -/
theorem fam_pc2 (n n' h0 D : Nat) (S S' : Nat → List (Site × (Dir × Dir))) (X X' : Nat → MP) (pc : Pc G h hh n h0 D S X)
    (pc' : Pc G h hh n' h0 D S' X') :
    BoxConv.Fam G h hh ((4 * n + 4 * n') * 24) h0 D
      (fun H => GKS.zadd (maskOf H (nLinks H) (S H)) (maskOf H (nLinks H) (S' H))) (fun H => mpMul (X H) (X' H)) where
  ob := fun H hH => by
    have e1 := pc_len G h hh n h0 D S X pc H hH
    have e2 := pc_len G h hh n' h0 D S' X' pc' H hH
    have b := BoundE.bd_mul ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) ratR.one ratR.one _ _ (pc.bd H hH) (pc'.bd H hH)
    rw [ratR.one_mul] at b
    exact {
      len := by
        rw [len_zadd _ _ (Nat.le_of_eq (e2.trans e1.symm))]
        exact e1
      deg := by
        have s := STouchS.s_boundS H (S H) (S' H)
        rw [pc.len H hH, pc'.len H hH] at s
        exact s
      bd := b
      dep := BlockDep.dep_blocks G.N _ _ (BlockDep.vi_mul _ _
        (fun t ht v hv => by
          obtain ⟨c, r, ev, hr, hc⟩ := pc.cov H hH t ht v hv
          refine ⟨c, r, ev, hr, ?_⟩
          rw [MaskCover.nthB_mapN] at hc ⊢
          exact MaskCover.nth_zadd_l _ _ c hc)
        (fun t ht v hv => by
          obtain ⟨c, r, ev, hr, hc⟩ := pc'.cov H hH t ht v hv
          refine ⟨c, r, ev, hr, ?_⟩
          rw [MaskCover.nthB_mapN] at hc ⊢
          exact MaskCover.nth_zadd_r _ _ c hc))
      start := fun a ha t => by
        rw [TouchCount.touch_zadd] at t
        exact (or_t t).elim (pc_start G h hh n h0 D S X pc H hH a ha) (pc_start G h hh n' h0 D S' X' pc' H hH a ha) }
  vars := fun H hH => BlockDep.vi_mul _ _ (pc.vars H hH) (pc'.vars H hH)
  same := fun H d hH ρ => by
    show evP ρ (mpMul (X (H + d)) (X' (H + d))) = evP (ρE G.N H d ρ) (mpMul (X H) (X' H))
    rw [evP_mul, evP_mul, pc.same H d hH ρ, pc'.same H d hH ρ]

/-! ## local observables -/

/-- **a local observable**: links with times ≤ m and spatial coordinates < w, and for every box a polynomial on them -/
structure Loc (w m : Nat) (Lk : List Lnk) (F0 : Nat → MP) : Prop where
  lb : LB m w Lk
  vars : ∀ K, w ≤ K + 1 → ThetaDep.VarsIn (LinkP G.N (K + 1) (shP (fun x => memL x Lk) 0)) (F0 (K + 1))
  bd : ∀ K, w ≤ K + 1 → BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks (K + 1))) ratR.one (F0 (K + 1))
  same : ∀ K d, w ≤ K + 1 → ∀ ρ, evP ρ (F0 (K + 1 + d)) = evP (ρE G.N (K + 1) d ρ) (F0 (K + 1))

theorem lb_mono {m w w' : Nat} {Lk : List Lnk} (hw : w ≤ w') (l : LB m w Lk) : LB m w' Lk :=
  ⟨l.tm, fun x hx => ⟨Nat.lt_of_lt_of_le (l.sp x hx).1 hw, Nat.lt_of_lt_of_le (l.sp x hx).2.1 hw,
    Nat.lt_of_lt_of_le (l.sp x hx).2.2 hw⟩⟩

/-- the translate S^a F₀ in the box of half size H -/
def lo (F0 : Nat → MP) (a : Nat) : Nat → MP
  | 0 => mpC ratR.zero
  | K + 1 => sPow G.N K a (F0 (K + 1))

/-- the mirror image θ S^a F₀ in the box of half size H -/
def mir (F0 : Nat → MP) (a : Nat) : Nat → MP
  | 0 => mpC ratR.zero
  | K + 1 => subst (LatLim.sθL G.N (K + 1)) (sPow G.N K a (F0 (K + 1)))

theorem link_tr (H : Nat) (P : Lnk → Prop) (F : MP) (hF : ThetaDep.VarsIn (LinkP G.N H P) F) :
    BlockDep.VarsIn (2 * G.N * G.N) (AreaUpper.tr (nLinks H)) F := fun t ht v hv => by
  obtain ⟨t0, c1, c2, c3, μ, r, _, h0, h1, h2, h3, hμ, hr, e⟩ := hF t ht v hv
  exact ⟨idxL H t0 c1 c2 c3 μ, r, e, hr, Reach.nth_tr _ _ (CSPlaq.idx_n H t0 c1 c2 c3 μ h0 h1 h2 h3 hμ)⟩

theorem pos_ex {w H : Nat} (hw : 0 < w) (hH : w ≤ H) : ∃ K, H = K + 1 := by
  cases H with
  | zero => exact absurd (Nat.lt_of_lt_of_le hw hH) (Nat.lt_irrefl 0)
  | succ K => exact ⟨K, rfl⟩

theorem succ_add_ex (K d : Nat) : ∃ K', K' + 1 = K + 1 + d := ⟨K + d, by lib_nat⟩

/-- the mirror time of a link at a time 0 < x ≤ D is near the top -/
theorem mirT_near (H D : Nat) (l : Lnk) (h1 : l.1 + 1 ≤ 2 * H) (hD : l.1 + 1 ≤ D) : 2 * H ≤ mirT H l + D := by
  have k : mirT H l + (l.1 + 1) = 2 * H ∨ mirT H l + l.1 = 2 * H := by
    unfold mirT
    cases Nat.beq l.2.2.2.2 0 with
    | true =>
      refine Or.inl ?_
      show 2 * H - 1 - l.1 + (l.1 + 1) = 2 * H
      rw [LibNatSub.sub_sub', Nat.add_comm l.1 1]
      exact LibNatSub.sub_add (by rw [Nat.add_comm]; exact h1)
    | false =>
      refine Or.inr ?_
      show 2 * H - l.1 + l.1 = 2 * H
      exact LibNatSub.sub_add (Nat.le_trans (Nat.le_succ _) h1)
  cases k with
  | inl k => rw [← k]; exact Nat.add_le_add_left hD _
  | inr k => rw [← k]; exact Nat.add_le_add_left (Nat.le_trans (Nat.le_succ _) hD) _

variable (w m h0 D a : Nat) (l0 : Lnk) (Lk0 : List Lnk) (F0 : Nat → MP)

include hh in
/-- **the translate of a local observable** -/
theorem pc_lo (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (hN : 0 < G.N)
    (lc : Loc G h hh w m (l0 :: Lk0) F0) (hw0 : 0 < w) (hw : w ≤ h0) (hwD : w ≤ D) (hma : m + a < h0) (hD : m + a ≤ D) :
    Pc G h hh (l0 :: Lk0).length h0 D (fun H => shSet H a (l0 :: Lk0)) (lo G F0 a) where
  ne := fun H _ => ⟨_, _, rfl⟩
  len := fun H _ => shSet_len H a (l0 :: Lk0)
  near := fun H hH b hb => by
    obtain ⟨l, hl, e⟩ := memL_map_inv _ (l0 :: Lk0) b hb
    have hc := lc.lb.sp l hl
    have ht := Nat.add_le_add_right (lc.lb.tm l hl) a
    have hwH := Nat.le_trans (Nat.le_trans hw hH) (le_two H)
    have t2 : l.1 + a < 2 * H := Nat.lt_of_le_of_lt ht (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hma hH) (le_two H))
    have c1 := Nat.lt_of_lt_of_le hc.1 hwH
    have c2 := Nat.lt_of_lt_of_le hc.2.1 hwH
    have c3 := Nat.lt_of_lt_of_le hc.2.2 hwH
    rw [e]
    exact ⟨inbox_plaq H (l.1 + a, l.2) t2 c1 c2 c3,
      site_near H D (l.1 + a) l.2.1 l.2.2.1 l.2.2.2.1 t2 c1 c2 c3 (Or.inl (Nat.le_trans ht hD))
        (Nat.le_trans (Nat.le_of_lt hc.1) hwD) (Nat.le_trans (Nat.le_of_lt hc.2.1) hwD) (Nat.le_trans (Nat.le_of_lt hc.2.2) hwD)⟩
  cov := fun H hH => by
    obtain ⟨K, eK⟩ := pos_ex hw0 (Nat.le_trans hw hH)
    subst eK
    exact link_blocks G.N (K + 1) _ _ (shSet_cov (K + 1) a (l0 :: Lk0)) _
      (vars_sPow_P G.N K _ m lc.lb.tm a _ (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hma hH) (le_two (K + 1)))
        (lc.vars K (Nat.le_trans hw hH)))
  bd := fun H hH => by
    obtain ⟨K, eK⟩ := pos_ex hw0 (Nat.le_trans hw hH)
    subst eK
    exact CertSubL.bd_sPow G h hh hgrp hOX hN K _ a _ (lc.bd K (Nat.le_trans hw hH))
  vars := fun H hH => by
    obtain ⟨K, eK⟩ := pos_ex hw0 (Nat.le_trans hw hH)
    subst eK
    exact link_tr G (K + 1) _ _
      (vars_sPow_P G.N K _ m lc.lb.tm a _ (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hma hH) (le_two (K + 1)))
        (lc.vars K (Nat.le_trans hw hH)))
  same := fun H d hH ρ => by
    obtain ⟨K, eK⟩ := pos_ex hw0 (Nat.le_trans hw hH)
    subst eK
    obtain ⟨K', e⟩ := succ_add_ex K d
    have hwK := Nat.le_trans hw hH
    have hs := lc.same K d hwK
    rw [← e] at hs ⊢
    exact lo_same G.N K K' d m a (l0 :: Lk0) e (lb_mono hwK lc.lb) (Nat.lt_of_lt_of_le hma hH) _ _ (lc.vars K hwK) hs ρ

include hh in
/-- **the mirror image of a local observable** -/
theorem pc_hi (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (hN : 0 < G.N)
    (lc : Loc G h hh w m (l0 :: Lk0) F0) (hw0 : 0 < w) (hw : w ≤ h0) (hwD : w ≤ D) (ha0 : 0 < a) (hma : m + a < h0)
    (hD : m + a + 1 ≤ D) :
    Pc G h hh (l0 :: Lk0).length h0 D (fun H => mirSet H a (l0 :: Lk0)) (mir G F0 a) := by
  have hv : ∀ K, h0 ≤ K + 1 → ThetaDep.VarsIn (LinkP G.N (K + 1) (mirP (K + 1) (shP (fun x => memL x (l0 :: Lk0)) a)))
      (mir G F0 a (K + 1)) := fun K hK => by
    have v0 := vars_sPow_P G.N K _ m lc.lb.tm a _ (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hma hK) (le_two (K + 1)))
      (lc.vars K (Nat.le_trans hw hK))
    have hpos : ∀ l, shP (fun x => memL x (l0 :: Lk0)) a l → 0 < l.1 ∧ l.1 < K + 1 := fun l hl => by
      obtain ⟨t0, hm0, e0⟩ := hl
      have k0 : t0 ≤ m := lc.lb.tm _ hm0
      rw [show l.1 = t0 + a from e0]
      exact ⟨Nat.lt_of_lt_of_le ha0 (Nat.le_add_left a t0),
        Nat.lt_of_le_of_lt (Nat.add_le_add_right k0 a) (Nat.lt_of_lt_of_le hma hK)⟩
    exact ThetaDep.vars_subst _ _ _ (fun tt htt v hv => vars_θ_P G.N (K + 1) _ hpos v (v0 tt htt v hv))
  exact {
    ne := fun H _ => ⟨_, _, rfl⟩
    len := fun H _ => mirSet_len H a (l0 :: Lk0)
    near := fun H hH b hb => by
      obtain ⟨l, hl, e⟩ := memL_map_inv _ (l0 :: Lk0) b hb
      have hc := lc.lb.sp l hl
      have ht := Nat.add_le_add_right (lc.lb.tm l hl) a
      have hwH := Nat.le_trans (Nat.le_trans hw hH) (le_two H)
      have t1 : l.1 + a + 1 ≤ 2 * H :=
        Nat.lt_of_le_of_lt ht (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hma hH) (le_two H))
      have t2 := mirT_lt H (l.1 + a, l.2) (Nat.lt_of_lt_of_le ha0 (Nat.le_add_left a l.1)) t1
      have t3 := mirT_near H D (l.1 + a, l.2) t1 (Nat.le_trans (Nat.succ_le_succ ht) hD)
      have c1 := Nat.lt_of_lt_of_le hc.1 hwH
      have c2 := Nat.lt_of_lt_of_le hc.2.1 hwH
      have c3 := Nat.lt_of_lt_of_le hc.2.2 hwH
      rw [e]
      exact ⟨inbox_plaq H (mirT H (l.1 + a, l.2), l.2) t2 c1 c2 c3,
        site_near H D (mirT H (l.1 + a, l.2)) l.2.1 l.2.2.1 l.2.2.2.1 t2 c1 c2 c3 (Or.inr t3)
          (Nat.le_trans (Nat.le_of_lt hc.1) hwD) (Nat.le_trans (Nat.le_of_lt hc.2.1) hwD) (Nat.le_trans (Nat.le_of_lt hc.2.2) hwD)⟩
    cov := fun H hH => by
      obtain ⟨K, eK⟩ := pos_ex hw0 (Nat.le_trans hw hH)
      subst eK
      exact link_blocks G.N (K + 1) _ _ (mirSet_cov (K + 1) a (l0 :: Lk0)) _ (hv K hH)
    bd := fun H hH => by
      obtain ⟨K, eK⟩ := pos_ex hw0 (Nat.le_trans hw hH)
      subst eK
      exact CertSub.bd_subst G h hh hgrp hOX _ _ (CertSubL.link_sθ G hN (K + 1)) _ _
        (CertSubL.bd_sPow G h hh hgrp hOX hN K _ a _ (lc.bd K (Nat.le_trans hw hH)))
    vars := fun H hH => by
      obtain ⟨K, eK⟩ := pos_ex hw0 (Nat.le_trans hw hH)
      subst eK
      exact link_tr G (K + 1) _ _ (hv K hH)
    same := fun H d hH ρ => by
      obtain ⟨K, eK⟩ := pos_ex hw0 (Nat.le_trans hw hH)
      subst eK
      obtain ⟨K', e⟩ := succ_add_ex K d
      have hwK := Nat.le_trans hw hH
      have hs := lc.same K d hwK
      rw [← e] at hs ⊢
      exact hi_same G.N K K' d m a (l0 :: Lk0) e (lb_mono hwK lc.lb) (Nat.lt_of_lt_of_le hma hH) ha0 _ _ (lc.vars K hwK) hs ρ }

end

end LocFam

#print axioms LocFam.fam_pc
#print axioms LocFam.fam_pc2
#print axioms LocFam.mirT_near
#print axioms LocFam.pc_lo
#print axioms LocFam.pc_hi
