/-
  ym/LatQuad — T45C-g5 step g5-9c (iv): the fixed time-like plaquette, and the product of two of them, as one
  observable in every periodic box.  The time index is a function τ of the half size H which is stable under the map of
  ym/BoxMap: either τ H = a (near the bottom of the index range) or τ H = 2H − 1 − a (near the top, the mirror time).
    deg_any       every link quadruple touches at most 4·24 plaquettes of the box
    dc_of_near    near index coordinates are at small periodic distance from the index 0
    start_tq      a plaquette touching the quadruple lies near the origin
    phi_tq        the quadruple of the box H goes to the quadruple of the box H + d
    tm_lo, tm_hi  the two kinds of time indices
    fam_one       **one plaquette is a family in the sense of ym/BoxConv**
    fam_two       **the product of two plaquettes is one**
  Lean 4 core only, no axioms.
-/
import ym.BoxConv
import ym.PlaqBridge
import ym.MaskCover
import ym.ObsClus

namespace LatQuad

open YMChain hiding Site sites up planes tsh
open Closure Factor Seeds Degree Reach Indep Poly HaarE HaarPolyE DupAlgHE LibRat LibRing Open.YangMills Open.YangMillsC
  Open.YangMillsC.Lem Open.YangMillsC.RatORing SiteSum TorusSites TorusDeg TorusFar TorusSh WilsonMatch GapWilson BoxMap
  PlaqMap PlaqIdx BoxProd BoxComp NearMask TorusRefl CSPlaq

/-! ## the quadruple -/

/-- the links of the time-like plaquette (0, ν) at the index point (t, c), with c + ν = d -/
def tq (H t c1 c2 c3 ν d1 d2 d3 : Nat) : Quad :=
  (idxL H t c1 c2 c3 0, idxL H (nxt H t) c1 c2 c3 ν, idxL H t d1 d2 d3 0, idxL H t c1 c2 c3 ν)

theorem ev_tq (N : Nat) (hN : 0 < N) (H t c1 c2 c3 ν d1 d2 d3 : Nat) (ρ : Nat → Q) :
    evP ρ (CSPlaq.wT N H t c1 c2 c3 ν d1 d2 d3) = evP ρ (wq N (tq H t c1 c2 c3 ν d1 d2 d3)) := by
  unfold CSPlaq.wT
  rw [WSplit.ev_scale]
  have e : WSplit.Tq N H t c1 c2 c3 ν d1 d2 d3 = rq N (tq H t c1 c2 c3 ν d1 d2 d3) := rfl
  rw [e]
  exact (wM_ev N hN ρ _).symm

/-- the spatial data of the plaquette -/
structure Cd (w c1 c2 c3 ν d1 d2 d3 : Nat) : Prop where
  h1 : c1 < w
  h2 : c2 < w
  h3 : c3 < w
  k1 : d1 < w
  k2 : d2 < w
  k3 : d3 < w
  hν : ν < 4

theorem cd_mono {w w' c1 c2 c3 ν d1 d2 d3 : Nat} (h : w ≤ w') (c : Cd w c1 c2 c3 ν d1 d2 d3) : Cd w' c1 c2 c3 ν d1 d2 d3 :=
  ⟨Nat.lt_of_lt_of_le c.h1 h, Nat.lt_of_lt_of_le c.h2 h, Nat.lt_of_lt_of_le c.h3 h, Nat.lt_of_lt_of_le c.k1 h,
    Nat.lt_of_lt_of_le c.k2 h, Nat.lt_of_lt_of_le c.k3 h, c.hν⟩

theorem le_two (H : Nat) : H ≤ 2 * H := by rw [Nat.two_mul]; exact Nat.le_add_right _ _

theorem tq_lt (H t c1 c2 c3 ν d1 d2 d3 : Nat) (ht : t < 2 * H) (c : Cd (2 * H) c1 c2 c3 ν d1 d2 d3) :
    (tq H t c1 c2 c3 ν d1 d2 d3).1 < nLinks H ∧ (tq H t c1 c2 c3 ν d1 d2 d3).2.1 < nLinks H ∧
      (tq H t c1 c2 c3 ν d1 d2 d3).2.2.1 < nLinks H ∧ (tq H t c1 c2 c3 ν d1 d2 d3).2.2.2 < nLinks H :=
  ⟨idx_n H t c1 c2 c3 0 ht c.h1 c.h2 c.h3 (Nat.succ_pos 3), idx_n H (nxt H t) c1 c2 c3 ν (nxt_lt H t ht) c.h1 c.h2 c.h3 c.hν,
    idx_n H t d1 d2 d3 0 ht c.k1 c.k2 c.k3 (Nat.succ_pos 3), idx_n H t c1 c2 c3 ν ht c.h1 c.h2 c.h3 c.hν⟩

/-- **every link quadruple touches at most 4·24 plaquettes** -/
theorem deg_any (H : Nat) (q : Quad) : cnt ((PV H).map (fun r => touch r (vecT (nLinks H) q))) ≤ 4 * 24 := by
  rw [PV_eq]
  exact Nat.le_trans (deg_bound _ _) (Nat.le_trans (deg_uniform _ 24 (linkdeg_le24 H (nLinks H)) 0 _)
    (Nat.mul_le_mul_right 24 (supp_le4 (nLinks H) q)))

/-! ## distances -/

theorem dc_of_near (H D c : Nat) (hc : c < 2 * H) (h : c ≤ D ∨ 2 * H ≤ c + D) :
    dc H D (Int.ofNat c - Int.ofNat H) (Int.ofNat 0 - Int.ofNat H) := by
  cases h with
  | inl h =>
    obtain ⟨e, he⟩ := LibNatSub.le_ex h
    refine ⟨e, 0, ?_, ?_⟩
    · rw [he]
      exact Nat.le_trans (Nat.le_add_left e c) (Nat.le_add_right _ _)
    · rw [he]
      show (0 - Int.ofNat H) + (Int.ofNat c + Int.ofNat e) = (Int.ofNat c - Int.ofNat H) + Int.ofNat e + Int.ofNat (2 * H) * 0
      lib_int
  | inr h =>
    obtain ⟨j, hj⟩ := LibNatSub.le_ex h
    have hjD : j ≤ D := by
      have a : 2 * H + j ≤ 2 * H + D := by
        rw [← hj]
        exact Nat.add_le_add_right (Nat.le_of_lt hc) D
      exact le_cancel_l a
    obtain ⟨e, he⟩ := LibNatSub.le_ex hjD
    refine ⟨D + e, -1, ?_, ?_⟩
    · refine Nat.add_le_add_left ?_ D
      rw [he]
      exact Nat.le_add_left e j
    · have i1 : Int.ofNat c + Int.ofNat D = Int.ofNat (2 * H) + Int.ofNat j := congrArg Int.ofNat hj
      have i2 : Int.ofNat D = Int.ofNat j + Int.ofNat e := congrArg Int.ofNat he
      show (0 - Int.ofNat H) + Int.ofNat D = (Int.ofNat c - Int.ofNat H) + (Int.ofNat D + Int.ofNat e) + Int.ofNat (2 * H) * (-1)
      calc (0 - Int.ofNat H) + Int.ofNat D = (0 - Int.ofNat H) + (Int.ofNat j + Int.ofNat e) := by rw [i2]
        _ = (Int.ofNat (2 * H) + Int.ofNat j) - Int.ofNat H + Int.ofNat e + Int.ofNat (2 * H) * (-1) := by lib_int
        _ = (Int.ofNat c + Int.ofNat D) - Int.ofNat H + Int.ofNat e + Int.ofNat (2 * H) * (-1) := by rw [i1]
        _ = (Int.ofNat c - Int.ofNat H) + (Int.ofNat D + Int.ofNat e) + Int.ofNat (2 * H) * (-1) := by lib_int

theorem near_nxt (H D t : Nat) (h : t ≤ D ∨ 2 * H ≤ t + D) : nxt H t ≤ D + 1 ∨ 2 * H ≤ nxt H t + (D + 1) := by
  unfold nxt
  cases Nat.decEq (t + 1) (2 * H) with
  | isTrue e => rw [if_pos e]; exact Or.inl (Nat.zero_le _)
  | isFalse n =>
    rw [if_neg n]
    cases h with
    | inl h => exact Or.inl (Nat.succ_le_succ h)
    | inr h =>
      refine Or.inr (Nat.le_trans h ?_)
      exact Nat.add_le_add (Nat.le_add_right t 1) (Nat.le_add_right D 1)

theorem near_step (H D t : Nat) (h : t ≤ D ∨ 2 * H ≤ t + D) : t ≤ D + 1 ∨ 2 * H ≤ t + (D + 1) :=
  h.elim (fun h => Or.inl (Nat.le_trans h (Nat.le_add_right D 1)))
    (fun h => Or.inr (Nat.le_trans h (Nat.add_le_add_left (Nat.le_add_right D 1) t)))

theorem site_near (H D t c1 c2 c3 : Nat) (ht : t < 2 * H) (h1 : c1 < 2 * H) (h2 : c2 < 2 * H) (h3 : c3 < 2 * H)
    (n : t ≤ D ∨ 2 * H ≤ t + D) (n1 : c1 ≤ D) (n2 : c2 ≤ D) (n3 : c3 ≤ D) : dT H D (site H t c1 c2 c3) (o4 H) :=
  ⟨dc_of_near H D t ht n, dc_of_near H D c1 h1 (Or.inl n1), dc_of_near H D c2 h2 (Or.inl n2), dc_of_near H D c3 h3 (Or.inl n3)⟩

/-- two plaquettes with a common link are at distance at most 2 -/
theorem inQ_dT (H l : Nat) (p p' : Site × (Dir × Dir)) (hp : InBoxB H p.1) (hp' : InBoxB H p'.1)
    (h1 : inQ l (quadOf H p) = true) (h2 : inQ l (quadOf H p') = true) : dT H 2 p.1 p'.1 := by
  have s1 := slot_spec l _ h1
  have s2 := slot_spec l _ h2
  obtain ⟨z, pl⟩ := p
  obtain ⟨z', pl'⟩ := p'
  obtain ⟨w, ρ, ew, dw, bw⟩ := slot_site H z pl hp _ s1.2
  obtain ⟨w', ρ', ew', dw', bw'⟩ := slot_site H z' pl' hp' _ s2.2
  have e : linkIdx H w ρ = linkIdx H w' ρ' := by rw [← ew, ← ew', s1.1, s2.1]
  have ww := (linkIdx_injB H w w' ρ ρ' bw bw' e).1
  rw [← ww] at dw'
  exact dT_trans H 1 1 z w z' dw (dT_symm H 1 z' w dw')

/-- a plaquette containing a near link is near -/
theorem link_start (H D l s k1 k2 k3 μ : Nat) (hs : s < 2 * H) (h1 : k1 < 2 * H) (h2 : k2 < 2 * H) (h3 : k3 < 2 * H)
    (hμ : μ < 4) (el : l = idxL H s k1 k2 k3 μ) (hd : dT H D (site H s k1 k2 k3) (o4 H)) (a : Site × (Dir × Dir))
    (ha : InBoxB H a.1) (hq : inQ l (quadOf H a) = true) : dT H (D + 2) a.1 (o4 H) := by
  have hl : inQ l (quadOf H (site H s k1 k2 k3, MaskCover.planeOf μ)) = true := by
    rw [el]
    exact MaskCover.link_in_quad H s k1 k2 k3 μ hμ
  have hb : InBoxB H (site H s k1 k2 k3) := mem_sites H _ (MemSite.mem_site H s k1 k2 k3 hs h1 h2 h3)
  have t := dT_trans H _ _ _ _ _ (inQ_dT H l a (site H s k1 k2 k3, MaskCover.planeOf μ) ha hb hq hl) hd
  rw [Nat.add_comm 2 D] at t
  exact t

/-- **a plaquette touching the quadruple lies near the origin** -/
theorem start_tq (H D t c1 c2 c3 ν d1 d2 d3 : Nat) (ht : t < 2 * H) (c : Cd (2 * H) c1 c2 c3 ν d1 d2 d3)
    (cD : Cd (D + 1) c1 c2 c3 ν d1 d2 d3) (n : t ≤ D ∨ 2 * H ≤ t + D) (a : Site × (Dir × Dir)) (ha : InBoxB H a.1)
    (h : touch (vecT (nLinks H) (quadOf H a)) (vecT (nLinks H) (tq H t c1 c2 c3 ν d1 d2 d3)) = true) :
    dT H (D + 1 + 2) a.1 (o4 H) := by
  obtain ⟨l, g1, g2⟩ := ZdDist.touch_ex _ _ h
  have q1 := nzb_nth_vecT _ _ l g1
  have q2 := inQ_mem l _ (nzb_nth_vecT _ _ l g2)
  have m1 := Nat.le_of_lt cD.h1
  have m2 := Nat.le_of_lt cD.h2
  have m3 := Nat.le_of_lt cD.h3
  have n' := near_step H D t n
  cases q2 with
  | inl e =>
    exact link_start H (D + 1) l t c1 c2 c3 0 ht c.h1 c.h2 c.h3 (Nat.succ_pos 3) e
      (site_near H (D + 1) t c1 c2 c3 ht c.h1 c.h2 c.h3 n' m1 m2 m3) a ha q1
  | inr q2 =>
    cases q2 with
    | inl e =>
      exact link_start H (D + 1) l (nxt H t) c1 c2 c3 ν (nxt_lt H t ht) c.h1 c.h2 c.h3 c.hν e
        (site_near H (D + 1) (nxt H t) c1 c2 c3 (nxt_lt H t ht) c.h1 c.h2 c.h3 (near_nxt H D t n) m1 m2 m3) a ha q1
    | inr q2 =>
      cases q2 with
      | inl e =>
        exact link_start H (D + 1) l t d1 d2 d3 0 ht c.k1 c.k2 c.k3 (Nat.succ_pos 3) e
          (site_near H (D + 1) t d1 d2 d3 ht c.k1 c.k2 c.k3 n' (Nat.le_of_lt cD.k1) (Nat.le_of_lt cD.k2) (Nat.le_of_lt cD.k3))
          a ha q1
      | inr q2 =>
        cases q2 with
        | inl e =>
          exact link_start H (D + 1) l t c1 c2 c3 ν ht c.h1 c.h2 c.h3 c.hν e
            (site_near H (D + 1) t c1 c2 c3 ht c.h1 c.h2 c.h3 n' m1 m2 m3) a ha q1
        | inr q2 => exact False.elim q2

/-! ## two boxes -/

/-- **the quadruple of the larger box** -/
theorem phi_tq (H d t c1 c2 c3 ν d1 d2 d3 : Nat) (ht : t < 2 * H) (hc : t + 1 ≠ H) (c : Cd H c1 c2 c3 ν d1 d2 d3) :
    phiQ H d (tq H t c1 c2 c3 ν d1 d2 d3) = tq (H + d) (emb H d t) c1 c2 c3 ν d1 d2 d3 := by
  have c' := cd_mono (le_two H) c
  show (phi H d (idxL H t c1 c2 c3 0), phi H d (idxL H (nxt H t) c1 c2 c3 ν), phi H d (idxL H t d1 d2 d3 0),
      phi H d (idxL H t c1 c2 c3 ν)) =
    (idxL (H + d) (emb H d t) c1 c2 c3 0, idxL (H + d) (nxt (H + d) (emb H d t)) c1 c2 c3 ν,
      idxL (H + d) (emb H d t) d1 d2 d3 0, idxL (H + d) (emb H d t) c1 c2 c3 ν)
  rw [phi_idx H d t c1 c2 c3 0 c'.h1 c'.h2 c'.h3 (Nat.succ_pos 3), phi_idx H d (nxt H t) c1 c2 c3 ν c'.h1 c'.h2 c'.h3 c.hν,
    phi_idx H d t d1 d2 d3 0 c'.k1 c'.k2 c'.k3 (Nat.succ_pos 3), phi_idx H d t c1 c2 c3 ν c'.h1 c'.h2 c'.h3 c.hν,
    emb_nxt H d t ht hc, emb_lo H d c1 c.h1, emb_lo H d c2 c.h2, emb_lo H d c3 c.h3, emb_lo H d d1 c.k1,
    emb_lo H d d2 c.k2, emb_lo H d d3 c.k3]

/-- a time index that is the same in all boxes of half size at least h₀ -/
structure TM (h0 D : Nat) (τ : Nat → Nat) : Prop where
  lt : ∀ H, h0 ≤ H → τ H < 2 * H
  cut : ∀ H, h0 ≤ H → τ H + 1 ≠ H
  nr : ∀ H, h0 ≤ H → τ H ≤ D ∨ 2 * H ≤ τ H + D
  st : ∀ H d, h0 ≤ H → emb H d (τ H) = τ (H + d)

/-- a fixed time near the bottom -/
theorem tm_lo (a h0 D : Nat) (ha : a + 1 < h0) (hD : a ≤ D) : TM h0 D (fun _ => a) where
  lt := fun H hH => Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_of_succ_lt ha) hH) (le_two H)
  cut := fun H hH => Nat.ne_of_lt (Nat.lt_of_lt_of_le ha hH)
  nr := fun _ _ => Or.inl hD
  st := fun H d hH => emb_lo H d a (Nat.lt_of_lt_of_le (Nat.lt_of_succ_lt ha) hH)

/-- the mirror time of a -/
def hi (a H : Nat) : Nat := 2 * H - (a + 1)

theorem hi_add (a H : Nat) (h : a + 1 ≤ H) : hi a H + (a + 1) = 2 * H := LibNatSub.sub_add (Nat.le_trans h (le_two H))

theorem hi_uniq (a H b : Nat) (h : b + (a + 1) = 2 * H) : hi a H = b := by
  unfold hi
  rw [← h]
  exact LibNatSub.add_sub_r b (a + 1)

theorem hi_ge (a H : Nat) (h : a + 1 ≤ H) : H ≤ hi a H := by
  refine le_cancel_r (a + 1) ?_
  rw [hi_add a H h, Nat.two_mul]
  exact Nat.add_le_add_left h H

/-- a fixed time near the top -/
theorem tm_hi (a h0 D : Nat) (ha : a + 1 < h0) (hD : a + 1 ≤ D) : TM h0 D (hi a) where
  lt := fun H hH => by
    have e := hi_add a H (Nat.le_trans (Nat.le_of_lt ha) hH)
    rw [← e]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le a)) _)
  cut := fun H hH e => by
    have g := hi_ge a H (Nat.le_trans (Nat.le_of_lt ha) hH)
    have g' : hi a H + 1 ≤ hi a H := by
      rw [e]
      exact g
    exact Nat.not_succ_le_self _ g'
  nr := fun H hH => Or.inr (by
    rw [← hi_add a H (Nat.le_trans (Nat.le_of_lt ha) hH)]
    exact Nat.add_le_add_left hD _)
  st := fun H d hH => by
    have hl := Nat.le_trans (Nat.le_of_lt ha) hH
    rw [emb_hi H d _ (hi_ge a H hl)]
    refine (hi_uniq a (H + d) _ ?_).symm
    rw [two_add, ← hi_add a H hl]
    lib_nat

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

/-- the plaquette at the time index τ H -/
def X1 (τ : Nat → Nat) (c1 c2 c3 ν d1 d2 d3 H : Nat) : MP := wq G.N (tq H (τ H) c1 c2 c3 ν d1 d2 d3)

/-- its support -/
def p1 (τ : Nat → Nat) (c1 c2 c3 ν d1 d2 d3 H : Nat) : List Nat := vecT (nLinks H) (tq H (τ H) c1 c2 c3 ν d1 d2 d3)

theorem vi_on (S : List Bool) (q : Quad) (hS : ∀ l, inQ l q = true → nthB S l = true) :
    BlockDep.VarsIn (2 * G.N * G.N) S (wq G.N q) :=
  vi_wq G S q (hS _ (MaskCover.mc_or_l (MaskCover.mc_beq_self _)))
    (hS _ (MaskCover.mc_or_r (MaskCover.mc_or_l (MaskCover.mc_beq_self _))))
    (hS _ (MaskCover.mc_or_r (MaskCover.mc_or_r (MaskCover.mc_or_l (MaskCover.mc_beq_self _)))))
    (hS _ (MaskCover.mc_or_r (MaskCover.mc_or_r (MaskCover.mc_or_r (MaskCover.mc_beq_self _)))))

theorem in_vec (H : Nat) (q : Quad) (hq : q.1 < nLinks H ∧ q.2.1 < nLinks H ∧ q.2.2.1 < nLinks H ∧ q.2.2.2 < nLinks H)
    (l : Nat) (h : inQ l q = true) : nzb (nthN (vecT (nLinks H) q) l) = true := by
  have hl : l < nLinks H := by
    cases inQ_mem l q h with
    | inl e => rw [e]; exact hq.1
    | inr m => cases m with
      | inl e => rw [e]; exact hq.2.1
      | inr m => cases m with
        | inl e => rw [e]; exact hq.2.2.1
        | inr m => cases m with
          | inl e => rw [e]; exact hq.2.2.2
          | inr m => exact False.elim m
  rw [← MaskCover.nthB_mapN, GapWilson.nthB_vec (nLinks H) q l hl]
  exact h

variable (w h0 D : Nat) (hw : w ≤ h0) (hwD : w ≤ D + 1) (c1 c2 c3 ν d1 d2 d3 : Nat) (cd : Cd w c1 c2 c3 ν d1 d2 d3)

include hw cd in
theorem cd2 (H : Nat) (hH : h0 ≤ H) : Cd (2 * H) c1 c2 c3 ν d1 d2 d3 :=
  cd_mono (Nat.le_trans (Nat.le_trans hw hH) (le_two H)) cd

include hw cd in
theorem vars_one (τ : Nat → Nat) (tm : TM h0 D τ) (H : Nat) (hH : h0 ≤ H) :
    BlockDep.VarsIn (2 * G.N * G.N) (AreaUpper.tr (nLinks H)) (X1 G τ c1 c2 c3 ν d1 d2 d3 H) := by
  have l := tq_lt H (τ H) c1 c2 c3 ν d1 d2 d3 (tm.lt H hH) (cd2 w h0 hw c1 c2 c3 ν d1 d2 d3 cd H hH)
  exact vi_wq G _ _ (Reach.nth_tr _ _ l.1) (Reach.nth_tr _ _ l.2.1) (Reach.nth_tr _ _ l.2.2.1) (Reach.nth_tr _ _ l.2.2.2)

include hw cd in
theorem same_one (hN : 0 < G.N) (τ : Nat → Nat) (tm : TM h0 D τ) (H d : Nat) (hH : h0 ≤ H) :
    Same G H d (X1 G τ c1 c2 c3 ν d1 d2 d3 H) (X1 G τ c1 c2 c3 ν d1 d2 d3 (H + d)) := fun ρ => by
  unfold X1
  rw [wq_val G.N hN H d ρ, phi_tq H d (τ H) c1 c2 c3 ν d1 d2 d3 (tm.lt H hH) (tm.cut H hH) (cd_mono (Nat.le_trans hw hH) cd),
    tm.st H d hH]

include hw hwD cd in
/-- **one plaquette** -/
theorem fam_one (hN : 0 < G.N) (τ : Nat → Nat) (tm : TM h0 D τ) :
    BoxConv.Fam G h hh (4 * 24 + 4 * 24) h0 (D + 1) (p1 τ c1 c2 c3 ν d1 d2 d3) (X1 G τ c1 c2 c3 ν d1 d2 d3) where
  ob := fun H hH => by
    have c2' := cd2 w h0 hw c1 c2 c3 ν d1 d2 d3 cd H hH
    have l := tq_lt H (τ H) c1 c2 c3 ν d1 d2 d3 (tm.lt H hH) c2'
    exact {
      len := vecT_len _ _
      deg := Nat.le_trans (deg_any H _) (Nat.le_add_right _ _)
      bd := bd_wq G h hh H hN _ l
      dep := BlockDep.dep_blocks G.N _ _ (vi_on G _ _ (fun l' hl' => by
        unfold p1
        rw [MaskCover.nthB_mapN]
        exact in_vec H _ l l' hl'))
      start := fun a ha t => start_tq H D (τ H) c1 c2 c3 ν d1 d2 d3 (tm.lt H hH) c2' (cd_mono hwD cd) (tm.nr H hH) a ha t }
  vars := fun H hH => vars_one G w h0 D hw c1 c2 c3 ν d1 d2 d3 cd τ tm H hH
  same := fun H d hH => same_one G w h0 D hw c1 c2 c3 ν d1 d2 d3 cd hN τ tm H d hH

/-- the product of the plaquettes at two times -/
def X2 (τ τ' : Nat → Nat) (c1 c2 c3 ν d1 d2 d3 H : Nat) : MP :=
  mpMul (X1 G τ c1 c2 c3 ν d1 d2 d3 H) (X1 G τ' c1 c2 c3 ν d1 d2 d3 H)

def p2 (τ τ' : Nat → Nat) (c1 c2 c3 ν d1 d2 d3 H : Nat) : List Nat :=
  GKS.zadd (p1 τ c1 c2 c3 ν d1 d2 d3 H) (p1 τ' c1 c2 c3 ν d1 d2 d3 H)

include hw hwD cd in
/-- **the product of two plaquettes** -/
theorem fam_two (hN : 0 < G.N) (τ τ' : Nat → Nat) (tm : TM h0 D τ) (tm' : TM h0 D τ') :
    BoxConv.Fam G h hh (4 * 24 + 4 * 24) h0 (D + 1) (p2 τ τ' c1 c2 c3 ν d1 d2 d3) (X2 G τ τ' c1 c2 c3 ν d1 d2 d3) where
  ob := fun H hH => by
    have c2' := cd2 w h0 hw c1 c2 c3 ν d1 d2 d3 cd H hH
    have l := tq_lt H (τ H) c1 c2 c3 ν d1 d2 d3 (tm.lt H hH) c2'
    have l' := tq_lt H (τ' H) c1 c2 c3 ν d1 d2 d3 (tm'.lt H hH) c2'
    have e1 : (p1 τ c1 c2 c3 ν d1 d2 d3 H).length = nLinks H := vecT_len _ _
    have e2 : (p1 τ' c1 c2 c3 ν d1 d2 d3 H).length = nLinks H := vecT_len _ _
    have b := BoundE.bd_mul ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) ratR.one ratR.one _ _
      (bd_wq G h hh H hN _ l) (bd_wq G h hh H hN _ l')
    rw [ratR.one_mul] at b
    exact {
      len := by
        unfold p2
        rw [ObsClus.len_zadd _ _ (Nat.le_of_eq (e2.trans e1.symm))]
        exact e1
      deg := by
        unfold p2
        rw [ZdDegree.cnt_map_eq _ _ (fun r => TouchCount.touch_zadd r _ _)]
        exact Nat.le_trans (TouchCount.cnt_or _ _ _) (Nat.add_le_add (deg_any H _) (deg_any H _))
      bd := b
      dep := BlockDep.dep_blocks G.N _ _ (BlockDep.vi_mul _ _
        (vi_on G _ _ (fun k hk => by
          unfold p2
          rw [MaskCover.nthB_mapN]
          exact MaskCover.nth_zadd_l _ _ k (in_vec H _ l k hk)))
        (vi_on G _ _ (fun k hk => by
          unfold p2
          rw [MaskCover.nthB_mapN]
          exact MaskCover.nth_zadd_r _ _ k (in_vec H _ l' k hk))))
      start := fun a ha t => by
        unfold p2 at t
        rw [TouchCount.touch_zadd] at t
        exact (or_t t).elim
          (start_tq H D (τ H) c1 c2 c3 ν d1 d2 d3 (tm.lt H hH) c2' (cd_mono hwD cd) (tm.nr H hH) a ha)
          (start_tq H D (τ' H) c1 c2 c3 ν d1 d2 d3 (tm'.lt H hH) c2' (cd_mono hwD cd) (tm'.nr H hH) a ha) }
  vars := fun H hH => BlockDep.vi_mul _ _ (vars_one G w h0 D hw c1 c2 c3 ν d1 d2 d3 cd τ tm H hH)
    (vars_one G w h0 D hw c1 c2 c3 ν d1 d2 d3 cd τ' tm' H hH)
  same := fun H d hH ρ => by
    unfold X2
    rw [evP_mul, evP_mul, same_one G w h0 D hw c1 c2 c3 ν d1 d2 d3 cd hN τ tm H d hH ρ,
      same_one G w h0 D hw c1 c2 c3 ν d1 d2 d3 cd hN τ' tm' H d hH ρ]

end

end LatQuad

#print axioms LatQuad.ev_tq
#print axioms LatQuad.deg_any
#print axioms LatQuad.dc_of_near
#print axioms LatQuad.start_tq
#print axioms LatQuad.phi_tq
#print axioms LatQuad.tm_lo
#print axioms LatQuad.tm_hi
#print axioms LatQuad.fam_one
#print axioms LatQuad.fam_two
