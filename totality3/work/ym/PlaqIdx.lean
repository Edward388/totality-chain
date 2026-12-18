/-
  ym/PlaqIdx — T45C-g5 step g5-9c (ii): the plaquettes of the periodic box of half size H inside the box of half size
  H + d.  The plaquette with index coordinates (t, c, plane) goes to the one with mapped coordinates (ym/BoxMap).  On
  positions in the plaquette lists this is an injection φ; away from the cut the four links go to the four links, so
  the plaquette variables have equal values.
    phiQ, link_val, wq_val   a plaquette with renumbered links has the value at ρ ∘ phiV
    sh_emb, quad_emb         away from the cut: shifted sites and link quadruples are mapped
    getA_inj, getA_ex        positions in a list without repetitions
    plaq_idx                 **the injection φ of positions**
  Lean 4 core only, no axioms.
-/
import ym.PlaqMap
import ym.SitePlaq
import ym.MemSite
import ym.GapWilson

namespace PlaqIdx

open YMChain hiding Site sites up planes tsh
open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem PlaqAlg PlaqEv PlaqRefl SiteSum SitePlaq
  TorusSites TorusDeg TorusFar TorusSh WilsonMatch GapWilson BoxMap PlaqMap InjCount

/-! ## values -/

def phiQ (H d : Nat) (q : Quad) : Quad := (phi H d q.1, phi H d q.2.1, phi H d q.2.2.1, phi H d q.2.2.2)

theorem link_val (N H d : Nat) (ρ : Nat → Q) (k i j : Nat) (hi : i < N) (hj : j < N) :
    evCM (ρE N H d ρ) (cmVar N (k * (2 * N * N))) i j = evCM ρ (cmVar N (phi H d k * (2 * N * N))) i j := by
  rw [MatEval.ev_cmVar, MatEval.ev_cmVar]
  have m : ∀ r, r < 2 * N * N → ρE N H d ρ (k * (2 * N * N) + r) = ρ (phi H d k * (2 * N * N) + r) := fun r hr =>
    congrArg ρ (phiV_mv (2 * N * N) H d (k + 1) k r (Nat.lt_succ_self k) hr)
  have m0 := m _ (MatEval.coord_lt0 N i j hi hj)
  have m1 := m _ (MatEval.coord_lt1 N i j hi hj)
  exact MatEval.pair_eq m0 m1

/-- **the plaquette variable of renumbered links** -/
theorem wq_val (N : Nat) (hN : 0 < N) (H d : Nat) (ρ : Nat → Q) (q : Quad) :
    evP (ρE N H d ρ) (wq N q) = evP ρ (wq N (phiQ H d q)) := by
  have a := wM_ev N hN (ρE N H d ρ) q
  have b := wM_ev N hN ρ (phiQ H d q)
  have e : evP (ρE N H d ρ) (rq N q) = evP ρ (rq N (phiQ H d q)) :=
    plaq_same ρ (ρE N H d ρ) N (cmVar N (q.1 * (2 * N * N))) (cmVar N (q.2.1 * (2 * N * N)))
      (cmVar N (q.2.2.1 * (2 * N * N))) (cmVar N (q.2.2.2 * (2 * N * N))) (cmVar N (phi H d q.1 * (2 * N * N)))
      (cmVar N (phi H d q.2.1 * (2 * N * N))) (cmVar N (phi H d q.2.2.1 * (2 * N * N)))
      (cmVar N (phi H d q.2.2.2 * (2 * N * N)))
      (fun i j hi hj => link_val N H d ρ q.1 i j hi hj) (fun i j hi hj => link_val N H d ρ q.2.1 i j hi hj)
      (fun i j hi hj => link_val N H d ρ q.2.2.1 i j hi hj) (fun i j hi hj => link_val N H d ρ q.2.2.2 i j hi hj)
  rw [e] at a
  exact a.trans b.symm

/-! ## geometry -/

/-- the mapped site -/
def eSite (H d t c1 c2 c3 : Nat) : Site := site (H + d) (emb H d t) (emb H d c1) (emb H d c2) (emb H d c3)

/-- no coordinate of the site is at the cut -/
def NoCut (H t c1 c2 c3 : Nat) : Prop := t + 1 ≠ H ∧ c1 + 1 ≠ H ∧ c2 + 1 ≠ H ∧ c3 + 1 ≠ H

theorem sh_emb (H d t c1 c2 c3 : Nat) (h0 : t < 2 * H) (h1 : c1 < 2 * H) (h2 : c2 < 2 * H) (h3 : c3 < 2 * H)
    (n : NoCut H t c1 c2 c3) (μ : Dir) : ∃ t' a b c, t' < 2 * H ∧ a < 2 * H ∧ b < 2 * H ∧ c < 2 * H ∧
      (site H t c1 c2 c3).sh H μ = site H t' a b c ∧ (eSite H d t c1 c2 c3).sh (H + d) μ = eSite H d t' a b c := by
  unfold eSite
  cases μ with
  | d0 => exact ⟨nxt H t, c1, c2, c3, nxt_lt H t h0, h1, h2, h3, sh_site0 H t c1 c2 c3, by
      rw [sh_site0, emb_nxt H d t h0 n.1]⟩
  | d1 => exact ⟨t, nxt H c1, c2, c3, h0, nxt_lt H c1 h1, h2, h3, sh_site1 H t c1 c2 c3, by
      rw [sh_site1, emb_nxt H d c1 h1 n.2.1]⟩
  | d2 => exact ⟨t, c1, nxt H c2, c3, h0, h1, nxt_lt H c2 h2, h3, sh_site2 H t c1 c2 c3, by
      rw [sh_site2, emb_nxt H d c2 h2 n.2.2.1]⟩
  | d3 => exact ⟨t, c1, c2, nxt H c3, h0, h1, h2, nxt_lt H c3 h3, sh_site3 H t c1 c2 c3, by
      rw [sh_site3, emb_nxt H d c3 h3 n.2.2.2]⟩

theorem link_emb (H d t c1 c2 c3 : Nat) (h1 : c1 < 2 * H) (h2 : c2 < 2 * H) (h3 : c3 < 2 * H) (μ : Dir) :
    linkIdx (H + d) (eSite H d t c1 c2 c3) μ = phi H d (linkIdx H (site H t c1 c2 c3) μ) := by
  unfold eSite
  rw [linkIdx_site, linkIdx_site, phi_idx H d t c1 c2 c3 μ.idx h1 h2 h3 (TorusIdx.idx_lt μ)]

/-- **the link quadruple of a plaquette away from the cut** -/
theorem quad_emb (H d t c1 c2 c3 : Nat) (h0 : t < 2 * H) (h1 : c1 < 2 * H) (h2 : c2 < 2 * H) (h3 : c3 < 2 * H)
    (n : NoCut H t c1 c2 c3) (pl : Dir × Dir) :
    quadOf (H + d) (eSite H d t c1 c2 c3, pl) = phiQ H d (quadOf H (site H t c1 c2 c3, pl)) := by
  obtain ⟨t', a, b, c, _, l1, l2, l3, e1, e2⟩ := sh_emb H d t c1 c2 c3 h0 h1 h2 h3 n pl.1
  obtain ⟨t2, a2, b2, c', _, k1, k2, k3, f1, f2⟩ := sh_emb H d t c1 c2 c3 h0 h1 h2 h3 n pl.2
  show (linkIdx (H + d) (eSite H d t c1 c2 c3) pl.1, linkIdx (H + d) ((eSite H d t c1 c2 c3).sh (H + d) pl.1) pl.2,
      linkIdx (H + d) ((eSite H d t c1 c2 c3).sh (H + d) pl.2) pl.1, linkIdx (H + d) (eSite H d t c1 c2 c3) pl.2) =
    (phi H d (linkIdx H (site H t c1 c2 c3) pl.1), phi H d (linkIdx H ((site H t c1 c2 c3).sh H pl.1) pl.2),
      phi H d (linkIdx H ((site H t c1 c2 c3).sh H pl.2) pl.1), phi H d (linkIdx H (site H t c1 c2 c3) pl.2))
  rw [e1, e2, f1, f2, link_emb H d t c1 c2 c3 h1 h2 h3, link_emb H d t c1 c2 c3 h1 h2 h3,
    link_emb H d t' a b c l1 l2 l3, link_emb H d t2 a2 b2 c' k1 k2 k3]

/-! ## positions -/

section
variable {A : Type} (d0 : A)

theorem getA_ex : ∀ (l : List A) (x : A), memL x l → ∃ i, i < l.length ∧ getA d0 l i = x
  | [], _, h => h.elim
  | a :: l, x, h => by
    cases h with
    | inl e => exact ⟨0, Nat.succ_pos _, e.symm⟩
    | inr h =>
      obtain ⟨i, hi, e⟩ := getA_ex l x h
      exact ⟨i + 1, Nat.succ_lt_succ hi, e⟩

theorem getA_inj : ∀ (l : List A), nodupL l → ∀ i j, i < l.length → j < l.length → getA d0 l i = getA d0 l j → i = j
  | [], _, _, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | _ :: _, _, 0, 0, _, _, _ => rfl
  | a :: l, hnd, 0, j + 1, _, h', e => by
    have e' : a = getA d0 l j := e
    exact absurd (by rw [e']; exact getA_mem d0 l j (Nat.lt_of_succ_lt_succ h')) hnd.1
  | a :: l, hnd, i + 1, 0, h, _, e => by
    have e' : a = getA d0 l i := e.symm
    exact absurd (by rw [e']; exact getA_mem d0 l i (Nat.lt_of_succ_lt_succ h)) hnd.1
  | _ :: l, hnd, i + 1, j + 1, h, h', e =>
    congrArg Nat.succ (getA_inj l hnd.2 i j (Nat.lt_of_succ_lt_succ h) (Nat.lt_of_succ_lt_succ h') e)

theorem nthQ_map (f : A → Quad) : ∀ (l : List A) (i : Nat), i < l.length → nthQ (l.map f) i = f (getA d0 l i)
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: l, i + 1, h => nthQ_map f l i (Nat.lt_of_succ_lt_succ h)

end

theorem choiceN (P : Nat → Nat → Prop) : ∀ n : Nat, (∀ k, k < n → ∃ w, P k w) → ∃ w : Nat → Nat, ∀ k, k < n → P k (w k)
  | 0, _ => ⟨fun _ => 0, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | n + 1, h => by
    obtain ⟨w, hw⟩ := choiceN P n (fun k hk => h k (Nat.lt_succ_of_lt hk))
    obtain ⟨x, hx⟩ := h n (Nat.lt_succ_self n)
    refine ⟨fun k => if k = n then x else w k, fun k hk => ?_⟩
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with
    | inl g =>
      show P k (if k = n then x else w k)
      rw [if_neg (Nat.ne_of_lt g)]
      exact hw k g
    | inr g =>
      show P k (if k = n then x else w k)
      rw [if_pos g, g]
      exact hx

/-- the default plaquette -/
def p00 : Site × (Dir × Dir) := (site 0 0 0 0 0, (Dir.d0, Dir.d0))

/-- position i of the small box and position j of the large box carry the same plaquette -/
def Im (H d i j : Nat) : Prop := ∃ t c1 c2 c3 pl, t < 2 * H ∧ c1 < 2 * H ∧ c2 < 2 * H ∧ c3 < 2 * H ∧
  getA p00 (PL H) i = (site H t c1 c2 c3, pl) ∧ getA p00 (PL (H + d)) j = (eSite H d t c1 c2 c3, pl)

theorem site_ex (H : Nat) (z : Site) (hz : TorusSh.InBoxB H z) : ∃ t c1 c2 c3, t < 2 * H ∧ c1 < 2 * H ∧ c2 < 2 * H ∧ c3 < 2 * H ∧
    z = site H t c1 c2 c3 := by
  obtain ⟨⟨t, h0, e0⟩, ⟨c1, h1, e1⟩, ⟨c2, h2, e2⟩, ⟨c3, h3, e3⟩⟩ := hz
  have k : ∀ (a : Int) (c : Nat), a + Int.ofNat H = Int.ofNat c → a = Int.ofNat c - Int.ofNat H := fun a c e => by
    rw [← e]; lib_int
  exact ⟨t, c1, c2, c3, h0, h1, h2, h3, TorusIdx.site_ext _ _ (k _ _ e0) (k _ _ e1) (k _ _ e2) (k _ _ e3)⟩

theorem site_inj (H t c1 c2 c3 t' c1' c2' c3' : Nat) (e : site H t c1 c2 c3 = site H t' c1' c2' c3') :
    t = t' ∧ c1 = c1' ∧ c2 = c2' ∧ c3 = c3' :=
  ⟨coord_inj H _ _ (congrArg Open.YangMills.Site.c0 e), coord_inj H _ _ (congrArg Open.YangMills.Site.c1 e),
    coord_inj H _ _ (congrArg Open.YangMills.Site.c2 e), coord_inj H _ _ (congrArg Open.YangMills.Site.c3 e)⟩

theorem im_ex (H d i : Nat) (hi : i < (PL H).length) : ∃ j, j < (PL (H + d)).length ∧ Im H d i j := by
  have m := mem_PL H _ (getA_mem p00 (PL H) i hi)
  obtain ⟨t, c1, c2, c3, h0, h1, h2, h3, e⟩ := site_ex H _ (mem_sites H _ m.1)
  have ms : memL (eSite H d t c1 c2 c3) (sites (H + d)) :=
    MemSite.mem_site (H + d) _ _ _ _ (emb_lt H d t h0) (emb_lt H d c1 h1) (emb_lt H d c2 h2) (emb_lt H d c3 h3)
  have mp : memL (eSite H d t c1 c2 c3, (getA p00 (PL H) i).2) (PL (H + d)) :=
    mem_cat_of blkP _ _ (sites (H + d)) ms (mem_map_of (fun pl => (eSite H d t c1 c2 c3, pl)) _ planes m.2)
  obtain ⟨j, hj, ej⟩ := getA_ex p00 _ _ mp
  exact ⟨j, hj, t, c1, c2, c3, (getA p00 (PL H) i).2, h0, h1, h2, h3, by rw [← e], ej⟩

/-- **the injection of plaquette positions** -/
theorem plaq_idx (H d : Nat) : ∃ φ : Nat → Nat, (∀ i, i < (PL H).length → φ i < (PL (H + d)).length) ∧
    (∀ i j, i < (PL H).length → j < (PL H).length → φ i = φ j → i = j) ∧
    (∀ i, i < (PL H).length → Im H d i (φ i)) := by
  obtain ⟨φ, hφ⟩ := choiceN (fun i j => j < (PL (H + d)).length ∧ Im H d i j) (PL H).length (im_ex H d)
  refine ⟨φ, fun i hi => (hφ i hi).1, fun i j hi hj e => ?_, fun i hi => (hφ i hi).2⟩
  obtain ⟨t, c1, c2, c3, pl, _, _, _, _, a1, a2⟩ := (hφ i hi).2
  obtain ⟨t', c1', c2', c3', pl', _, _, _, _, b1, b2⟩ := (hφ j hj).2
  rw [← e, a2] at b2
  have s := site_inj (H + d) _ _ _ _ _ _ _ _ (congrArg Prod.fst b2)
  have p : pl = pl' := congrArg Prod.snd b2
  rw [← emb_inj H d _ _ s.1, ← emb_inj H d _ _ s.2.1, ← emb_inj H d _ _ s.2.2.1, ← emb_inj H d _ _ s.2.2.2, ← p, ← a1] at b1
  exact getA_inj p00 (PL H) (nodup_PL H) i j hi hj b1.symm

end PlaqIdx

#print axioms PlaqIdx.wq_val
#print axioms PlaqIdx.quad_emb
#print axioms PlaqIdx.getA_inj
#print axioms PlaqIdx.im_ex
#print axioms PlaqIdx.plaq_idx
