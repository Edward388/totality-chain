/-
  ym/GapWilson — T45C-g1 step 45: strong-coupling clustering of the Wilson lattice gauge theory of stmt/clay/WilsonG on
  the periodic box, for every gauge group G of T45C (every Haar integral h, HaarOK G h), at every truncation order N.
    plaqL_eq        the plaquette list of ym/WilsonMatch is (PL H0).map quadOf (ym/TorusDeg)
    linkIdx_lt      the link index of a box site is < nLinks H0
    wpF             the plaquette variables w_p = Re tr U_p / N (p < number of plaquettes), 0 beyond
    zx_eq           the truncated-weight partition sum ZxE (weights 1 + Σ_{1≤k≤N} c_k β^k w_p^k, full mask) is the
                    integral of F · Π_p E_N(β w_p)
    ident           |ZxE(F) − Z_N(F)| ≤ Π_p E_N(β) − E_N(n β)   for |F| ≤ 1 certified (Z_N = stmt/clay/WilsonG.ZNG)
    gap_wilson      for two plaquettes p0, q0 of the box at periodic distance > 2R + 2:
                    −B Z₁² ≤ 2 (Z_{w_p w_q} Z₁ − Z_{w_p} Z_{w_q}) ≤ B Z₁²,  B = 4 (κ²)^ŝ (1+y)^ŝ u^R
                    for the truncated-weight sums Z = ZxE, together with the identification bound above for
                    F = 1, w_p, w_q, w_p w_q.
  Lean 4 core only, no axioms.
-/
import ym.TorusFar
import ym.WilsonMatch
import ym.ProdBridgeE
import ym.TruncGap
import ym.BlockDep
import ym.GapGen

namespace GapWilson

open YMChain hiding Site sites up planes tsh
open Closure Factor Seeds Degree Reach Indep Poly HaarE HaarPolyE DupAlgHE LibRat
  Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing TorusIdx TorusSh TorusSites TorusDeg TorusFar WilsonMatch

/-! ## lists -/

theorem app_nil' {A : Type} : ∀ l : List A, l ++ [] = l
  | [] => rfl
  | a :: l => congrArg (fun t => a :: t) (app_nil' l)

theorem map_app' {A B : Type} (f : A → B) : ∀ l m : List A, (l ++ m).map f = l.map f ++ m.map f
  | [], _ => rfl
  | a :: l, m => congrArg (fun t => f a :: t) (map_app' f l m)

theorem map_cat {A B : Type} (f : A → B) : ∀ ls : List (List A), (catL ls).map f = catL (ls.map (fun l => l.map f))
  | [] => rfl
  | l :: ls => by
    show (l ++ catL ls).map f = l.map f ++ catL (ls.map (fun l => l.map f))
    rw [map_app', map_cat f ls]

theorem map_congr' {A B : Type} (f g : A → B) (e : ∀ a, f a = g a) : ∀ l : List A, l.map f = l.map g
  | [] => rfl
  | a :: l => by
    show f a :: l.map f = g a :: l.map g
    rw [e a, map_congr' f g e l]

theorem quads_eq (H0 : Nat) (z : Site) : quads H0 z = (blkP z).map (quadOf H0) := by
  unfold quads blkP
  exact (TorusDeg.map_map' (fun pl => (z, pl)) (quadOf H0) planes).symm

/-- **the plaquette list of WilsonMatch is the list PL of TorusDeg** -/
theorem plaqL_eq (H0 : Nat) : plaqL H0 = (PL H0).map (quadOf H0) := by
  unfold plaqL PL
  rw [foldr_blk (fun z acc => quads H0 z ++ acc) (quads H0) (fun _ _ => rfl) [] (sites H0), app_nil', map_cat,
    TorusDeg.map_map']
  exact congrArg catL (map_congr' _ _ (fun z => quads_eq H0 z) (sites H0))

theorem nthL_mapQ (V : Quad → List Nat) : ∀ (l : List Quad) (i : Nat), i < l.length → nthL (l.map V) i = V (nthQ l i)
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: l, i + 1, h => nthL_mapQ V l i (Nat.lt_of_succ_lt_succ h)

theorem nthQ_mem : ∀ (l : List Quad) (i : Nat), i < l.length → memL (nthQ l i) l
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => Or.inl rfl
  | _ :: l, i + 1, h => Or.inr (nthQ_mem l i (Nat.lt_of_succ_lt_succ h))

theorem nthQ_ge : ∀ (l : List Quad) (i : Nat), l.length ≤ i → nthQ l i = (0, 0, 0, 0)
  | [], _, _ => rfl
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: l, i + 1, h => nthQ_ge l i (Nat.le_of_succ_le_succ h)

/-! ## link indices -/

theorem radix_lt {x X r n : Nat} (hx : x < X) (hr : r < n) : x * n + r < X * n := by
  have h1 : x * n + (r + 1) ≤ x * n + n := Nat.add_le_add (Nat.le_refl (x * n)) hr
  have h2 : x * n + n ≤ X * n := by
    rw [← succ_mul']
    exact Nat.mul_le_mul_right n hx
  exact Nat.le_trans h1 h2

/-- **the link index of a box site is below nLinks** -/
theorem linkIdx_lt (H : Nat) (z : Site) (μ : Dir) (hz : InBoxB H z) : linkIdx H z μ < nLinks H := by
  obtain ⟨c0, h0, e0⟩ := hz.1
  obtain ⟨c1, h1, e1⟩ := hz.2.1
  obtain ⟨c2, h2, e2⟩ := hz.2.2.1
  obtain ⟨c3, h3, e3⟩ := hz.2.2.2
  unfold linkIdx
  change (((Int.toNat (z.c0 + Int.ofNat H) * (2 * H) + Int.toNat (z.c1 + Int.ofNat H)) * (2 * H)
      + Int.toNat (z.c2 + Int.ofNat H)) * (2 * H) + Int.toNat (z.c3 + Int.ofNat H)) * 4 + μ.idx < nLinks H
  rw [toNat_c H _ _ e0, toNat_c H _ _ e1, toNat_c H _ _ e2, toNat_c H _ _ e3]
  have t0 : c0 < 1 * (2 * H) := by
    have s := radix_lt (x := 0) (X := 1) (Nat.le_refl 1) h0
    rw [Nat.zero_mul, Nat.zero_add] at s
    exact s
  exact radix_lt (radix_lt (radix_lt (radix_lt t0 h1) h2) h3) (idx_lt μ)

/-- the four links of a listed plaquette lie below nLinks -/
theorem quad_lt (H0 : Nat) (q : Quad) (hq : memL q (plaqL H0)) :
    q.1 < nLinks H0 ∧ q.2.1 < nLinks H0 ∧ q.2.2.1 < nLinks H0 ∧ q.2.2.2 < nLinks H0 := by
  rw [plaqL_eq] at hq
  obtain ⟨p, hp, e⟩ := mem_map' _ q _ hq
  have hz := mem_sites H0 p.1 (mem_PL H0 p hp).1
  rw [e]
  exact ⟨linkIdx_lt H0 _ _ hz, linkIdx_lt H0 _ _ (sh_in H0 _ hz _), linkIdx_lt H0 _ _ (sh_in H0 _ hz _),
    linkIdx_lt H0 _ _ hz⟩

theorem quadOf_lt (H0 : Nat) (p : Site × (Dir × Dir)) (hp : memL p (PL H0)) :
    (quadOf H0 p).1 < nLinks H0 ∧ (quadOf H0 p).2.1 < nLinks H0 ∧ (quadOf H0 p).2.2.1 < nLinks H0 ∧
      (quadOf H0 p).2.2.2 < nLinks H0 :=
  quad_lt H0 _ (by rw [plaqL_eq]; exact mem_map_of (quadOf H0) p _ hp)

/-! ## masks -/

theorem rng_len : ∀ k n, (rng k n).length = n
  | _, 0 => rfl
  | k, n + 1 => congrArg Nat.succ (rng_len (k + 1) n)

theorem padB_id : ∀ (L : Nat) (S : List Bool), S.length = L → padB L S = S
  | 0, [], _ => rfl
  | 0, _ :: _, h => Nat.noConfusion h
  | _ + 1, [], h => Nat.noConfusion h
  | L + 1, b :: S, h => congrArg (fun t => b :: t) (padB_id L S (Nat.succ.inj h))

theorem nthB_rng (g : Nat → Bool) : ∀ k n i, i < n → nthB ((rng k n).map g) i = g (k + i)
  | _, 0, _, h => absurd h (Nat.not_lt_zero _)
  | _, _ + 1, 0, _ => rfl
  | k, n + 1, i + 1, h => by
    show nthB ((rng (k + 1) n).map g) i = _
    rw [nthB_rng g (k + 1) n i (Nat.lt_of_succ_lt_succ h), Nat.add_assoc, Nat.add_comm 1 i]

theorem nthB_vec (L : Nat) (q : Quad) (b : Nat) (hb : b < L) : nthB ((vecT L q).map nzb) b = inQ b q := by
  unfold vecT
  rw [map_vfrom, nthB_rng _ 0 L b hb, Nat.zero_add]

theorem beq_self : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => beq_self n

theorem or_r (a b : Bool) (h : b = true) : (a || b) = true := by
  cases a with
  | false => exact h
  | true => rfl

theorem or_l (a b : Bool) (h : a = true) : (a || b) = true := by
  cases a with
  | false => exact Bool.noConfusion h
  | true => rfl

theorem inQ_1 (q : Quad) : inQ q.1 q = true := or_l _ _ (beq_self q.1)
theorem inQ_2 (q : Quad) : inQ q.2.1 q = true := or_r _ _ (or_l _ _ (beq_self q.2.1))
theorem inQ_3 (q : Quad) : inQ q.2.2.1 q = true := or_r _ _ (or_r _ _ (or_l _ _ (beq_self q.2.2.1)))
theorem inQ_4 (q : Quad) : inQ q.2.2.2 q = true := or_r _ _ (or_r _ _ (or_r _ _ (beq_self q.2.2.2)))

/-! ## the plaquette variables -/

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

/-- w_q = Re tr U_q / N for a link quadruple q -/
def wq (N : Nat) (q : Quad) : MP := PlaqW.wM N q.1 q.2.1 q.2.2.1 q.2.2.2

/-- the plaquette variables indexed by the position in plaqL (0 beyond) -/
def wpF (H0 i : Nat) : MP := cond (Nat.blt i (plaqL H0).length) (wq G.N (nthQ (plaqL H0) i)) (mpC ratR.zero)

theorem wpF_lt (H0 i : Nat) (hi : i < (plaqL H0).length) : wpF G H0 i = wq G.N (nthQ (plaqL H0) i) := by
  unfold wpF
  rw [show Nat.blt i (plaqL H0).length = true from Nat.ble_eq_true_of_le hi]
  rfl

theorem vi_wq (S : List Bool) (q : Quad) (h1 : nthB S q.1 = true) (h2 : nthB S q.2.1 = true)
    (h3 : nthB S q.2.2.1 = true) (h4 : nthB S q.2.2.2 = true) : BlockDep.VarsIn (2 * G.N * G.N) S (wq G.N q) :=
  BlockDep.vi_wM G.N _ _ _ _ S h1 h2 h3 h4

include hh in
theorem vi_powC (L : Nat) (S : List Bool) (w : MP) (hw : BlockDep.VarsIn (2 * G.N * G.N) S w) :
    ∀ k, BlockDep.VarsIn (2 * G.N * G.N) S (PowCertE.powC ratR ratO (HaarGenE.haarGen G h hh L) w k)
  | 0 => BlockDep.vi_C _ S _
  | k + 1 => BlockDep.vi_mul _ _ (vi_powC L S w hw k) hw

include hh in
theorem vi_sumC (L : Nat) (S : List Bool) (a : Nat → Q) (w : MP) (hw : BlockDep.VarsIn (2 * G.N * G.N) S w) :
    ∀ n, BlockDep.VarsIn (2 * G.N * G.N) S (PowCertE.sumC ratR ratO (HaarGenE.haarGen G h hh L) a w n)
  | 0 => BlockDep.vi_C _ S _
  | n + 1 => BlockDep.vi_app (vi_sumC L S a w hw n) (BlockDep.vi_mul _ _ (BlockDep.vi_C _ S _) (vi_powC G h hh L S w hw n))

/-- the vector list of the plaquettes -/
def PV (H0 : Nat) : List (List Nat) := (plaqL H0).map (vecT (nLinks H0))

theorem PV_eq (H0 : Nat) : PV H0 = (PL H0).map (fun p => vecT (nLinks H0) (quadOf H0 p)) := by
  unfold PV
  rw [plaqL_eq, TorusDeg.map_map']

theorem PV_len (H0 : Nat) : (PV H0).length = (plaqL H0).length := len_map' _ _

/-- the mask of plaquette i of PV contains its four links -/
theorem mask_links (H0 i : Nat) (hi : i < (plaqL H0).length) :
    let S := spP (nLinks H0) (PV H0) i
    let q := nthQ (plaqL H0) i
    nthB S q.1 = true ∧ nthB S q.2.1 = true ∧ nthB S q.2.2.1 = true ∧ nthB S q.2.2.2 = true := by
  intro S q
  have hl := quad_lt H0 q (nthQ_mem _ i hi)
  have eS : S = (vecT (nLinks H0) q).map nzb := by
    show padB (nLinks H0) ((nthL ((plaqL H0).map (vecT (nLinks H0))) i).map nzb) = _
    rw [nthL_mapQ _ _ i hi]
    exact padB_id _ _ ((len_map' _ _).trans (vecT_len _ _))
  rw [eS, nthB_vec _ q _ hl.1, nthB_vec _ q _ hl.2.1, nthB_vec _ q _ hl.2.2.1, nthB_vec _ q _ hl.2.2.2]
  exact ⟨inQ_1 q, inQ_2 q, inQ_3 q, inQ_4 q⟩

/-- the mask of an observable plaquette contains its four links -/
theorem obs_links (H0 : Nat) (p : Site × (Dir × Dir)) (hp : memL p (PL H0)) :
    let S := (vecT (nLinks H0) (quadOf H0 p)).map nzb
    let q := quadOf H0 p
    nthB S q.1 = true ∧ nthB S q.2.1 = true ∧ nthB S q.2.2.1 = true ∧ nthB S q.2.2.2 = true := by
  intro S q
  have hl := quadOf_lt H0 p hp
  show nthB ((vecT (nLinks H0) q).map nzb) q.1 = true ∧ _
  rw [nthB_vec _ q _ hl.1, nthB_vec _ q _ hl.2.1, nthB_vec _ q _ hl.2.2.1, nthB_vec _ q _ hl.2.2.2]
  exact ⟨inQ_1 q, inQ_2 q, inQ_3 q, inQ_4 q⟩

include hh in
/-- **the truncated weights depend only on their plaquette's links** (the hypothesis hfd of gap_HE) -/
theorem dep_weights (H0 : Nat) (a : Nat → Q) (n : Nat) (i : Nat) :
    depOn (spP (nLinks H0) (PV H0) i)
      ((HaarGenE.haarGen G h hh (nLinks H0)).ev (PowCertE.sumC ratR ratO (HaarGenE.haarGen G h hh (nLinks H0)) a (wpF G H0 i) n)) := by
  apply BlockDep.dep_blocks G.N
  apply vi_sumC G h hh
  cases e : Nat.blt i (plaqL H0).length with
  | true =>
    have hi : i < (plaqL H0).length := Nat.le_of_ble_eq_true e
    have m := mask_links H0 i hi
    rw [wpF_lt G H0 i hi]
    exact vi_wq G _ _ m.1 m.2.1 m.2.2.1 m.2.2.2
  | false =>
    show BlockDep.VarsIn _ _ (cond (Nat.blt i (plaqL H0).length) _ _)
    rw [e]
    exact BlockDep.vi_C _ _ _

include hh in
theorem dep_obs (H0 : Nat) (p : Site × (Dir × Dir)) (hp : memL p (PL H0)) :
    depOn ((vecT (nLinks H0) (quadOf H0 p)).map nzb)
      ((HaarGenE.haarGen G h hh (nLinks H0)).ev (wq G.N (quadOf H0 p))) := by
  apply BlockDep.dep_blocks G.N
  have m := obs_links H0 p hp
  exact vi_wq G _ _ m.1 m.2.1 m.2.2.1 m.2.2.2

/-! ## certified bounds -/

include hh in
theorem bd_wq (H0 : Nat) (hN : 0 < G.N) (q : Quad) (hl : q.1 < nLinks H0 ∧ q.2.1 < nLinks H0 ∧ q.2.2.1 < nLinks H0 ∧
    q.2.2.2 < nLinks H0) :
    BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks H0)) ratR.one (wq G.N q) :=
  PlaqW.cert_w G h hh (nLinks H0) _ _ _ _ hN hl.1 hl.2.1 hl.2.2.1 hl.2.2.2

include hh in
theorem bd_zero (L : Nat) : BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh L) ratR.one
    ((HaarGenE.haarGen G h hh L).const ratR.zero) := by
  have c1 := (HaarGenE.haarGen G h hh L).cert_const ratR.one one_nn
  constructor
  · exact (HaarGenE.haarGen G h hh L).cert_ext _ _ (fun c => by ev_norm; lib_ring) c1
  · exact (HaarGenE.haarGen G h hh L).cert_ext _ _ (fun c => by ev_norm; lib_ring) c1

include hh in
theorem bd_wpF (H0 : Nat) (hN : 0 < G.N) (i : Nat) :
    BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks H0)) ratR.one (wpF G H0 i) := by
  cases e : Nat.blt i (plaqL H0).length with
  | true =>
    have hi : i < (plaqL H0).length := Nat.le_of_ble_eq_true e
    rw [wpF_lt G H0 i hi]
    exact bd_wq G h hh H0 hN _ (quad_lt H0 _ (nthQ_mem _ i hi))
  | false =>
    show BoundE.Bd _ _ _ _ (cond (Nat.blt i (plaqL H0).length) _ _)
    rw [e]
    exact bd_zero G h hh _

include hh in
/-- β w_p is bounded by β for every index (all four links of nthQ are below nLinks once nLinks > 0) -/
theorem bd_Xp (H0 : Nat) (hN : 0 < G.N) (hL : 0 < nLinks H0) (β : Q) (hβ : ratO.le ratR.zero β) (i : Nat) :
    BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks H0)) β (Xp G H0 β i) := by
  have hl : (nthQ (plaqL H0) i).1 < nLinks H0 ∧ (nthQ (plaqL H0) i).2.1 < nLinks H0 ∧
      (nthQ (plaqL H0) i).2.2.1 < nLinks H0 ∧ (nthQ (plaqL H0) i).2.2.2 < nLinks H0 := by
    cases Nat.lt_or_ge i (plaqL H0).length with
    | inl hi => exact quad_lt H0 _ (nthQ_mem _ i hi)
    | inr hi => rw [nthQ_ge _ i hi]; exact ⟨hL, hL, hL, hL⟩
  have s := BoundE.bd_scale ratR ratO (HaarGenE.haarGen G h hh (nLinks H0)) β ratR.one _ hβ (bd_wq G h hh H0 hN _ hl)
  rw [show ratR.mul β ratR.one = β from by lib_ring] at s
  exact s

/-! ## the truncated-weight sums and the Wilson sums -/

theorem prodRf_ext_lt (f g : Nat → Q) : ∀ n, (∀ j, j < n → f j = g j) → ProdBridgeE.prodRf ratR f n = ProdBridgeE.prodRf ratR g n
  | 0, _ => rfl
  | n + 1, e => by
    show ratR.mul (ProdBridgeE.prodRf ratR f n) (f n) = ratR.mul (ProdBridgeE.prodRf ratR g n) (g n)
    rw [prodRf_ext_lt f g n (fun j hj => e j (Nat.le_trans hj (Nat.le_succ n))), e n (Nat.lt_succ_self n)]

theorem both_of_eq (T T' D D' : Q) (eT : T' = T) (eD : D = D') (h1 : ratO.le (ratR.neg T') D')
    (h2 : ratO.le D' T') : ratO.le (ratR.neg T) D ∧ ratO.le D T := by
  rw [← eT, eD]
  exact ⟨h1, h2⟩

include hh in
/-- **the full-mask truncated-weight sum is the integral against Π_p E_N(β w_p)** -/
theorem zx_eq (H0 : Nat) (β : Q) (N : Nat) (F : (HaarGenE.haarGen G h hh (nLinks H0)).A) :
    ZxE ratR ratO (HaarGenE.haarGen G h hh (nLinks H0))
      (wC ratR ratO (HaarGenE.haarGen G h hh (nLinks H0))
        (fun i => PowCertE.sumC ratR ratO (HaarGenE.haarGen G h hh (nLinks H0)) (ProdBridgeE.aT ratR ExpRat.cfQ β) (wpF G H0 i) (N + 1))
        ratR.one) (ProdBridgeE.allT (plaqL H0).length) F
      = (HaarGenE.haarGen G h hh (nLinks H0)).I ((HaarGenE.haarGen G h hh (nLinks H0)).mul F
          (ExpProdE.evA ratR ratO (HaarGenE.haarGen G h hh (nLinks H0))
          (Xp G H0 β) (ExpProdE.prodE ratR ExpRat.cfQ N (plaqL H0).length))) := by
  unfold ZxE
  apply (HaarGenE.haarGen G h hh (nLinks H0)).I_ext
  intro y
  have hp : ProdBridgeE.prodRf ratR (fun j => ExpProdE.expR ratR ExpRat.cfQ N
        (ratR.mul β ((HaarGenE.haarGen G h hh (nLinks H0)).ev (wpF G H0 j) y))) (plaqL H0).length
      = ProdBridgeE.prodRf ratR (fun p => ExpProdE.expR ratR ExpRat.cfQ N
        ((HaarGenE.haarGen G h hh (nLinks H0)).ev (Xp G H0 β p) y)) (plaqL H0).length :=
    prodRf_ext_lt _ _ _ (fun j hj =>
      (congrArg (fun t : MP => ExpProdE.expR ratR ExpRat.cfQ N (ratR.mul β ((HaarGenE.haarGen G h hh (nLinks H0)).ev t y))) (wpF_lt G H0 j hj)).trans
        (congrArg (ExpProdE.expR ratR ExpRat.cfQ N)
          (show ratR.mul β ((HaarGenE.haarGen G h hh (nLinks H0)).ev (wq G.N (nthQ (plaqL H0) j)) y) = (HaarGenE.haarGen G h hh (nLinks H0)).ev (Xp G H0 β j) y from
            (((HaarGenE.haarGen G h hh (nLinks H0)).ev_mul ((HaarGenE.haarGen G h hh (nLinks H0)).const β) (wq G.N (nthQ (plaqL H0) j)) y).trans
              (congrArg (fun t => ratR.mul t ((HaarGenE.haarGen G h hh (nLinks H0)).ev (wq G.N (nthQ (plaqL H0) j)) y)) ((HaarGenE.haarGen G h hh (nLinks H0)).ev_const β y))).symm)))
  have e2 : (HaarGenE.haarGen G h hh (nLinks H0)).ev ((HaarPolyE.prodC ratR ratO (HaarGenE.haarGen G h hh (nLinks H0)) (HaarPolyE.wC ratR ratO (HaarGenE.haarGen G h hh (nLinks H0))
        (fun i => PowCertE.sumC ratR ratO (HaarGenE.haarGen G h hh (nLinks H0)) (ProdBridgeE.aT ratR ExpRat.cfQ β) (wpF G H0 i) (N + 1)) ratR.one) 0
        (ProdBridgeE.allT (plaqL H0).length))) y = (HaarGenE.haarGen G h hh (nLinks H0)).ev (ExpProdE.evA ratR ratO (HaarGenE.haarGen G h hh (nLinks H0)) (Xp G H0 β)
      (ExpProdE.prodE ratR ExpRat.cfQ N (plaqL H0).length)) y :=
    (ProdBridgeE.ev_full ratR ratO (HaarGenE.haarGen G h hh (nLinks H0)) ExpRat.cfQ rfl β N (wpF G H0) y (plaqL H0).length).trans
      (hp.trans ((ProdBridgeE.prodR_eq ratR ExpRat.cfQ N _ (plaqL H0).length).symm.trans
        ((ExpProdE.prodE_ev ratR ExpRat.cfQ _ N (plaqL H0).length).symm.trans
          (ExpProdE.ev_evA ratR ratO (HaarGenE.haarGen G h hh (nLinks H0)) (Xp G H0 β) y _).symm)))
  exact ((HaarGenE.haarGen G h hh (nLinks H0)).ev_mul F _ y).trans ((congrArg (fun t => ratR.mul ((HaarGenE.haarGen G h hh (nLinks H0)).ev F y) t) e2).trans ((HaarGenE.haarGen G h hh (nLinks H0)).ev_mul F _ y).symm)

include hh in
/-- **identification**: for |F| ≤ 1 certified, |ZxE(F) − Z_N(F)| ≤ Π_p E_N(β) − E_N(Σ_p β) -/
theorem ident (H0 : Nat) (hN : 0 < G.N) (hL : 0 < nLinks H0) (β : Q) (hβ : ratO.le ratR.zero β) (N : Nat) (F : MP)
    (hF : BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks H0)) ratR.one F) :
    let n := (plaqL H0).length
    let Zx := ZxE ratR ratO (HaarGenE.haarGen G h hh (nLinks H0))
      (wC ratR ratO (HaarGenE.haarGen G h hh (nLinks H0))
        (fun i => PowCertE.sumC ratR ratO (HaarGenE.haarGen G h hh (nLinks H0)) (ProdBridgeE.aT ratR ExpRat.cfQ β) (wpF G H0 i) (N + 1))
        ratR.one) (ProdBridgeE.allT n) F
    let T := ratR.add (ExpProdE.prodR ratR ExpRat.cfQ N (fun _ => β) n)
      (ratR.neg (ExpProdE.expR ratR ExpRat.cfQ N (ExpProdE.sumR ratR (fun _ => β) n)))
    ratO.le (ratR.neg T) (ratR.add Zx (ratR.neg (ZNG G h H0 β F N))) ∧
      ratO.le (ratR.add Zx (ratR.neg (ZNG G h H0 β F N))) T := by
  intro n Zx T
  have hI := ExpProdE.I_prod_sum ratR ratO ExpRat.cfQ (HaarGenE.haarGen G h hh (nLinks H0)) one_nn ExpRat.cfQ_nn rfl
    ExpRat.lawQ (fun _ => β) (Xp G H0 β) (fun i => bd_Xp G h hh H0 hN hL β hβ i) N n ratR.one F hF
  have ez : Zx = (HaarGenE.haarGen G h hh (nLinks H0)).I ((HaarGenE.haarGen G h hh (nLinks H0)).mul F
      (ExpProdE.evA ratR ratO (HaarGenE.haarGen G h hh (nLinks H0)) (Xp G H0 β) (ExpProdE.prodE ratR ExpRat.cfQ N n))) :=
    zx_eq G h hh H0 β N F
  have eD := (congrArg (fun t => ratR.add t (ratR.neg (ZNG G h H0 β F N))) ez).trans
    (congrArg (fun t => ratR.add _ (ratR.neg t)) (zng_exp G h hh hN H0 β F N))
  have eT : ratR.mul ratR.one (ratR.add (ExpProdE.prodR ratR ExpRat.cfQ N (fun _ => β) n)
      (ratR.neg (ExpProdE.expR ratR ExpRat.cfQ N (ExpProdE.sumR ratR (fun _ => β) n)))) = T := by
    show _ = ratR.add _ _
    generalize ExpProdE.prodR ratR ExpRat.cfQ N (fun _ => β) n = u
    generalize ExpProdE.expR ratR ExpRat.cfQ N (ExpProdE.sumR ratR (fun _ => β) n) = v
    lib_ring
  exact both_of_eq _ _ _ _ eT eD hI.1 hI.2

/-! ## the clustering bound -/

theorem disj_of_touch : ∀ u v : List Nat, touch u v = false → disjN u v
  | [], _, _ => trivial
  | _ :: _, [], _ => trivial
  | a :: u, b :: v, h => by
    have h' : ((nzb a && nzb b) || touch u v) = false := h
    cases ea : nzb a with
    | false =>
      rw [ea] at h'
      have za : a = 0 := by cases a with | zero => rfl | succ _ => exact Bool.noConfusion ea
      exact ⟨Or.inl za, disj_of_touch u v h'⟩
    | true =>
      rw [ea] at h'
      cases eb : nzb b with
      | false =>
        rw [eb] at h'
        have zb : b = 0 := by cases b with | zero => rfl | succ _ => exact Bool.noConfusion eb
        exact ⟨Or.inr zb, disj_of_touch u v h'⟩
      | true => rw [eb] at h'; exact Bool.noConfusion h'

theorem pw_nn' (b : Q) (hb : ratO.le ratR.zero b) : ∀ k, ratO.le ratR.zero (LinkIntegral.pwR ratR b k)
  | 0 => one_nn
  | k + 1 => ratO.mul_nonneg _ _ (pw_nn' b hb k) hb

theorem aT_nn (β : Q) (hβ : ratO.le ratR.zero β) : ∀ k, ratO.le ratR.zero (ProdBridgeE.aT ratR ExpRat.cfQ β k)
  | 0 => ratO.le_refl _
  | k + 1 => ratO.mul_nonneg _ _ (ExpRat.cfQ_nn (k + 1)) (pw_nn' β hβ (k + 1))

include hh in
set_option maxHeartbeats 2000000 in
/-- **strong-coupling clustering of the truncated Wilson model of a general gauge group on the periodic box** -/
theorem gap_wilson (hN : 0 < G.N) (H0 : Nat) (β : Q) (hβ : ratO.le ratR.zero β) (N : Nat)
    (p0 q0 : Site × (Dir × Dir)) (hp0 : memL p0 (PL H0)) (hq0 : memL q0 (PL H0))
    (m κ u x y : Q) (Rr : Nat)
    (hmε : ratR.add m (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1)) = ratR.one)
    (hm : ratO.le ratR.zero m) (hm1 : ratO.le m ratR.one)
    (hκ1 : ratO.le ratR.one κ) (hκm : ratR.mul κ m = ratR.one)
    (hu0 : ratO.le ratR.zero u) (hu1 : ratO.le u ratR.one) (hx : ratO.le ratR.zero x) (hy : ratO.le ratR.zero y)
    (hsmall : ratO.le (ratR.mul (ratR.add (ratR.add (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1))
        (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1))) (ratR.mul (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1))
        (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1)))) (LinkIntegral.pwR ratR (ratR.mul κ κ) (4 * 24 + 1))) (ratR.mul u x))
    (hxy : ratO.le (ratR.mul x (LinkIntegral.pwR ratR (ratR.add ratR.one y) (4 * 24))) y)
    (hfar : ¬ dT H0 (2 * Rr + 2) p0.1 q0.1) :
    let HW := HaarGenE.haarGen G h hh (nLinks H0)
    let n := (plaqL H0).length
    let w : Nat → HW.A := wC ratR ratO HW
      (fun i => PowCertE.sumC ratR ratO HW (ProdBridgeE.aT ratR ExpRat.cfQ β) (wpF G H0 i) (N + 1)) ratR.one
    let Up := wq G.N (quadOf H0 p0)
    let Uq := wq G.N (quadOf H0 q0)
    let Z : MP → Q := fun F => ZxE ratR ratO HW w (ProdBridgeE.allT n) F
    let Dd := ratR.add (ratR.mul (Z (mpMul Up Uq)) (Z (mpC ratR.one))) (ratR.neg (ratR.mul (Z Up) (Z Uq)))
    let s := cnt ((PV H0).map (fun r => touch r (GKS.zadd (vecT (nLinks H0) (quadOf H0 p0)) (vecT (nLinks H0) (quadOf H0 q0)))))
    let B := ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) (LinkIntegral.pwR ratR (ratR.mul κ κ) s))
      (ratR.mul (LinkIntegral.pwR ratR (ratR.add ratR.one y) s) (LinkIntegral.pwR ratR u Rr))
    ratO.le (ratR.neg (ratR.mul B (ratR.mul (Z (mpC ratR.one)) (Z (mpC ratR.one))))) (ratR.add Dd Dd) ∧
      ratO.le (ratR.add Dd Dd) (ratR.mul B (ratR.mul (Z (mpC ratR.one)) (Z (mpC ratR.one)))) := by
  intro HW n w Up Uq Z Dd s B
  have hp0b : InBoxB H0 p0.1 := mem_sites H0 p0.1 (mem_PL H0 p0 hp0).1
  have hq0b : InBoxB H0 q0.1 := mem_sites H0 q0.1 (mem_PL H0 q0 hq0).1
  have hfarT := far_T H0 (nLinks H0) p0 q0 hp0b hq0b Rr hfar
  have hdegT := deg_T H0 (nLinks H0)
  rw [← PV_eq] at hfarT hdegT
  have htq : touch (vecT (nLinks H0) (quadOf H0 p0)) (vecT (nLinks H0) (quadOf H0 q0)) = false := by
    cases et : touch (vecT (nLinks H0) (quadOf H0 p0)) (vecT (nLinks H0) (quadOf H0 q0)) with
    | false => rfl
    | true =>
      exact absurd (dT_mono H0 2 (2 * Rr + 2) _ _ (Nat.le_add_left 2 (2 * Rr)) (touch_dT H0 (nLinks H0) p0 q0 hp0b hq0b et)) hfar
  have bp := bd_wq G h hh H0 hN _ (quadOf_lt H0 p0 hp0)
  have bq := bd_wq G h hh H0 hN _ (quadOf_lt H0 q0 hq0)
  exact TruncGap.gap_trunc ratR ratO HW (DupGenM.dupGen G h hh (nLinks H0)) one_nn ExpRat.one_ne (PV H0)
    (fun i hi => by
      rw [PV_len] at hi
      show (nthL ((plaqL H0).map (vecT (nLinks H0))) i).length = _
      rw [nthL_mapQ _ _ i hi]; exact vecT_len _ _)
    (vecT (nLinks H0) (quadOf H0 p0)) (vecT (nLinks H0) (quadOf H0 q0)) (vecT_len _ _) (vecT_len _ _)
    (disj_of_touch _ _ htq)
    (wpF G H0) (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1) Up Uq m κ ratR.one u x y (4 * 24) Rr
    (fun i => dep_weights G h hh H0 _ (N + 1) i) (dep_obs G h hh H0 p0 hp0) (dep_obs G h hh H0 q0 hq0)
    (fun i => (bd_wpF G h hh H0 hN i).1) (fun i => (bd_wpF G h hh H0 hN i).2)
    (aT_nn β hβ) hmε hm hm1 hκ1 hκm one_nn bp.1 bp.2 bq.1 bq.2 hu0 hu1 hx hy hdegT hsmall hxy hfarT
    (ProdBridgeE.allT n) ((ProdBridgeE.allT_len n).trans (PV_len H0).symm)

end

end GapWilson

#print axioms GapWilson.plaqL_eq
#print axioms GapWilson.linkIdx_lt
#print axioms GapWilson.dep_weights
#print axioms GapWilson.bd_Xp
#print axioms GapWilson.both_of_eq
#print axioms GapWilson.zx_eq
#print axioms GapWilson.ident
#print axioms GapWilson.gap_wilson
