/-
  ym/TrBox — T45, CL1-b3, step 4b, route 3, step 3-4c: the trace over the time steps against the partition function of the box.
  L = (L1, L2, L3), M = L1 L2 L3 sites and S = 3 M links in a slice, n + 1 time steps.  Every step has its own set ε j of link signs without flux through the
  spatial plaquettes; the box has the sides L1, L2, L3, n + 1 and the signs StepAct.sg4.
    un_w       the real part of a unit quaternion is between −1 and 1
    step_val   the value of one step with signs
    cT         the numbering of the links of the box used by the trace
    tr_box     **for every δ > 0 and all large orders N of truncation the trace of the product of the steps and the partition function of
               the box, each divided by its power of N!, differ by at most δ** (the coupling of the box is 2 g)
  Lean 4 core only, no axioms.
-/
import ym.StepAct
import ym.TimeLay
import ym.TrunProd

namespace TrBox

section
open DetChain LibRing LibCS LibGron LibCauchy LibRat LibIVTRoot LibExpCauchy LibGeomCauchy Open.YangMillsC.RatORing

theorem to_pos (b : Q) (h : ratO.le ratR.zero b) : ratPos.nn b := nn_of_eq (by unfold sub; lib_ring) h
end

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP HaarGenI SphPos IntPos LinkOut SlabInt PermLink SliceKer SliceTwist LatKer Recode BoxKer StepAct Unroll TimeLay TrunProd
open TwistGap UnitAct IntStar PlaqW
open TwistBox (St inc inc_lt rg rg_lt pls YL)
open LinkSign (sgB)
open RadMom (ab ab_add ab_nn)
open ExpProdE (prodR sumR expR)
open ExpRat (cfQ)
open GBox (nx InS nG ix C4 ccast Act pl ZG zg_val act_ext lt4 lq_eq)

/-! ## bounds -/

theorem two_p : YMChain.Pos ratR ratO (ratR.add ratR.one ratR.one) := by
  have t := ActLog.cN_pos 2 (Nat.succ_pos 1)
  rw [show SU2Char.cN ratR 2 = ratR.add ratR.one ratR.one by
    show ratR.add ratR.one (ratR.add ratR.one ratR.zero) = _
    lib_ring] at t
  exact t

theorem un_le (w x y z : Q) (h : ratR.add (ratR.mul w w) (ratR.add (ratR.add (ratR.mul x x) (ratR.mul y y)) (ratR.mul z z)) = ratR.one) : ratO.le w ratR.one := by
  apply UVRec.of_sub ratR ratO
  refine B2Box.nn_cancel ratR ratO _ _ two_p ?_
  have s := ExpProdTail.nn_add ratR ratO (sq0 (ratR.add ratR.one (ratR.neg w))) (ExpProdTail.nn_add ratR ratO (ExpProdTail.nn_add ratR ratO (sq0 x) (sq0 y)) (sq0 z))
  refine ratO.le_trans _ _ _ s (R2aAbs.leq ratR ratO _ _ ?_)
  refine Eq.trans (b := ratR.add (ratR.add ratR.one (ratR.neg (ratR.mul (ratR.add ratR.one ratR.one) w)))
    (ratR.add (ratR.mul w w) (ratR.add (ratR.add (ratR.mul x x) (ratR.mul y y)) (ratR.mul z z)))) (by lib_ring) ?_
  rw [h]
  lib_ring

theorem un_w (a : H4 Q) (h : qn ratR a = ratR.one) : ab ratR ratO a.w ratR.one := by
  cases a with | mk w v =>
  cases v with | mk x y z =>
  dsimp only [qn, nr, dot] at h
  constructor
  · refine un_le w x y z (Eq.trans ?_ h)
    lib_ring
  · refine un_le (ratR.neg w) x y z (Eq.trans ?_ h)
    lib_ring

theorem re4_ab (p q r s : H4 Q) (hp : qn ratR p = ratR.one) (hq : qn ratR q = ratR.one) (hr : qn ratR r = ratR.one) (hs : qn ratR s = ratR.one) :
    ab ratR ratO (re4 p q r s) ratR.one := by
  refine un_w _ ?_
  rw [SheetSum.qn_mul, SheetSum.qn_mul, SheetSum.qn_mul, RectStokes.qn_qc, RectStokes.qn_qc, hp, hq, hr, hs]
  lib_ring

theorem ab_neg (x b : Q) (h : ab ratR ratO x b) : ab ratR ratO (ratR.neg x) b := ⟨h.2, by
  rw [show ratR.neg (ratR.neg x) = x by lib_ring]
  exact h.1⟩

theorem ab_sg (b : Bool) : ab ratR ratO (sgB b) ratR.one := by
  cases b
  · exact ab_self _ one_nn
  · exact ab_neg _ _ (ab_self _ one_nn)

theorem ab_ss {A : Type} (f h : A → Q) : ∀ l : List A, (∀ a, a ∈ l → ab ratR ratO (f a) (h a)) → ab ratR ratO (ss f l) (ss h l)
  | [], _ => ab_self _ (ratO.le_refl _)
  | a :: l, k => ab_add ratR ratO _ _ _ _ (k a (List.Mem.head _)) (ab_ss f h l (fun b hb => k b (List.Mem.tail _ hb)))

/-- the bound of the action of one step -/
def bS (L : Tr) (g : Q) : Q := ss (fun _ => ss (fun _ => ratR.mul (ratR.mul g ratR.one) ratR.one) pl3) (sts3 L)
def bT (L : Tr) (g : Q) : Q := ss (fun _ => ss (fun _ => ratR.mul (ratR.mul g (ratR.add ratR.one ratR.one)) (ratR.mul ratR.one ratR.one)) (rg 3)) (sts3 L)
def bY (L : Tr) (g : Q) : Q := ratR.add (bS L g) (ratR.add (bS L g) (bT L g))

section
variable (L : Tr) (n : Nat) (g : Q) (hg : ratO.le ratR.zero g) (σ : Tr → Nat × Nat → Q) (hσ : ∀ z p, ab ratR ratO (σ z p) ratR.one) (ε : Nat → Nat → Bool)

include hg hσ in
theorem yj_ab (u : St → Nat → H4 Q) (hu : ∀ z μ, qn ratR (u z μ) = ratR.one) (j : Nat) : ab ratR ratO (Yj L n g σ ε u j) (bY L g) := by
  have p : ∀ i, ab ratR ratO (SPj L n g σ u i) (bS L g) := fun i => ab_ss _ _ _ (fun z _ => ab_ss _ _ _ (fun p _ =>
    ab_mul2 _ _ _ _ (ab_mul2 _ _ _ _ (ab_self g hg) (hσ z p)) (re4_ab _ _ _ _ (hu _ _) (hu _ _) (hu _ _) (hu _ _))))
  have q : ab ratR ratO (STj L n g ε u j) (bT L g) := ab_ss _ _ _ (fun z _ => ab_ss _ _ _ (fun μ _ =>
    ab_mul2 _ _ _ _ (ab_self _ (ratO.mul_nonneg _ _ hg two_p.1)) (ab_mul2 _ _ _ _ (ab_sg _) (re4_ab _ _ _ _ (hu _ _) (hu _ _) (hu _ _) (hu _ _)))))
  exact ab_add ratR ratO _ _ _ _ (p j) (ab_add ratR ratO _ _ _ _ (p _) q)

include hg hσ in
theorem by_nn : ratO.le ratR.zero (bY L g) := ab_nn ratR ratO _ _ (yj_ab L 0 g hg σ hσ (fun _ _ => false) (fun _ _ => ⟨ratR.one, ⟨ratR.zero, ratR.zero, ratR.zero⟩⟩) (fun _ _ => by
  dsimp only [qn, nr, dot]
  lib_ring) 0)

end

/-! ## one step -/

section
variable (M S N : Nat) (g : Q) (Ps : List Pq) (Ts : List (Nat × Nat × Nat))
variable (hP : ∀ e, e ∈ Ps → Lt S e) (hT : ∀ τ, τ ∈ Ts → τ.1 < S ∧ τ.2.1 < M ∧ τ.2.2 < M)

/-- the integrand of a step whose second slice carries the signs e -/
def Fe (e : Nat → Bool) : MP := fs (e2 (M + S) e) (Fk M S N g Ps Ts)

theorem fe_move (e : Nat → Bool) (t x y y' : Cf) (ht : t.length = M) (hx : x.length = S) (r : RA e y y') :
    evC SU2.N (Fe M S N g Ps Ts e) (t ++ (x ++ y)) = evC SU2.N (Fk M S N g Ps Ts) (t ++ (x ++ y')) := by
  have q := fs_val (e2 (M + S) e) (Fk M S N g Ps Ts) _ _ (ra_snd (M + S) e (t ++ x) y y' ((LinkSign.len_app t x).trans (by rw [ht, hx])) r)
  have h1 : cat [t ++ x, y] = t ++ (x ++ y) := by
    show (t ++ x) ++ (y ++ []) = _
    rw [apnil, as]
  have h2 : cat [t ++ x, y'] = t ++ (x ++ y') := by
    show (t ++ x) ++ (y' ++ []) = _
    rw [apnil, as]
  rw [h1, h2] at q
  exact q

include hP hT in
/-- **the value of one step** -/
theorem step_val (e : Nat → Bool) (he : Su S e) (hF : Flat e Ps) (t x y : Cf) (ht : t.length = M) (hx : x.length = S) (hy : y.length = S) (ut : UC t) (ux : UC x) (uy : UC y) :
    evC SU2.N (Fe M S N g Ps Ts e) (cat [t, x, y]) = PolyJensen.E ratR (ratR.add (ss (tm g (lq x)) Ps) (ratR.add (ss (tm g (lq y)) Ps)
      (ss (fun τ => ratR.mul (ratR.mul g (ratR.add ratR.one ratR.one)) (ratR.mul (sgB (e τ.1)) (re4 (lq x τ.1) (lq t τ.2.2) (lq y τ.1) (lq t τ.2.1)))) Ts))) N := by
  obtain ⟨y', uy', hy', r⟩ := ex_R S e he y hy uy
  show evC SU2.N (Fe M S N g Ps Ts e) (t ++ (x ++ (y ++ []))) = _
  rw [apnil, fe_move M S N g Ps Ts e t x y y' ht hx r, act_val M S N g Ps Ts hP hT t x y' ht hx hy' ut ux uy', sp_ra S g Ps e hF hP y y' hy hy' r,
    ss_ext (ta g t x y') _ Ts (fun τ hτ => by
      obtain ⟨h1, _, _⟩ := hT τ hτ
      show ratR.mul (ratR.mul g (ratR.add ratR.one ratR.one)) (re4 (lq x τ.1) (lq t τ.2.2) (lq y' τ.1) (lq t τ.2.1)) =
        ratR.mul (ratR.mul g (ratR.add ratR.one ratR.one)) (ratR.mul (sgB (e τ.1)) (re4 (lq x τ.1) (lq t τ.2.2) (lq y τ.1) (lq t τ.2.1)))
      refine congrArg (ratR.mul _) ?_
      rw [lq_ra e y y' r (hy'.trans hy.symm) τ.1 (by rw [hy]; exact h1)]
      have q := re4_s ratR.one ratR.one (sgB (e τ.1)) ratR.one (lq x τ.1) (lq t τ.2.2) (lq y τ.1) (lq t τ.2.1)
      rw [RectStokes.qs_one, RectStokes.qs_one, RectStokes.qs_one] at q
      refine q.trans ?_
      generalize sgB (e τ.1) = s
      generalize re4 (lq x τ.1) (lq t τ.2.2) (lq y τ.1) (lq t τ.2.1) = z
      lib_ring)]

end

/-! ## the numbering of the trace -/

def C3 (L : Tr) : Cod Tr (In L) (L.1 * L.2.1 * L.2.2) :=
  cmap (cprod (cprod (cnat L.1) (cnat L.2.1)) (cnat L.2.2)) (fun q => (q.1.1, q.1.2, q.2)) (fun z => ((z.1, z.2.1), z.2.2))
    (fun _ h => ⟨h.1.1, h.1.2, h.2⟩) (fun _ h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩) (fun _ _ => rfl) (fun _ _ => rfl)

abbrev Bl := Sum (Nat × Tr) (Nat × (Tr × Nat))

def t3 (z : St) : Tr := (z.1, z.2.1, z.2.2.1)

def fB : Bl → St × Nat
  | .inl q => (z4 q.2 q.1, 3)
  | .inr q => (z4 q.2.1 q.1, q.2.2)

def gB (p : St × Nat) : Bl := cond (Nat.beq p.2 3) (.inl (p.1.2.2.2, t3 p.1)) (.inr (p.1.2.2.2, (t3 p.1, p.2)))

theorem lt3 (P : Nat → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ μ, μ < 3 → P μ
  | 0, _ => h0
  | 1, _ => h1
  | 2, _ => h2
  | n + 3, h => absurd h (Nat.not_lt_of_le (Nat.le_add_left 3 n))

def VB (L : Tr) (n : Nat) : Bl → Prop := Vs (fun p => p.1 < n + 1 ∧ In L p.2) (fun p => p.1 < n + 1 ∧ (In L p.2.1 ∧ p.2.2 < 3))

theorem fB_in (L : Tr) (n : Nat) : ∀ q, VB L n q → InS (bx L n) (fB q).1 ∧ (fB q).2 < 4
  | .inl _, h => ⟨⟨h.2.1, h.2.2.1, h.2.2.2, h.1⟩, show 3 < 4 by decide⟩
  | .inr _, h => ⟨⟨h.2.1.1, h.2.1.2.1, h.2.1.2.2, h.1⟩, Nat.lt_succ_of_lt h.2.2⟩

theorem gB_in (L : Tr) (n : Nat) (p : St × Nat) (h : InS (bx L n) p.1 ∧ p.2 < 4) : VB L n (gB p) := by
  obtain ⟨z, μ⟩ := p
  obtain ⟨⟨h1, h2, h3, h4⟩, hμ⟩ := h
  exact lt4 (fun μ => VB L n (gB (z, μ))) ⟨h4, ⟨h1, h2, h3⟩, show 0 < 3 by decide⟩ ⟨h4, ⟨h1, h2, h3⟩, show 1 < 3 by decide⟩ ⟨h4, ⟨h1, h2, h3⟩, show 2 < 3 by decide⟩ ⟨h4, h1, h2, h3⟩ μ hμ

theorem gfB (L : Tr) (n : Nat) : ∀ q, VB L n q → gB (fB q) = q
  | .inl _, _ => rfl
  | .inr (j, (z, μ)), h => lt3 (fun μ => gB (fB (.inr (j, (z, μ)))) = .inr (j, (z, μ))) rfl rfl rfl μ h.2.2

theorem fgB (L : Tr) (n : Nat) (p : St × Nat) (h : InS (bx L n) p.1 ∧ p.2 < 4) : fB (gB p) = p := by
  obtain ⟨z, μ⟩ := p
  exact lt4 (fun μ => fB (gB (z, μ)) = (z, μ)) rfl rfl rfl rfl μ h.2

theorem nT (L : Tr) (n : Nat) : (n + 1) * (L.1 * L.2.1 * L.2.2) + (n + 1) * (L.1 * L.2.1 * L.2.2 * 3) = D (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) n + L.1 * L.2.1 * L.2.2 * 3 := by
  rw [d_eq]
  lib_nat

theorem nB (L : Tr) (n : Nat) : nG (bx L n) = D (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) n + L.1 * L.2.1 * L.2.2 * 3 := by
  rw [d_eq]
  show L.1 * L.2.1 * L.2.2 * (n + 1) * 4 = _
  lib_nat

/-- **the numbering of the links of the box used by the trace** -/
def cT (L : Tr) (n : Nat) : Cod (St × Nat) (fun p => InS (bx L n) p.1 ∧ p.2 < 4) (D (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) n + L.1 * L.2.1 * L.2.2 * 3) :=
  ccast (nT L n) (cmap (csum (cprod (cnat (n + 1)) (C3 L)) (cprod (crev (n + 1)) (cprod (C3 L) (cnat 3)))) fB gB (fB_in L n) (gB_in L n) (gfB L n) (fgB L n))

theorem en_t (L : Tr) (n : Nat) (z : Tr) (j : Nat) : (cT L n).enc (z4 z j, 3) = j * (L.1 * L.2.1 * L.2.2) + si L z := rfl

theorem en_x (L : Tr) (n : Nat) (z : Tr) (k j : Nat) (e : k + j = n) (μ : Nat) (hμ : μ < 3) :
    (cT L n).enc (z4 z j, μ) = (n + 1) * (L.1 * L.2.1 * L.2.2) + k * (L.1 * L.2.1 * L.2.2 * 3) + li L z μ := by
  have a : (cT L n).enc (z4 z j, μ) = (n + 1) * (L.1 * L.2.1 * L.2.2) + ((n + 1 - 1 - j) * (L.1 * L.2.1 * L.2.2 * 3) + li L z μ) :=
    lt3 (fun μ => (cT L n).enc (z4 z j, μ) = (n + 1) * (L.1 * L.2.1 * L.2.2) + ((n + 1 - 1 - j) * (L.1 * L.2.1 * L.2.2 * 3) + li L z μ)) rfl rfl rfl μ hμ
  rw [a, ← e, LibNatSub.add_sub_r, LibNatSub.add_sub_r]
  exact (Nat.add_assoc _ _ _).symm

/-! ## the integrand of the trace -/

section
variable (L : Tr) (n N : Nat) (g : Q) (σ : Tr → Nat × Nat → Q) (ε : Nat → Nat → Bool)

/-- the integrand of the step k, at the time n − k -/
def FB (k : Nat) : MP := Fe (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) N g (Ps L σ) (Ts L) (ε (n - k))

/-- the trace over the steps -/
def TrB : Q := tr (L.1 * L.2.1 * L.2.2 * 3) (kq (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) (FB L n N g σ ε) n)

/-- the link variables of the box in a configuration of the trace -/
def uc4 (c : Cf) (z : St) (μ : Nat) : H4 Q := lq c ((cT L n).enc (z, μ))

theorem sub_of (k j : Nat) (e : k + j = n) : n - k = j := by
  rw [← e, LibNatSub.add_sub_l]

theorem rt_box (he : ∀ j, Su (L.1 * L.2.1 * L.2.2 * 3) (ε j)) (hF : ∀ j, Flat (ε j) (Ps L σ)) (c : Cf) (hc : c.length = D (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) n + L.1 * L.2.1 * L.2.2 * 3) (uc : UC c) :
    evC SU2.N (Rt (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) (FB L n N g σ ε) n) c = pr (fun k => PolyJensen.E ratR (Yj L n g σ ε (uc4 L n c) (n - k)) N) (n + 1) := by
  refine lay_val (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) _ n c hc uc _ (fun k j e t x y ht hx hy ut ux uy gt1 gt2 gt3 => ?_)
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
  show evC SU2.N (Fe (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) N g (Ps L σ) (Ts L) (ε (n - k))) (cat [t, x, y]) = PolyJensen.E ratR (Yj L n g σ ε (uc4 L n c) (n - k)) N
  rw [sub_of n k j e, step_val (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) N g (Ps L σ) (Ts L) (ps_lt L σ) (ts_lt L) (ε j) (he j) (hF j) t x y ht hx hy ut ux uy,
    sp_eq L n g σ (uc4 L n c) j (lq x) hx4, sp_eq L n g σ (uc4 L n c) (inc (n + 1) j) (lq y) hy4, st_eq L n g ε (uc4 L n c) j t x y hx4 hy4 qt]
  rfl

end

/-! ## the integrals -/

theorem recode_ex {K : Type} {V : K → Prop} {n : Nat} (A B : Cod K V n) (F' : MP) : ∃ H : MP, integN SU2 haarSU2 n H = integN SU2 haarSU2 n F' ∧
    ∀ c, c.length = n → UC c → ∃ c' : Cf, c'.length = n ∧ UC c' ∧ (∀ k, V k → gt c' (A.enc k) = gt c (B.enc k)) ∧ evC SU2.N H c = evC SU2.N F' c' := by
  refine ⟨renP (TransLink.renV 8 (tr2 A B)) F', integN_ren SU2 haarSU2 n (Nat.succ_pos 7) (tr2 A B) (tr2 B A) (TransLink.renV 8 (tr2 A B)) (tr2_perm A B) (TransLink.isRen 8 (tr2 A B)) F', fun c hc uc => ?_⟩
  have hl := tb_len (fun d => gt c (tr2 A B d)) n 0
  have hg : ∀ d, gt c (tr2 A B d) = gt (tb (fun d => gt c (tr2 A B d)) 0 n) d := fun d => by
    cases Nat.lt_or_ge d n with
    | inl g =>
      rw [tb_gt _ n 0 d g, Nat.zero_add]
    | inr g =>
      obtain ⟨f, ef⟩ := LibNatSub.le_ex g
      have o1 := gt_out c f
      have o2 := gt_out (tb (fun d => gt c (tr2 A B d)) 0 n) f
      rw [hc, ← ef] at o1
      rw [hl, ← ef] at o2
      rw [tr2_ge A B d g, o1, o2]
  refine ⟨_, hl, tb_uc _ n 0 (fun d hd => ?_), fun k hk => ?_, ev_ren (tr2 A B) F' c _ hg⟩
  · rw [Nat.zero_add]
    exact gt_un c _ (by rw [hc]; exact tr2_in A B d hd) uc
  · rw [← hg, tr2_lt A B _ (A.lt k hk), A.de k hk]

theorem e_norm (N : Nat) (y : Q) : ratR.mul (cfQ N) (PolyJensen.E ratR y N) = expR ratR cfQ N y := by
  have h := fc_cf N
  rw [e_fac]
  generalize expR ratR cfQ N y = e
  generalize fc N = a at h ⊢
  generalize cfQ N = c at h ⊢
  refine Eq.trans (b := ratR.mul (ratR.mul a c) e) (by lib_ring) ?_
  rw [h]
  exact ratR.one_mul _

theorem pr_norm (N : Nat) (x : Nat → Q) : ∀ P, ratR.mul (pr (fun _ => cfQ N) P) (pr (fun k => PolyJensen.E ratR (x k) N) P) = prodR ratR cfQ N x P
  | 0 => ratR.one_mul _
  | P + 1 => by
    show ratR.mul (ratR.mul (pr (fun _ => cfQ N) P) (cfQ N)) (ratR.mul (pr (fun k => PolyJensen.E ratR (x k) N) P) (PolyJensen.E ratR (x P) N)) = ratR.mul (prodR ratR cfQ N x P) (expR ratR cfQ N (x P))
    rw [← pr_norm N x P, ← e_norm N (x P)]
    generalize pr (fun _ => cfQ N) P = a
    generalize pr (fun k => PolyJensen.E ratR (x k) N) P = b
    generalize cfQ N = c
    generalize PolyJensen.E ratR (x P) N = d
    lib_ring

theorem ev_sc (a : Q) (F : MP) (c : Cf) : evC SU2.N (mpMul (mpC a) F) c = ratR.mul a (evC SU2.N F c) := by
  show evP (valOf 8 c) (mpMul (mpC a) F) = _
  rw [LinkW.eM, evP_C]
  rfl

/-- **the trace over the steps and the partition function of the box** -/
theorem tr_box (L : Tr) (n : Nat) (g : Q) (hg : ratO.le ratR.zero g) (σ : Tr → Nat × Nat → Q) (hσ : ∀ z p, ab ratR ratO (σ z p) ratR.one) (ε : Nat → Nat → Bool)
    (he : ∀ j, Su (L.1 * L.2.1 * L.2.2 * 3) (ε j)) (hF : ∀ j, Flat (ε j) (Ps L σ)) (δ : Q) (hδ : ratPos.nn δ) (hδ0 : δ ≠ ratR.zero) :
    ∃ N0, ∀ i,
      ratO.le (ratR.mul (pr (fun _ => cfQ (N0 + i)) (n + 1)) (TrB L n (N0 + i) g σ ε)) (ratR.add (ratR.mul (cfQ (N0 + i)) (ZG (bx L n) (sg4 L σ ε) (ratR.mul g (ratR.add ratR.one ratR.one)) (N0 + i))) δ) ∧
      ratO.le (ratR.mul (cfQ (N0 + i)) (ZG (bx L n) (sg4 L σ ε) (ratR.mul g (ratR.add ratR.one ratR.one)) (N0 + i))) (ratR.add (ratR.mul (pr (fun _ => cfQ (N0 + i)) (n + 1)) (TrB L n (N0 + i) g σ ε)) δ) := by
  obtain ⟨N0, h0⟩ := int_small (bY L g) δ (to_pos _ (by_nn L g hg σ hσ)) hδ hδ0 n
  refine ⟨N0, fun i => ?_⟩
  obtain ⟨H, hH, hv⟩ := recode_ex (ccast (nB L n) (C4 (bx L n))) (cT L n) (Eh (YL 2 (ratR.mul g (ratR.add ratR.one ratR.one)) (GBox.Lg (bx L n) (sg4 L σ ε))) (N0 + i))
  have r := h0 i (D (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) n + L.1 * L.2.1 * L.2.2 * 3) (mpMul (mpC (pr (fun _ => cfQ (N0 + i)) (n + 1))) (Rt (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) (FB L n (N0 + i) g σ ε) n)) (mpMul (mpC (cfQ (N0 + i))) H)
    (fun c k => Yj L n g σ ε (uc4 L n c) (n - k)) (fun c _ uc k => yj_ab L n g hg σ hσ ε _ (fun z μ => lq_un c _ uc) (n - k))
    (fun c hc uc => by
      rw [ev_sc, rt_box L n (N0 + i) g σ ε he hF c hc uc]
      exact pr_norm (N0 + i) (fun k => Yj L n g σ ε (uc4 L n c) (n - k)) (n + 1))
    (fun c hc uc => by
      obtain ⟨c', hc', uc', hk, ev⟩ := hv c hc uc
      rw [ev_sc, ev, zg_val (bx L n) (sg4 L σ ε) _ (N0 + i) c' (hc'.trans (nB L n).symm) uc', e_norm,
        step_act L n g σ ε (uc4 L n c) (fun k => Yj L n g σ ε (uc4 L n c) (n - k)) (fun k j e => by
          show Yj L n g σ ε (uc4 L n c) (n - k) = _
          rw [sub_of n k j e])]
      refine congrArg (expR ratR cfQ (N0 + i)) (act_ext _ _ _ _ _ (fun z μ hz hμ => ?_))
      refine lq_eq c c' _ _ ?_ ?_ (hk (z, μ) ⟨hz, hμ⟩).symm
      · rw [hc]
        exact (cT L n).lt (z, μ) ⟨hz, hμ⟩
      · rw [hc', ← nB L n]
        exact GBox.ix_lt _ z μ hz hμ)
  have s1 : integN SU2 haarSU2 (D (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) n + L.1 * L.2.1 * L.2.2 * 3) (mpMul (mpC (pr (fun _ => cfQ (N0 + i)) (n + 1))) (Rt (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) (FB L n (N0 + i) g σ ε) n)) =
      ratR.mul (pr (fun _ => cfQ (N0 + i)) (n + 1)) (TrB L n (N0 + i) g σ ε) := by
    unfold TrB
    rw [tr_unroll]
    exact HaarGenE.integN_smul SU2 haarSU2 _ _ _
  have s2 : integN SU2 haarSU2 (D (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) n + L.1 * L.2.1 * L.2.2 * 3) (mpMul (mpC (cfQ (N0 + i))) H) =
      ratR.mul (cfQ (N0 + i)) (ZG (bx L n) (sg4 L σ ε) (ratR.mul g (ratR.add ratR.one ratR.one)) (N0 + i)) := by
    refine (HaarGenE.integN_smul SU2 haarSU2 _ _ _).trans (congrArg (ratR.mul (cfQ (N0 + i))) ?_)
    unfold ZG
    rw [nB L n]
    exact hH
  rw [s1, s2] at r
  exact r

end TrBox

#print axioms TrBox.un_w
#print axioms TrBox.step_val
#print axioms TrBox.cT
#print axioms TrBox.en_x
#print axioms TrBox.rt_box
#print axioms TrBox.recode_ex
#print axioms TrBox.tr_box
