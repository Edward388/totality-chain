/-
  ym/ChartQuad — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d5, part 3): the energy of a slice in the chart
  of ym/FlatChart is a quadratic form in the small coordinates, from both sides.
  z = (x, y), x the three holonomies, y the 2 m small links; B(x) is the configuration with y = 1, Y(z) = emb(z) B(x)*.
    sm_nb     a link of the small set GridCon.Sm η is at distance at most 7 η from 1
    hc_v      the links of the inverse chart are y_k B_k(x)
    yy_sm     **every link of Y(z) is at distance at most 7 η from 1 when y is in the small set, for every x**
    act_up, act_lo   **2 s E(emb z) ≤ (s + s²) F(x, y) + |P| (1 + s)(16 (7η)² + 4 (7η) p)² and s F(x, y) ≤ (s + s²) 2 E(emb z) + the same
              error**, where F = Σ |curl_x Y + (P₀(x) − 1)|² and |P₀(x) − 1| ≤ p for the plaquettes of B(x)
  E is the energy SliceCut.df.  F is a quadratic polynomial in Y with coefficients which depend on x.  F is not compared with a form which does not
  depend on x, and the kernel of the time links is not treated here.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.PlaqBack
import ym.KerChart

namespace ChartQuad

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open TwistGap (H4 qn qm qc nr dot)
open SheetSum (qo)
open RectStokes (qm_assoc inv_l inv_r one_qm qm_one qn_qc)
open SliceGp (Cf Un unG cfG vl vl_un)
open SU2Char (cN)
open FlatStep (pl mv)
open CurlMove (m1 plq)
open PlaqMove (Nb)
open FlatChart (hc ch x1 bt)
open FibFlat (bk)
open KerChart (emb)
open GridUn (Al)
open GaussSum (sm)
open PlaqBack (rd cub er)
open FlatLoss (join)

/-- 7 η -/
def sz (η : Q) : Q := ratR.add (ratR.add (ratR.add (ratR.add η η) (ratR.add η η)) (ratR.add η η)) η

theorem sz_nn (η : Q) (h : ratO.le ratR.zero η) : ratO.le ratR.zero (sz η) := nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ h h) (nn_add ratR ratO _ _ h h)) (nn_add ratR ratO _ _ h h)) h

/-- the defect by the coordinates v / (1 + w) -/
theorem alg (w a b c j : Q) (u : ratR.add (ratR.mul w w) (ratR.add (ratR.add (ratR.mul a a) (ratR.mul b b)) (ratR.mul c c)) = ratR.one) (h : ratR.mul j (ratR.add ratR.one w) = ratR.one) :
    ratR.add ratR.one (ratR.neg w) = ratR.mul (ratR.add ratR.one w) (nr ratR ⟨ratR.mul j a, ratR.mul j b, ratR.mul j c⟩) := by
  have e : ratR.mul (ratR.add ratR.one w) (nr ratR ⟨ratR.mul j a, ratR.mul j b, ratR.mul j c⟩) =
      ratR.mul (ratR.mul (ratR.mul j (ratR.add ratR.one w)) j) (ratR.add (ratR.add (ratR.add (ratR.mul w w) (ratR.add (ratR.add (ratR.mul a a) (ratR.mul b b)) (ratR.mul c c))) (ratR.neg (ratR.mul w w))) ratR.zero) := by
    dsimp only [nr, dot]
    lib_ring
  rw [e, h, u]
  have e2 : ratR.mul (ratR.mul ratR.one j) (ratR.add (ratR.add ratR.one (ratR.neg (ratR.mul w w))) ratR.zero) = ratR.mul (ratR.mul j (ratR.add ratR.one w)) (ratR.add ratR.one (ratR.neg w)) := by lib_ring
  rw [e2, h, ratR.one_mul]

/-- **a link of the small set** -/
theorem sm_nb (η : Q) (η0 : ratO.le ratR.zero η) (q : H4 Q) (u : qn ratR q = ratR.one) (h : GridCon.Sm η q) : CurlMove.Sm ratR ratO (sz η) q := by
  obtain ⟨p0, j, hj, h1, h2, h3⟩ := h
  have w1 := (TrunStep.wb q u).2
  refine ⟨u, sz_nn η η0, ?_⟩
  rw [CurlMove.qn_m1 ratR q u]
  have n := GridPt.nr_le ⟨ratR.mul j q.v.x, ratR.mul j q.v.y, ratR.mul j q.v.z⟩ (ratR.add η η) h1 h2 h3
  have e := alg q.w q.v.x q.v.y q.v.z j u hj
  rw [e]
  have n0 := TwistGap.nr0 ratR ratO ⟨ratR.mul j q.v.x, ratR.mul j q.v.y, ratR.mul j q.v.z⟩
  generalize nr ratR ⟨ratR.mul j q.v.x, ratR.mul j q.v.y, ratR.mul j q.v.z⟩ = N at n n0
  have a := ratO.mul_nonneg _ _ w1 n0
  have t := to_sub ratR ratO _ _ n
  generalize q.w = w at a
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ a a) (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ t t) (nn_add ratR ratO _ _ t t))) (SphPos.sq0 η)) ?_
  unfold sz
  lib_ring

theorem al_at (η : Q) : ∀ n (y : Cf ratR n) k, k < n → Al η n y → GridCon.Sm η (vl ratR n y k)
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | _ + 1, _, 0, _, a => a.1
  | n + 1, y, k + 1, h, a => al_at η n y.2 k (Nat.lt_of_succ_lt_succ h) a.2

theorem vl_ge : ∀ n (y : Cf ratR n) k, n ≤ k → vl ratR n y k = qo ratR
  | 0, _, _, _ => rfl
  | _ + 1, _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | n + 1, y, k + 1, h => vl_ge n y.2 k (Nat.le_of_succ_le_succ h)

theorem one_sm (b : Q) (b0 : ratO.le ratR.zero b) : CurlMove.Sm ratR ratO b (qo ratR) := by
  refine ⟨PlaqMove.qo1 ratR, b0, ?_⟩
  rw [CurlMove.qn_m1 ratR _ (PlaqMove.qo1 ratR)]
  refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ b0 b0) ?_
  dsimp only [qo]
  lib_ring

section
variable (q m : Nat)

theorem bk_un (x : Cf ratR 3) (k : Nat) : qn ratR (bk q m (vl ratR 3 x) (m + (3 + k))) = ratR.one := by
  rw [← FlatChart.bt_v]
  exact vl_un ratR 4 _ _

/-- **the links of the inverse chart** -/
theorem hc_v (x : Cf ratR 3) (y : Cf ratR (m + m)) (k : Nat) (hk : k < m + m) :
    vl ratR (m + m) (hc q m x y) k = qm ratR (vl ratR (m + m) y k) (bk q m (vl ratR 3 x) (m + (3 + k))) := by
  have e := FlatChart.ch_v q m x (hc q m x y) k hk
  rw [FlatChart.ch_hc] at e
  rw [e, qm_assoc, inv_l ratR _ (bk_un q m x k), qm_one]

/-- the configuration with y = 1 -/
def Bs (x : Cf ratR 3) (l : Nat) : H4 Q := vl ratR (m + m + 3 + m) (emb q m (x, (cfG ratR (m + m)).on)) l
/-- the small coordinates of all links -/
def yy (z : Cf ratR 3 × Cf ratR (m + m)) (l : Nat) : H4 Q := qm ratR (vl ratR (m + m + 3 + m) (emb q m z) l) (qc ratR (Bs q m z.1 l))

theorem bs_un (x : Cf ratR 3) (l : Nat) : qn ratR (Bs q m x l) = ratR.one := vl_un ratR _ _ _

/-- the links of the chart -/
theorem em_1 (z : Cf ratR 3 × Cf ratR (m + m)) (i : Nat) (hi : i < m) : vl ratR (m + m + 3 + m) (emb q m z) i = qo ratR :=
  (TreeHol.vl_jl (m + m + 3) m (cfG ratR m).on (join (m + m) 3 z.1 (hc q m z.1 z.2)) i hi).trans (BlockMove.vl_on m i)
theorem em_2 (z : Cf ratR 3 × Cf ratR (m + m)) (μ : Nat) (hμ : μ < 3) : vl ratR (m + m + 3 + m) (emb q m z) (m + μ) = vl ratR 3 z.1 μ :=
  (TreeHol.vl_jr (m + m + 3) m (cfG ratR m).on (join (m + m) 3 z.1 (hc q m z.1 z.2)) μ).trans (TreeHol.vl_jl (m + m) 3 z.1 (hc q m z.1 z.2) μ hμ)
theorem em_3 (z : Cf ratR 3 × Cf ratR (m + m)) (k : Nat) : vl ratR (m + m + 3 + m) (emb q m z) (m + (3 + k)) = vl ratR (m + m) (hc q m z.1 z.2) k :=
  (TreeHol.vl_jr (m + m + 3) m (cfG ratR m).on (join (m + m) 3 z.1 (hc q m z.1 z.2)) (3 + k)).trans (TreeHol.vl_jr (m + m) 3 z.1 (hc q m z.1 z.2) k)

theorem yy_3 (z : Cf ratR 3 × Cf ratR (m + m)) (k : Nat) (hk : k < m + m) : yy q m z (m + (3 + k)) = vl ratR (m + m) z.2 k := by
  unfold yy Bs
  rw [em_3, em_3]
  dsimp only
  rw [hc_v q m _ _ k hk, hc_v q m _ _ k hk, BlockMove.vl_on, one_qm, qm_assoc, inv_r ratR _ (bk_un q m z.1 k), qm_one]

/-- **the small coordinates are small** -/
theorem yy_sm (η : Q) (η0 : ratO.le ratR.zero η) (z : Cf ratR 3 × Cf ratR (m + m)) (a : Al η (m + m) z.2) (l : Nat) : CurlMove.Sm ratR ratO (sz η) (yy q m z l) := by
  have same : vl ratR (m + m + 3 + m) (emb q m z) l = Bs q m z.1 l → CurlMove.Sm ratR ratO (sz η) (yy q m z l) := fun e => by
    unfold yy
    rw [e, inv_r ratR _ (bs_un q m z.1 l)]
    exact one_sm _ (sz_nn η η0)
  cases Nat.lt_or_ge l m with
  | inl h => exact same ((em_1 q m z l h).trans (em_1 q m (z.1, (cfG ratR (m + m)).on) l h).symm)
  | inr h =>
    obtain ⟨i, e⟩ := ConcHalf.le_ex m l h
    subst e
    cases Nat.lt_or_ge i 3 with
    | inl h3 => exact same ((em_2 q m z i h3).trans (em_2 q m (z.1, (cfG ratR (m + m)).on) i h3).symm)
    | inr h3 =>
      obtain ⟨k, e⟩ := ConcHalf.le_ex 3 i h3
      subst e
      cases Nat.lt_or_ge k (m + m) with
      | inl hk =>
        rw [yy_3 q m z k hk]
        exact sm_nb η η0 _ (vl_un ratR _ _ _) (al_at η (m + m) z.2 k hk a)
      | inr hk => exact same ((em_3 q m z k).trans ((vl_ge _ _ k hk).trans ((em_3 q m (z.1, (cfG ratR (m + m)).on) k).trans (vl_ge _ _ k hk)).symm))

/-- the displaced base configuration is the point of the chart -/
theorem back (z : Cf ratR 3 × Cf ratR (m + m)) (l : Nat) : mv ratR (Bs q m z.1) (rd ratR (Bs q m z.1) (yy q m z)) l = vl ratR (m + m + 3 + m) (emb q m z) l := by
  rw [PlaqBack.left ratR _ _ (bs_un q m z.1)]
  unfold yy
  rw [qm_assoc, inv_l ratR _ (bs_un q m z.1 l), qm_one]

theorem pl_cg (u u' : Nat → H4 Q) (h : ∀ l, u l = u' l) (p : Nat × Nat × Nat × Nat) : pl ratR u p = pl ratR u' p := by
  unfold FlatStep.pl
  rw [h, h, h, h]

theorem two_df (f : Nat × Nat × Nat × Nat → Q) : ∀ P : List (Nat × Nat × Nat × Nat),
    sm ratR (fun p => ratR.add (ratR.add ratR.one (ratR.neg (f p))) (ratR.add ratR.one (ratR.neg (f p)))) P =
      ratR.add (ratR.add (cN ratR P.length) (ratR.neg (sm ratR f P))) (ratR.add (cN ratR P.length) (ratR.neg (sm ratR f P)))
  | [] => by
    show ratR.zero = ratR.add (ratR.add ratR.zero (ratR.neg ratR.zero)) (ratR.add ratR.zero (ratR.neg ratR.zero))
    lib_ring
  | p :: P => by
    show ratR.add (ratR.add (ratR.add ratR.one (ratR.neg (f p))) (ratR.add ratR.one (ratR.neg (f p)))) (sm ratR _ P) =
      ratR.add (ratR.add (ratR.add ratR.one (cN ratR P.length)) (ratR.neg (ratR.add (f p) (sm ratR f P)))) (ratR.add (ratR.add ratR.one (cN ratR P.length)) (ratR.neg (ratR.add (f p) (sm ratR f P))))
    rw [two_df f P]
    generalize sm ratR f P = g
    generalize cN ratR P.length = n
    lib_ring

/-- the quadratic form at the holonomies x -/
def Fx (P : List (Nat × Nat × Nat × Nat)) (z : Cf ratR 3 × Cf ratR (m + m)) : Q := sm ratR (cub ratR (Bs q m z.1) (rd ratR (Bs q m z.1) (yy q m z))) P
/-- twice the energy -/
def E2 (P : List (Nat × Nat × Nat × Nat)) (z : Cf ratR 3 × Cf ratR (m + m)) : Q :=
  ratR.add (SliceCut.df (m + m + 3 + m) P (emb q m z)) (SliceCut.df (m + m + 3 + m) P (emb q m z))

theorem en (P : List (Nat × Nat × Nat × Nat)) (z : Cf ratR 3 × Cf ratR (m + m)) :
    sm ratR (PlaqQuad.dfp ratR (Bs q m z.1) (rd ratR (Bs q m z.1) (yy q m z))) P = E2 q m P z := by
  refine (CellLoss.sm_cg ratR _ (fun p => ratR.add (ratR.add ratR.one (ratR.neg (pl ratR (vl ratR (m + m + 3 + m) (emb q m z)) p))) (ratR.add ratR.one (ratR.neg (pl ratR (vl ratR (m + m + 3 + m) (emb q m z)) p)))) (fun p => ?_) P).trans (two_df _ P)
  unfold PlaqQuad.dfp
  rw [pl_cg _ _ (back q m z) p]

variable (P : List (Nat × Nat × Nat × Nat)) (η : Q) (η0 : ratO.le ratR.zero η) (z : Cf ratR 3 × Cf ratR (m + m)) (a : Al η (m + m) z.2) (s : Q) (s0 : ratO.le ratR.zero s) (p : Q)
  (hp : ∀ r, r ∈ P → Nb ratR ratO (m1 ratR (plq ratR (Bs q m z.1) r)) p)

include η0 a s0 hp in
/-- **the energy from above** -/
theorem act_up : ratO.le (ratR.mul s (E2 q m P z)) (ratR.add (ratR.mul (ratR.add s (ratR.mul s s)) (Fx q m P z)) (ratR.mul (cN ratR P.length) (er ratR s (sz η) p))) := by
  have h := PlaqBack.sup ratR ratO PolyLoss.rtQ one_nn s s0 (sz η) p (sz_nn η η0) (Bs q m z.1) (rd ratR (Bs q m z.1) (yy q m z)) (bs_un q m z.1)
    (PlaqBack.left_sm ratR ratO (sz η) _ _ (bs_un q m z.1) (yy_sm q m η η0 z a)) P hp
  rw [en q m P z] at h
  exact h

include η0 a s0 hp in
/-- **the energy from below** -/
theorem act_lo : ratO.le (ratR.mul s (Fx q m P z)) (ratR.add (ratR.mul (ratR.add s (ratR.mul s s)) (E2 q m P z)) (ratR.mul (cN ratR P.length) (er ratR s (sz η) p))) := by
  have h := PlaqBack.slo ratR ratO PolyLoss.rtQ one_nn s s0 (sz η) p (sz_nn η η0) (Bs q m z.1) (rd ratR (Bs q m z.1) (yy q m z)) (bs_un q m z.1)
    (PlaqBack.left_sm ratR ratO (sz η) _ _ (bs_un q m z.1) (yy_sm q m η η0 z a)) P hp
  rw [en q m P z] at h
  exact h
end

end ChartQuad
#print axioms ChartQuad.sz_nn
#print axioms ChartQuad.alg
#print axioms ChartQuad.sm_nb
#print axioms ChartQuad.al_at
#print axioms ChartQuad.vl_ge
#print axioms ChartQuad.one_sm
#print axioms ChartQuad.bk_un
#print axioms ChartQuad.hc_v
#print axioms ChartQuad.bs_un
#print axioms ChartQuad.em_1
#print axioms ChartQuad.em_2
#print axioms ChartQuad.em_3
#print axioms ChartQuad.yy_3
#print axioms ChartQuad.yy_sm
#print axioms ChartQuad.back
#print axioms ChartQuad.pl_cg
#print axioms ChartQuad.two_df
#print axioms ChartQuad.en
#print axioms ChartQuad.act_up
#print axioms ChartQuad.act_lo
