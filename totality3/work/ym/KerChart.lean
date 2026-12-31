/-
  ym/KerChart — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route c2, part 4): the kernel of a slice in the chart
  of ym/FlatChart satisfies the conditions of ym/MixGrid.
  A point of the chart is z = (x, y), x the three closing links, y the 2 m small coordinates; emb z is the configuration of the slice, with the
  tree links 1.
    Ul         maps into the configurations whose links change uniformly little; ul_ga, ul_jn: gauge transformations and joined blocks
    uc_av      averages with a probability weight keep the uniform continuity
    Kc         the kernel, averaged over the gauge transformations h and divided by its bound K₀, at two points of the chart
    kc         **1/K₀ ≤ Kc ≤ 1, and for every ε > 0 there is t < 1 such that Kc in each variable and the cut-off g∘emb change by at most ε
               when one coordinate of y changes with t ≤ S, uniformly in the holonomies**
    kc_gs      the cut-off is at most ε outside the small set of y, for every x
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.MixGrid
import ym.KerCont
import ym.FlatChart

namespace KerChart

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open YMChain (Pos)
open TwistGap (H4 qm qc qn)
open SheetSum (qo)
open SliceGp (Un Cf unG cfG vl vl_un ax)
open TrunStep (Mx Ve)
open SU2Char (cN)
open CubeMono (I I_mo I_ad I_c)
open LinkInv (wn ln)
open GaugeAct (ga ul)
open FlatLoss (join)
open GridUn LinkCont KerCont
open PowMod (Mo)
open MixGrid (Dx)
open RadMom (ab)
open BoxKer (cu)
open SliceTree (Pb)
open FlatChart (hc ch x1 bt)

section
variable {ι : Type} {n0 : Nat}

/-- every link changes uniformly little -/
def Ul (n : Nat) (F : ι → Cf ratR n0 → Cf ratR n) : Prop := ∀ k, Uh (fun i y => vl ratR n (F i y) k)

theorem ul_ga (v : Nat) (h : ι → Cf ratR v) : ∀ (n : Nat) (s t : Nat → Nat) (F : ι → Cf ratR n0 → Cf ratR n), Ul n F → Ul n (fun i y => ga v n s t (h i) (F i y))
  | 0, _, _, _, _ => fun _ => uh_i (fun _ => qo ratR) (fun _ => RectStokes.qo_un ratR)
  | n + 1, s, t, F, H => fun k => match k with
    | 0 => uh_qm _ _ (uh_qm _ _ (uh_i (fun i => (ul v (h i) (s 0)).1) (fun i => (ul v (h i) (s 0)).2)) (H 0)) (uh_qc _ (uh_i (fun i => (ul v (h i) (t 0)).1) (fun i => (ul v (h i) (t 0)).2)))
    | k + 1 => ul_ga v h n (fun i => s (i + 1)) (fun i => t (i + 1)) (fun i y => (F i y).2) (fun k => H (k + 1)) k

theorem ul_jn (n : Nat) (F : ι → Cf ratR n0 → Cf ratR n) (H : Ul n F) : ∀ (m : Nat) (a : ι → Cf ratR m), Ul (n + m) (fun i y => join n m (a i) (F i y))
  | 0, _ => H
  | m + 1, a => fun k => match k with
    | 0 => uh_i (fun i => (a i).1.1) (fun i => (a i).1.2)
    | k + 1 => ul_jn n F H m (fun i => (a i).2) k

variable (n : Nat) (a b : Q) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (F : ι → Cf ratR n0 → Cf ratR n) (H : Ul n F)

include H in
theorem uc_up' : Uc (fun i y => FlatStep.up ratR P (vl ratR n (F i y))) :=
  uc_sm (fun p i y => FlatStep.pl ratR (vl ratR n (F i y)) p) (fun p => (uh_qm _ _ (uh_qm _ _ (uh_qm _ _ (H p.1) (H p.2.1)) (uh_qc _ (H p.2.2.1))) (uh_qc _ (H p.2.2.2))).w) P

include H in
theorem uc_ax' (c : ι → Cf ratR n) : Uc (fun i y => ax ratR a b L P n (F i y) (c i)) := by
  obtain ⟨B, B0, hB⟩ := bd_up n P
  exact uc_ad _ _ (uc_mu _ _ (uc_c a) (uc_sm (fun l i y => StepCost.S ratR (vl ratR n (F i y) l) (vl ratR n (c i) l)) (fun l => (uh_qm _ _ (H l) (uh_qc _ (uh_i (fun i => vl ratR n (c i) l) (fun i => vl_un ratR n (c i) l)))).w) L))
    (uc_mu _ _ (uc_c b) (uc_ad _ _ (uc_up' n P F H) (uc_i (fun i => FlatStep.up ratR P (vl ratR n (c i))) B B0 (fun i => hB (c i)))))

include H in
theorem uc_ve' (N : Nat) (c : ι → Cf ratR n) : Uc (fun i y => Ve n a b L P N (F i y) (c i)) :=
  uc_cg _ _ (fun i y => TruncGo.ve_e n a b L P N (F i y) (c i)) (uc_ex n0 _ (uc_ad _ _ (uc_ax' n a b L P F H c) (uc_c (Mx a b L P))) N)

include H in
theorem uc_gq' (ρ : Q) (M M' : Nat) : Uc (fun i y => PolySg.gq n P ρ M M' (F i y)) := by
  have d : Uc (fun i y => SliceCut.df n P (F i y)) := uc_ad _ _ (uc_c (cN ratR P.length)) (uc_ng _ (uc_up' n P F H))
  have u : Uc (fun i y => PolySg.uq n P ρ (F i y)) := uc_ad _ _ (uc_c ratR.one) (uc_ng _ (uc_mu _ _ (uc_c ρ) d))
  exact uc_ad _ _ (uc_c ratR.one) (uc_ng _ (uc_pw _ (uc_ad _ _ (uc_c ratR.one) (uc_ng _ (uc_pw _ u M))) M'))
end

/-! ## averages -/

section
variable {J : Type} (u : J → Q) (lu : List J) (u0 : ∀ j, ratO.le ratR.zero (u j)) (u1 : I ratR u lu (fun _ => ratR.one) = ratR.one)

include u0 u1 in
theorem av_ab (f : J → Q) (B : Q) (h : ∀ j, ab ratR ratO (f j) B) : ab ratR ratO (I ratR u lu f) B := by
  have eB : I ratR u lu (fun _ => B) = B := by
    rw [NaProd.I_k, u1]
    lib_ring
  have p := I_mo ratR ratO u lu u0 _ _ (fun j => (h j).1)
  have q := I_mo ratR ratO u lu u0 (fun j => ratR.mul (ratR.neg ratR.one) (f j)) (fun _ => B) (fun j => ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (by lib_ring)) (h j).2)
  rw [eB] at p q
  rw [I_c] at q
  exact ⟨p, ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (by lib_ring)) q⟩

include u0 u1 in
theorem uc_av {ι : Type} {n0 : Nat} (G : ι × J → Cf ratR n0 → Q) (h : Uc G) : Uc (fun i y => I ratR u lu (fun j => G (i, j) y)) := by
  obtain ⟨⟨B, B0, hB⟩, m⟩ := h
  refine ⟨⟨B, B0, fun i y => av_ab u lu u0 u1 _ B (fun j => hB (i, j) y)⟩, fun ε e0 => ?_⟩
  obtain ⟨t, t0, t1, k⟩ := m ε e0
  refine ⟨t, t0, t1, fun i x y d => ?_⟩
  have r := av_ab u lu u0 u1 (fun j => ratR.add (G (i, j) y) (ratR.mul (ratR.neg ratR.one) (G (i, j) x))) ε (fun j => by
    have e : ratR.mul (ratR.neg ratR.one) (G (i, j) x) = ratR.neg (G (i, j) x) := by lib_ring
    show ab ratR ratO (ratR.add (G (i, j) y) (ratR.mul (ratR.neg ratR.one) (G (i, j) x))) ε
    rw [e]
    exact k (i, j) x y d)
  rw [I_ad, I_c] at r
  have e : ratR.mul (ratR.neg ratR.one) (I ratR u lu (fun j => G (i, j) x)) = ratR.neg (I ratR u lu (fun j => G (i, j) x)) := by lib_ring
  rw [e] at r
  exact r

include u0 u1 in
theorem av_bd (f : J → Q) (c d : Q) (h : ∀ j, ratO.le c (f j) ∧ ratO.le (f j) d) : ratO.le c (I ratR u lu f) ∧ ratO.le (I ratR u lu f) d := by
  have e : ∀ B : Q, I ratR u lu (fun _ => B) = B := fun B => by
    rw [NaProd.I_k, u1]
    lib_ring
  have p := I_mo ratR ratO u lu u0 _ _ (fun j => (h j).1)
  have q := I_mo ratR ratO u lu u0 _ _ (fun j => (h j).2)
  rw [e] at p q
  exact ⟨p, q⟩
end

/-! ## the chart -/

/-- the configuration of a point of the chart -/
def emb (q m : Nat) (z : Cf ratR 3 × Cf ratR (m + m)) : Cf ratR (m + m + 3 + m) := SliceCut.pt3 (m + m) 3 m z.1 (hc q m z.1 z.2)

theorem ul_emb {ι : Type} (q m : Nat) (ξ : ι → Cf ratR 3) : Ul (m + m + 3 + m) (fun i (y : Cf ratR (m + m)) => emb q m (ξ i, y)) :=
  ul_jn (m + m + 3) _ (ul_jn (m + m) _ (ul_ga 4 (fun i => (cfG ratR 4).iv (x1 (ξ i))) (m + m) (fun _ => 0) (bt q m) (fun _ y => y) (fun k => uc_vl k)) 3 ξ) m (fun _ => (cfG ratR m).on)

/-- continuity in the coordinates gives it for the pairs -/
theorem mo_p {X ι : Type} {n0 : Nat} (F : X × ι → Cf ratR n0 → Q) (G : ι → X × Cf ratR n0 → Q) (hG : ∀ i z, G i z = F (z.1, i) z.2) (t ε : Q)
    (h : ∀ i x y, Dn t n0 x y → ab ratR ratO (ratR.add (F i y) (ratR.neg (F i x))) ε) (i : ι) : Mo (Dx X t n0) ε (G i) := fun p r d => by
  obtain ⟨x, y⟩ := p
  obtain ⟨x', y'⟩ := r
  obtain ⟨e, d⟩ := d
  have e' : x = x' := e
  subst e'
  rw [hG, hG]
  exact um_mo n0 F t ε h (x, i) y y' d

section
variable (q m v : Nat) (s t : Nat → Nat) (a b : Q) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (N : Nat) (w1 : Un ratR → Q) (l1 : List (Un ratR))

/-- **the kernel in the chart** -/
def Kc (z z' : Cf ratR 3 × Cf ratR (m + m)) : Q :=
  ratR.mul (invQ (K0 a b L P N)) (I ratR (wn w1 v) (ln l1 v) (fun h => Ve (m + m + 3 + m) a b L P N (emb q m z) (ga v (m + m + 3 + m) s t h (emb q m z'))))

variable (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b) (w0 : ∀ u, ratO.le ratR.zero (w1 u)) (I1 : I ratR w1 l1 (fun _ => ratR.one) = ratR.one)

include a0 b0 w0 I1 in
/-- **the conditions on the kernel and the cut-off in the chart** -/
theorem kc (ρ : Q) (M M' : Nat) : Pos ratR ratO (invQ (K0 a b L P N)) ∧ ratO.le (invQ (K0 a b L P N)) ratR.one ∧
    (∀ z z', ratO.le (invQ (K0 a b L P N)) (Kc q m v s t a b L P N w1 l1 z z') ∧ ratO.le (Kc q m v s t a b L P N w1 l1 z z') ratR.one) ∧
    ∀ ε, Pos ratR ratO ε → ∃ θ, ratO.le ratR.zero θ ∧ Pos ratR ratO (ratR.add ratR.one (ratR.neg θ)) ∧
      Mo (Dx (Cf ratR 3) θ (m + m)) ε (fun z => PolySg.gq (m + m + 3 + m) P ρ M M' (emb q m z)) ∧
      (∀ z', Mo (Dx (Cf ratR 3) θ (m + m)) ε (fun z => Kc q m v s t a b L P N w1 l1 z z')) ∧ (∀ z, Mo (Dx (Cf ratR 3) θ (m + m)) ε (Kc q m v s t a b L P N w1 l1 z)) := by
  obtain ⟨ip, i1, vb, _⟩ := ker (m + m + 3 + m) a b L P a0 b0 N ρ M M'
  obtain ⟨h0, h1⟩ := NaProd.un_n w1 l1 v w0 I1
  have sy : ∀ x y : Cf ratR (m + m + 3 + m), Ve (m + m + 3 + m) a b L P N x y = Ve (m + m + 3 + m) a b L P N y x := fun x y => by rw [TruncGo.ve_e, TruncGo.ve_e, GaugeAct.ax_cm]
  refine ⟨ip, i1, fun z z' => ?_, fun ε e0 => ?_⟩
  · unfold Kc
    rw [← I_c]
    exact av_bd (wn w1 v) (ln l1 v) h0 h1 _ _ _ (fun h => vb _ _)
  · -- the three functions, with the parameters x and the other point
    have A : Uc (fun (i : Cf ratR 3 × (Cf ratR 3 × Cf ratR (m + m))) (y : Cf ratR (m + m)) => Kc q m v s t a b L P N w1 l1 (i.1, y) i.2) :=
      uc_mu _ _ (uc_c (invQ (K0 a b L P N))) (uc_av (wn w1 v) (ln l1 v) h0 h1
        (fun (j : (Cf ratR 3 × (Cf ratR 3 × Cf ratR (m + m))) × Cf ratR v) y => Ve (m + m + 3 + m) a b L P N (emb q m (j.1.1, y)) (ga v (m + m + 3 + m) s t j.2 (emb q m j.1.2)))
        (uc_ve' (m + m + 3 + m) a b L P _ (ul_emb q m (fun j : (Cf ratR 3 × (Cf ratR 3 × Cf ratR (m + m))) × Cf ratR v => j.1.1)) N (fun j => ga v (m + m + 3 + m) s t j.2 (emb q m j.1.2))))
    have B : Uc (fun (i : Cf ratR 3 × (Cf ratR 3 × Cf ratR (m + m))) (y : Cf ratR (m + m)) => Kc q m v s t a b L P N w1 l1 i.2 (i.1, y)) :=
      uc_mu _ _ (uc_c (invQ (K0 a b L P N))) (uc_av (wn w1 v) (ln l1 v) h0 h1
        (fun (j : (Cf ratR 3 × (Cf ratR 3 × Cf ratR (m + m))) × Cf ratR v) y => Ve (m + m + 3 + m) a b L P N (emb q m j.1.2) (ga v (m + m + 3 + m) s t j.2 (emb q m (j.1.1, y))))
        (uc_cg (fun (j : (Cf ratR 3 × (Cf ratR 3 × Cf ratR (m + m))) × Cf ratR v) y => Ve (m + m + 3 + m) a b L P N (ga v (m + m + 3 + m) s t j.2 (emb q m (j.1.1, y))) (emb q m j.1.2)) _
          (fun j y => sy (emb q m j.1.2) (ga v (m + m + 3 + m) s t j.2 (emb q m (j.1.1, y))))
          (uc_ve' (m + m + 3 + m) a b L P (fun (j : (Cf ratR 3 × (Cf ratR 3 × Cf ratR (m + m))) × Cf ratR v) y => ga v (m + m + 3 + m) s t j.2 (emb q m (j.1.1, y)))
            (ul_ga v (fun j : (Cf ratR 3 × (Cf ratR 3 × Cf ratR (m + m))) × Cf ratR v => j.2) (m + m + 3 + m) s t (fun j y => emb q m (j.1.1, y))
              (ul_emb q m (fun j : (Cf ratR 3 × (Cf ratR 3 × Cf ratR (m + m))) × Cf ratR v => j.1.1))) N (fun j => emb q m j.1.2))))
    have C : Uc (fun (i : Cf ratR 3 × (Cf ratR 3 × Cf ratR (m + m))) (y : Cf ratR (m + m)) => PolySg.gq (m + m + 3 + m) P ρ M M' (emb q m (i.1, y))) :=
      uc_gq' (m + m + 3 + m) P (fun (i : Cf ratR 3 × (Cf ratR 3 × Cf ratR (m + m))) (y : Cf ratR (m + m)) => emb q m (i.1, y))
        (ul_emb q m (fun i : Cf ratR 3 × (Cf ratR 3 × Cf ratR (m + m)) => i.1)) ρ M M'
    obtain ⟨θ, t0, t1, h⟩ := two _ _ ε ε (A.mo ε e0) (B.mo ε e0)
    obtain ⟨θ', t0', t1', h'⟩ := C.mo ε e0
    have fin : ∀ τ, ratO.le θ τ → ratO.le θ' τ → Mo (Dx (Cf ratR 3) τ (m + m)) ε (fun z => PolySg.gq (m + m + 3 + m) P ρ M M' (emb q m z)) ∧
        (∀ z', Mo (Dx (Cf ratR 3) τ (m + m)) ε (fun z => Kc q m v s t a b L P N w1 l1 z z')) ∧ (∀ z, Mo (Dx (Cf ratR 3) τ (m + m)) ε (Kc q m v s t a b L P N w1 l1 z)) := fun τ l l' =>
      ⟨mo_p (fun (i : Cf ratR 3 × (Cf ratR 3 × Cf ratR (m + m))) y => PolySg.gq (m + m + 3 + m) P ρ M M' (emb q m (i.1, y))) (fun _ z => PolySg.gq (m + m + 3 + m) P ρ M M' (emb q m z)) (fun _ _ => rfl) τ ε (fun i x y d => h' i x y (dn_mo _ _ l' _ x y d)) ((cfG ratR 3).on, (cfG ratR (m + m)).on),
        fun z' => mo_p (fun (i : Cf ratR 3 × (Cf ratR 3 × Cf ratR (m + m))) y => Kc q m v s t a b L P N w1 l1 (i.1, y) i.2) (fun z' z => Kc q m v s t a b L P N w1 l1 z z') (fun _ _ => rfl) τ ε (fun i x y d => (h i x y (dn_mo _ _ l _ x y d)).1) z',
        fun z => mo_p (fun (i : Cf ratR 3 × (Cf ratR 3 × Cf ratR (m + m))) y => Kc q m v s t a b L P N w1 l1 i.2 (i.1, y)) (fun z z' => Kc q m v s t a b L P N w1 l1 z z') (fun _ _ => rfl) τ ε (fun i x y d => (h i x y (dn_mo _ _ l _ x y d)).2) z⟩
    cases ratO.le_total θ θ' with
    | inl l => exact ⟨θ', t0', t1', fin θ' l (ratO.le_refl _)⟩
    | inr l => exact ⟨θ, t0, t1, fin θ (ratO.le_refl _) l⟩
end

section
variable (q m : Nat) (hV : (cu (q + 1)).1 * (cu (q + 1)).2.1 * (cu (q + 1)).2.2 = m + 1) (b s : Q) (b0 : ratO.le ratR.zero b) (bn : b ≠ ratR.zero) (s0 : ratO.le ratR.zero s) (d : Nat)
  (hs : ratO.le (ratR.add (cN ratR (d + 1)) (cN ratR (d + 1))) (ratR.mul b s))
  (η : Q) (η0 : ratO.le ratR.zero η) (η1 : ratO.le η ratR.one) (hη : ratO.le (ratR.mul (cN ratR (FibFlat.Nf q * FibFlat.Nf q)) s) (ratR.mul η η))
  (ρ : Q) (ρ0 : ratO.le ratR.zero ρ) (hρ : ratO.le (ratR.mul ρ (ratR.add (cN ratR (Pb (cu (q + 1)) m).length) (cN ratR (Pb (cu (q + 1)) m).length))) ratR.one)
  (M M' : Nat) (e2 ε : Q) (he : ratO.le (ratR.mul b e2) (cN ratR (d + 1)))
  (hε : ratO.le (ratR.mul (cN ratR M') (PolyCut.pw ratR (ratR.add ratR.one (ratR.neg (ratR.mul ρ e2))) M)) ε)

include hV b0 bn s0 hs η0 η1 hη ρ0 hρ he hε in
/-- **the cut-off in the chart** -/
theorem kc_gs (z : Cf ratR 3 × Cf ratR (m + m)) : Al η (m + m) z.2 ∨ ratO.le (PolySg.gq (m + m + 3 + m) (Pb (cu (q + 1)) m) ρ M M' (emb q m z)) ε := by
  have g := FlatChart.gs q m hV b s b0 bn s0 d hs η η0 η1 hη ρ ρ0 hρ M M' e2 ε he hε z.1 (hc q m z.1 z.2)
  rw [FlatChart.ch_hc] at g
  exact g
end

end KerChart
#print axioms KerChart.ul_ga
#print axioms KerChart.ul_jn
#print axioms KerChart.uc_up'
#print axioms KerChart.uc_ax'
#print axioms KerChart.uc_ve'
#print axioms KerChart.uc_gq'
#print axioms KerChart.av_ab
#print axioms KerChart.uc_av
#print axioms KerChart.av_bd
#print axioms KerChart.ul_emb
#print axioms KerChart.mo_p
#print axioms KerChart.kc
#print axioms KerChart.kc_gs
