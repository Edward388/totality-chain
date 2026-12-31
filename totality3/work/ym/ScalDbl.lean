/-
  ym/ScalDbl — T45, CL1-b3 (Band0, region of BandP, step 47m-15bc): **the scalar box doubled in time against the square of the box**.
    size    two numberings of the same points have the same length
    ws_ex   the scalar form with a positive mass has pivots
    twice   k₁(p)² ∏p(W₂) ≤ 4 (k₂(p) (1 + c))² (∏p(W))², W the scalar form of the box with 2^i times, W₂ that with 2^(i+1) times, in any numberings;
            here c with 4 ≤ c n² μ, n = 2^i, pays for the constant modes
  It joins ym/ScalRat.ratio, DblPiv.split, DblRing.dbl and TimeNum.form, and is the hypothesis W₂ ≤ E W² of ym/GaugeTwo.twice.  The constants depend on the ratio
  p of the sides and on c only.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.TimeNum
import ym.ScalRat
import ym.GaugeTwo

namespace ScalDbl

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert)
open YMChain (Pos)
open OrthSys HalfOb RingForm RingMode AddRing RingShift BoxShift OpHodge SiteForm LinkBox DblRing
open PivAdd (PD pd)
open PivMove (dg dg_s dg_ok)
open PivFun (su Is)
open ModeSum (su_ext bx)
open NumSys (Nm' nj bas kr t_su)
open SU2Char (cN)
open RootLow (o1)

/-! ## the length of a numbering -/

theorem cN_i : ∀ n m : Nat, cN ratR n = cN ratR m → n = m
  | 0, 0, _ => rfl
  | 0, m + 1, h => absurd (show ratR.add ratR.one (cN ratR m) = ratR.zero from h.symm) (HomPos.pos_ge _ (of_cert ratR ratO _ _ _ (SU2CharExp.cN_nn ratR ratO o1 m) (by lib_ring))).2
  | n + 1, 0, h => absurd (show ratR.add ratR.one (cN ratR n) = ratR.zero from h) (HomPos.pos_ge _ (of_cert ratR ratO _ _ _ (SU2CharExp.cN_nn ratR ratO o1 n) (by lib_ring))).2
  | n + 1, m + 1, h => by
    have q : ∀ x : Q, x = ratR.add (ratR.neg ratR.one) (ratR.add ratR.one x) := fun x => by lib_ring
    have h' : ratR.add ratR.one (cN ratR n) = ratR.add ratR.one (cN ratR m) := h
    exact congrArg Nat.succ (cN_i n m ((q _).trans ((congrArg (ratR.add (ratR.neg ratR.one)) h').trans (q _).symm)))

theorem size {X : Type} {s : (X → Q) → Q} {V M : Nat} {κ ν : Nat → X} {κ' ν' : X → Nat} (h : Nm' s V κ κ') (k : Nm' s M ν ν') : V = M := by
  have a := (h.2.2.2 (fun _ => ratR.one)).symm.trans (k.2.2.2 (fun _ => ratR.one))
  have a' : su V (fun _ => ratR.one) = su M (fun _ => ratR.one) := a
  rw [ScalRat.su_c, ScalRat.su_c] at a'
  refine cN_i V M ?_
  have q : ∀ x : Q, x = ratR.mul x ratR.one := fun x => by lib_ring
  exact (q _).trans (a'.trans (q _).symm)

/-! ## the scalar form -/

section
variable {X : Type} {s : (X → Q) → Q} (hs : Sm s) (U R : Nat → (X → Q) → X → Q) (o : ∀ i, Ob s s (U i) (R i) ratR.one) (n N : Nat) (κ : Nat → X) (κ' : X → Nat) (hN : Nm' s N κ κ')

include hN in
theorem sq_n (f : Nat → Q) : su N (fun i => ratR.mul (f i) (f i)) = s (fun x => ratR.mul (f (κ' x)) (f (κ' x))) :=
  (s_n N κ κ' hN _ _ (fun i hi => by
    show ratR.mul (f (κ' (κ i))) (f (κ' (κ i))) = _
    rw [hN.2.2.1 i hi])).symm

include hs o hN in
theorem ws_e (μ : Q) (f : Nat → Q) : Ws U R n N κ κ' μ f = ratR.add (su n (fun d => s (fun x => ratR.mul (df U d (fun x => f (κ' x)) x) (df U d (fun x => f (κ' x)) x)))) (ratR.mul μ (s (fun x => ratR.mul (f (κ' x)) (f (κ' x))))) := by
  unfold Ws
  rw [lp_e hs U R o n N κ κ' hN f f, sq_n N κ κ' hN f]

include o in
theorem df_ln (d : Nat) : Ln (df U d) := ⟨fun f g h x => by
    unfold df
    rw [(o d).lT.ex f g h x, h x], fun c f g x => by
    show ratR.add (U d (fun x => ratR.add (ratR.mul c (f x)) (g x)) x) (ratR.neg (ratR.add (ratR.mul c (f x)) (g x))) = ratR.add (ratR.mul c (ratR.add (U d f x) (ratR.neg (f x)))) (ratR.add (U d g x) (ratR.neg (g x)))
    rw [(o d).lT.ln c f g x]
    generalize U d f x = x1
    generalize U d g x = x2
    generalize f x = x3
    generalize g x = x4
    lib_ring⟩

include o hN in
theorem df_m (d : Nat) (f : Nat → Q) (i : Nat) : df U d (fun x => f (κ' x)) (κ i) = su N (fun j => ratR.mul (df U d (fun x => bas j (κ' x)) (κ i)) (f j)) := by
  have L := df_ln U R o d
  rw [L.ex _ (fun x => su N (fun j => ratR.mul (f j) (bas j (κ' x)))) (fun x => (kr (κ' x) f N (hN.1 x)).symm) (κ i), t_su L (κ i) f (fun j x => bas j (κ' x)) N]
  exact su_ext N _ _ (fun j _ => ratR.mul_comm _ _)

include hs o hN in
/-- **the pivots of the scalar form exist** -/
theorem ws_ex (μ : Q) (hμ : Pos ratR ratO μ) : ∃ D : PD N, Is N D (Ws U R n N κ κ' μ) := by
  have one : ∀ c, Pos ratR ratO c → Is N (dg c N) (fun f => ratR.mul c (su N (fun q => ratR.mul (f q) (f q)))) := fun c hc => ⟨dg_ok _ hc N, fun f => by rw [dg_s, PivFun.nr_tv]⟩
  have p1 : Pos ratR ratO ratR.one := HomPos.pos_ge _ (ratO.le_refl _)
  have key : ∀ m, ∃ E : PD N, Is N E (fun f => ratR.add (su m (fun d => s (fun x => ratR.mul (df U d (fun x => f (κ' x)) x) (df U d (fun x => f (κ' x)) x)))) (ratR.mul μ (su N (fun q => ratR.mul (f q) (f q))))) := fun m => by
    induction m with
    | zero =>
      refine ⟨dg μ N, (one μ hμ).1, fun f => ((one μ hμ).2 f).trans ?_⟩
      have q : ∀ z : Q, z = ratR.add ratR.zero z := fun z => by lib_ring
      exact q _
    | succ m ih =>
      obtain ⟨E, hE⟩ := ih
      obtain ⟨E', h'⟩ := PivSum.plus N N E _ hE (dg ratR.one N) _ (one _ p1) ratR.one o1 (fun i j => df U m (fun x => bas j (κ' x)) (κ i))
      refine ⟨E', h'.1, fun f => (h'.2 f).trans ?_⟩
      have e : s (fun x => ratR.mul (df U m (fun x => f (κ' x)) x) (df U m (fun x => f (κ' x)) x)) =
          su N (fun i => ratR.mul (su N (fun j => ratR.mul (df U m (fun x => bas j (κ' x)) (κ i)) (f j))) (su N (fun j => ratR.mul (df U m (fun x => bas j (κ' x)) (κ i)) (f j)))) :=
        s_n N κ κ' hN _ _ (fun i _ => TimeNum.qs (df_m U R o N κ κ' hN m f i))
      show ratR.add (ratR.add _ _) (ratR.mul ratR.one (ratR.mul ratR.one (su N (fun i => ratR.mul (su N (fun j => ratR.mul (df U m (fun x => bas j (κ' x)) (κ i)) (f j))) (su N (fun j => ratR.mul (df U m (fun x => bas j (κ' x)) (κ i)) (f j))))))) =
        ratR.add (ratR.add (s (fun x => ratR.mul (df U m (fun x => f (κ' x)) x) (df U m (fun x => f (κ' x)) x))) _) _
      rw [← e]
      generalize s (fun x => ratR.mul (df U m (fun x => f (κ' x)) x) (df U m (fun x => f (κ' x)) x)) = z1
      generalize su m (fun d => s (fun x => ratR.mul (df U d (fun x => f (κ' x)) x) (df U d (fun x => f (κ' x)) x))) = z2
      generalize ratR.mul μ (su N (fun q => ratR.mul (f q) (f q))) = z3
      lib_ring
  obtain ⟨E, hE⟩ := key n
  refine ⟨E, hE.1, fun f => (hE.2 f).trans ?_⟩
  rw [ws_e hs U R o n N κ κ' hN μ f, ← sq_n N κ κ' hN f]
end

/-! ## the box -/

/-- the sites of a slice -/
abbrev Y3 (j : Nat) : Type := Pt j × (Pt j × Pt j)
def t3 (j : Nat) : (Y3 j → Q) → Q := sp (ps j) (sp (ps j) (ps j))

theorem t3_sm (j : Nat) : Sm (t3 j) := sm_p (ps_sm j) (sm_p (ps_sm j) (ps_sm j))

section
variable (i j : Nat) (w1 w2 w3 : Q × Q) (h1 : PowTree.C1 w1) (h2 : PowTree.C1 w2) (h3 : PowTree.C1 w3) (c s : Q) (hc : PowTree.C1 (c, s))

/-- the scalar form of the box as a function of a numbering -/
def Wb (N : Nat) (κ : Nat → Sum (Pt i × Y3 j) (Pt i × Y3 j)) (κ' : Sum (Pt i × Y3 j) (Pt i × Y3 j) → Nat) (μ : Q) : (Nat → Q) → Q := Ws (bU i (c, s) j w1 w2 w3) (bR i (c, s) j w1 w2 w3) 4 N κ κ' μ

include h1 h2 h3 hc in
theorem wb_g (N : Nat) (κ : Nat → Sum (Pt i × Y3 j) (Pt i × Y3 j)) (κ' : Sum (Pt i × Y3 j) (Pt i × Y3 j) → Nat) (hN : Nm' (sd (sp (ps i) (t3 j)) (sp (ps i) (t3 j))) N κ κ') (μ : Q) (f : Nat → Q) :
    Wb i j w1 w2 w3 c s N κ κ' μ f = G (t3 j) i c s (sU j w1 w2 w3) 3 μ (fun k => f (κ' k)) :=
  ws_e (sm_d (sm_p (ps_sm i) (t3_sm j)) (sm_p (ps_sm i) (t3_sm j))) (bU i (c, s) j w1 w2 w3) (bR i (c, s) j w1 w2 w3) (box i j (c, s) w1 w2 w3 hc h1 h2 h3).1.ob 4 N κ κ' hN μ f

include h1 h2 h3 hc in
theorem wb_ex (N : Nat) (κ : Nat → Sum (Pt i × Y3 j) (Pt i × Y3 j)) (κ' : Sum (Pt i × Y3 j) (Pt i × Y3 j) → Nat) (hN : Nm' (sd (sp (ps i) (t3 j)) (sp (ps i) (t3 j))) N κ κ') (μ : Q) (hμ : Pos ratR ratO μ) :
    ∃ D : PD N, Is N D (Wb i j w1 w2 w3 c s N κ κ' μ) :=
  ws_ex (sm_d (sm_p (ps_sm i) (t3_sm j)) (sm_p (ps_sm i) (t3_sm j))) (bU i (c, s) j w1 w2 w3) (bR i (c, s) j w1 w2 w3) (box i j (c, s) w1 w2 w3 hc h1 h2 h3).1.ob 4 N κ κ' hN μ hμ

include h1 h2 h3 hc in
/-- the pivots do not see the numbering -/
theorem wb_f (N : Nat) (κ ν : Nat → Sum (Pt i × Y3 j) (Pt i × Y3 j)) (κ' ν' : Sum (Pt i × Y3 j) (Pt i × Y3 j) → Nat) (hN : Nm' (sd (sp (ps i) (t3 j)) (sp (ps i) (t3 j))) N κ κ')
    (hM : Nm' (sd (sp (ps i) (t3 j)) (sp (ps i) (t3 j))) N ν ν') (μ : Q) (D E : PD N) (hD : Is N D (Wb i j w1 w2 w3 c s N κ κ' μ)) (hE : Is N E (Wb i j w1 w2 w3 c s N ν ν' μ)) : pd N E = pd N D := by
  have hr := sm_p (ps_sm i) (t3_sm j)
  refine DblPiv.free hN hM (G (t3 j) i c s (sU j w1 w2 w3) 3 μ) (fun f g h => ?_) D E ⟨hD.1, fun f => (hD.2 f).trans (wb_g i j w1 w2 w3 h1 h2 h3 c s hc N κ κ' hN μ f)⟩ ⟨hE.1, fun f => (hE.2 f).trans (wb_g i j w1 w2 w3 h1 h2 h3 c s hc N ν ν' hM μ f)⟩
  have a : en (sp (ps i) (t3 j)) (cU i c s (sU j w1 w2 w3)) (3 + 1) f = en (sp (ps i) (t3 j)) (cU i c s (sU j w1 w2 w3)) (3 + 1) g := TimeNum.en_ex hr (bU i (c, s) j w1 w2 w3) (fun d => ((box i j (c, s) w1 w2 w3 hc h1 h2 h3).1.ob d).lT) 4 f g h
  have b : sd (sp (ps i) (t3 j)) (sp (ps i) (t3 j)) (fun k => ratR.mul (f k) (f k)) = sd (sp (ps i) (t3 j)) (sp (ps i) (t3 j)) (fun k => ratR.mul (g k) (g k)) := (sm_d hr hr).ex _ _ (fun k => TimeNum.qs (h k))
  unfold G
  rw [a, b]
end

/-- the numbers of the long box: the first copy, then the second -/
def wL {Y : Type} (i n : Nat) (κ' : Sum (Pt i × Y) (Pt i × Y) → Nat) (z : Sum (Pt (i + 1) × Y) (Pt (i + 1) × Y)) : Nat :=
  Sum.casesOn z (fun p => @Sum.casesOn (Pt i) (Pt i) (fun _ => Nat) p.1 (fun x => κ' (Sum.inl (x, p.2))) (fun x => n + κ' (Sum.inl (x, p.2))))
    (fun p => @Sum.casesOn (Pt i) (Pt i) (fun _ => Nat) p.1 (fun x => κ' (Sum.inr (x, p.2))) (fun x => n + κ' (Sum.inr (x, p.2))))

theorem wL_1 {Y : Type} (i n : Nat) (κ' : Sum (Pt i × Y) (Pt i × Y) → Nat) (k : Sum (Pt i × Y) (Pt i × Y)) : wL i n κ' (lo i k) = κ' k := by
  cases k <;> rfl

theorem wL_2 {Y : Type} (i n : Nat) (κ' : Sum (Pt i × Y) (Pt i × Y) → Nat) (k : Sum (Pt i × Y) (Pt i × Y)) : wL i n κ' (hi i k) = n + κ' k := by
  cases k <;> rfl

theorem cov {Y : Type} (i : Nat) (z : Sum (Pt (i + 1) × Y) (Pt (i + 1) × Y)) : (∃ x, z = lo i x) ∨ ∃ y, z = hi i y := by
  cases z with
  | inl p =>
    obtain ⟨x, y⟩ := p
    cases x with
    | inl x => exact Or.inl ⟨Sum.inl (x, y), rfl⟩
    | inr x => exact Or.inr ⟨Sum.inl (x, y), rfl⟩
  | inr p =>
    obtain ⟨x, y⟩ := p
    cases x with
    | inl x => exact Or.inl ⟨Sum.inr (x, y), rfl⟩
    | inr x => exact Or.inr ⟨Sum.inr (x, y), rfl⟩

theorem c_1 : PowTree.C1 (ratR.one, ratR.zero) := by
  show ratR.add (ratR.mul ratR.one ratR.one) (ratR.mul ratR.zero ratR.zero) = ratR.one
  lib_ring

theorem c_2 : PowTree.C1 (ratR.neg ratR.one, ratR.zero) := by
  show ratR.add (ratR.mul (ratR.neg ratR.one) (ratR.neg ratR.one)) (ratR.mul ratR.zero ratR.zero) = ratR.one
  lib_ring

section
variable (i j : Nat) (w1 w2 w3 : Q × Q) (h1 : PowTree.C1 w1) (h2 : PowTree.C1 w2) (h3 : PowTree.C1 w3) (μ : Q)

include h1 h2 h3 in
/-- **the doubled box is the product of the periodic and the antiperiodic one** -/
theorem halves (N : Nat) (κ : Nat → Sum (Pt i × Y3 j) (Pt i × Y3 j)) (κ' : Sum (Pt i × Y3 j) (Pt i × Y3 j) → Nat) (hN : Nm' (sd (sp (ps i) (t3 j)) (sp (ps i) (t3 j))) N κ κ') (hμ : Pos ratR ratO μ)
    (N2 : Nat) (ν : Nat → Sum (Pt (i + 1) × Y3 j) (Pt (i + 1) × Y3 j)) (ν' : Sum (Pt (i + 1) × Y3 j) (Pt (i + 1) × Y3 j) → Nat) (hM : Nm' (sd (sp (ps (i + 1)) (t3 j)) (sp (ps (i + 1)) (t3 j))) N2 ν ν')
    (DP DA : PD N) (hP : Is N DP (Wb i j w1 w2 w3 ratR.one ratR.zero N κ κ' μ)) (hA : Is N DA (Wb i j w1 w2 w3 (ratR.neg ratR.one) ratR.zero N κ κ' μ))
    (D : PD N2) (hD : Is N2 D (Wb (i + 1) j w1 w2 w3 ratR.one ratR.zero N2 ν ν' μ)) : pd N2 D = ratR.mul (pd N DP) (pd N DA) := by
  have hL := SiteOrd.nm_cat hN hN (lo i) (hi i) (wL i N κ') (wL_1 i N κ') (wL_2 i N κ') (cov i) (two i)
  have e := size hM hL
  subst e
  obtain ⟨DL, hDL⟩ := wb_ex (i + 1) j w1 w2 w3 h1 h2 h3 ratR.one ratR.zero c_1 (N + N) _ _ hL μ hμ
  rw [wb_f (i + 1) j w1 w2 w3 h1 h2 h3 ratR.one ratR.zero c_1 (N + N) _ _ _ _ hL hM μ DL D hDL hD]
  refine DblPiv.split N _ _ _ DP DA DL ⟨hP.1, fun f => (hP.2 f).trans (wb_g i j w1 w2 w3 h1 h2 h3 _ _ c_1 N κ κ' hN μ f)⟩ ⟨hA.1, fun f => (hA.2 f).trans (wb_g i j w1 w2 w3 h1 h2 h3 _ _ c_2 N κ κ' hN μ f)⟩
    ⟨hDL.1, fun f => (hDL.2 f).trans (wb_g (i + 1) j w1 w2 w3 h1 h2 h3 _ _ c_1 (N + N) _ _ hL μ f)⟩ (fun f φ z a b => ?_)
  exact dbl i (fun k => f (wL i N κ' k)) (fun k => φ (κ' k)) (fun k => z (κ' k)) (fun k => (congrArg f (wL_1 i N κ' k)).trans (a _ (hN.1 k))) (fun k => (congrArg f (wL_2 i N κ' k)).trans (b _ (hN.1 k)))
    (t3_sm j) (sU j w1 w2 w3) (fun d => ((slice j w1 w2 w3 h1 h2 h3).1.ob d).lT) 3 μ
end

/-- **the doubled box against the square of the box** -/
theorem twice (i j p g T : Nat) (hH : nj j 1 = (p + 1) * g) (hT : 4 * g + 4 * g ≤ T) (hi : nj i 1 = T + T) (w1 w2 w3 : Q × Q) (h1 : PowTree.C1 w1) (h2 : PowTree.C1 w2) (h3 : PowTree.C1 w3)
    (μ c : Q) (hμ : Pos ratR ratO μ) (c0 : ratO.le ratR.zero c) (hc : ratO.le (GaussLoss.fo ratR) (ratR.mul c (ratR.mul (ratR.mul (cN ratR (T + T)) (cN ratR (T + T))) μ)))
    (N : Nat) (κ : Nat → Sum (Pt i × Y3 (j + 1)) (Pt i × Y3 (j + 1))) (κ' : Sum (Pt i × Y3 (j + 1)) (Pt i × Y3 (j + 1)) → Nat) (hN : Nm' (sd (sp (ps i) (t3 (j + 1))) (sp (ps i) (t3 (j + 1)))) N κ κ')
    (N2 : Nat) (ν : Nat → Sum (Pt (i + 1) × Y3 (j + 1)) (Pt (i + 1) × Y3 (j + 1))) (ν' : Sum (Pt (i + 1) × Y3 (j + 1)) (Pt (i + 1) × Y3 (j + 1)) → Nat)
    (hM : Nm' (sd (sp (ps (i + 1)) (t3 (j + 1))) (sp (ps (i + 1)) (t3 (j + 1)))) N2 ν ν')
    (DW : PD N) (hW : Is N DW (Wb i (j + 1) w1 w2 w3 ratR.one ratR.zero N κ κ' μ)) (D2 : PD N2) (hD2 : Is N2 D2 (Wb (i + 1) (j + 1) w1 w2 w3 ratR.one ratR.zero N2 ν ν' μ)) :
    ratO.le (ratR.mul (ratR.mul (ModeRat.k1 p) (ModeRat.k1 p)) (pd N2 D2))
      (ratR.mul (ratR.mul (GaussLoss.fo ratR) (ratR.mul (ratR.mul (ModeRat.k2 p) (ratR.add ratR.one c)) (ratR.mul (ModeRat.k2 p) (ratR.add ratR.one c)))) (ratR.mul (pd N DW) (pd N DW))) := by
  obtain ⟨M, τ, τ', e, hτ, a0, a1, a2⟩ := TimeNum.ring_t i
  have n1 := NumSys.nu_p (NumSys.nu_p (NumSys.nu_ps (j + 1)) (j + 1)) (j + 1)
  obtain ⟨V, hV, κs, κs', hS⟩ : ∃ V, V = nj (j + 1) (nj (j + 1) (nj (j + 1) 1)) + nj (j + 1) (nj (j + 1) (nj (j + 1) 1)) ∧ ∃ (κs : Nat → Sum (Y3 (j + 1)) (Y3 (j + 1))) (κs' : Sum (Y3 (j + 1)) (Y3 (j + 1)) → Nat), Nm' (sd (t3 (j + 1)) (t3 (j + 1))) V κs κs' := ⟨_, rfl, NumSys.nu_d n1 n1⟩
  have ht := t3_sm (j + 1)
  obtain ⟨K, hK⟩ := TimeNum.num ht i M V τ τ' κs κs' hτ hS
  have eN := size hN hK
  subst eN
  obtain ⟨DP, hP⟩ := wb_ex i (j + 1) w1 w2 w3 h1 h2 h3 ratR.one ratR.zero c_1 _ K _ hK μ hμ
  obtain ⟨DA, hA⟩ := wb_ex i (j + 1) w1 w2 w3 h1 h2 h3 (ratR.neg ratR.one) ratR.zero c_2 _ K _ hK μ hμ
  rw [halves i (j + 1) w1 w2 w3 h1 h2 h3 μ _ K _ hK hμ N2 ν ν' hM DP DA hP hA D2 hD2, wb_f i (j + 1) w1 w2 w3 h1 h2 h3 ratR.one ratR.zero c_1 _ K κ _ κ' hK hN μ DP DW hP hW]
  have sl := slice (j + 1) w1 w2 w3 h1 h2 h3
  have hAm : ∀ f, ScalRat.Am j w1 w2 w3 μ V κs' f = ratR.add (en (t3 (j + 1)) (sU (j + 1) w1 w2 w3) 3 (fun x => f (κs' x))) (ratR.mul μ (su V (fun y => ratR.mul (f y) (f y)))) := fun f =>
    congrArg (fun z => ratR.add z (ratR.mul μ (su V (fun y => ratR.mul (f y) (f y))))) (sl.2 (fun x => f (κs' x))).symm
  have r := ScalRat.ratio j p g T M hH hT (e.trans hi) w1 w2 w3 h1 h2 h3 μ c hμ c0 hc V κs κs' hV hS DP DA
    ⟨hP.1, fun f => (hP.2 f).trans ((wb_g i (j + 1) w1 w2 w3 h1 h2 h3 _ _ c_1 _ K _ hK μ f).trans
      (TimeNum.form ht i M V τ τ' κs κs' hτ hS a0 a1 a2 (sU (j + 1) w1 w2 w3) (fun d => (sl.1.ob d).lT) 3 μ ratR.one _ hAm f (BoxPiv.pf V M f) (fun t h => BoxPiv.pf_t V M f t h) (fun y => by
        rw [BoxPiv.pf_e]
        exact (ratR.one_mul _).symm)))⟩
    ⟨hA.1, fun f => (hA.2 f).trans ((wb_g i (j + 1) w1 w2 w3 h1 h2 h3 _ _ c_2 _ K _ hK μ f).trans
      (TimeNum.form ht i M V τ τ' κs κs' hτ hS a0 a1 a2 (sU (j + 1) w1 w2 w3) (fun d => (sl.1.ob d).lT) 3 μ (ratR.neg ratR.one) _ hAm f (BoxPiv.af V M f) (fun t h => BoxPiv.af_t V M f t h) (fun y => by
        rw [BoxPiv.af_e]
        show ratR.neg (f (V * 0 + y)) = _
        generalize f (V * 0 + y) = z
        lib_ring)))⟩
  have q := ratO.mul_nonneg _ _ (GaugeLow.pd_pos _ DP hP.1).1 (to_sub ratR ratO _ _ r)
  refine of_cert ratR ratO _ _ _ q ?_
  generalize pd (V * (M + 1)) DP = x1
  generalize pd (V * (M + 1)) DA = x2
  generalize ModeRat.k1 p = x3
  generalize ModeRat.k2 p = x4
  generalize GaussLoss.fo ratR = x5
  lib_ring

end ScalDbl
#print axioms ScalDbl.cN_i
#print axioms ScalDbl.size
#print axioms ScalDbl.sq_n
#print axioms ScalDbl.ws_e
#print axioms ScalDbl.df_ln
#print axioms ScalDbl.df_m
#print axioms ScalDbl.ws_ex
#print axioms ScalDbl.t3_sm
#print axioms ScalDbl.wb_g
#print axioms ScalDbl.wb_ex
#print axioms ScalDbl.wb_f
#print axioms ScalDbl.wL_1
#print axioms ScalDbl.wL_2
#print axioms ScalDbl.cov
#print axioms ScalDbl.c_1
#print axioms ScalDbl.c_2
#print axioms ScalDbl.halves
#print axioms ScalDbl.twice
