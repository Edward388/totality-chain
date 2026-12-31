/-
  ym/FixMean — T45, CL1-b3 (Band0, region of BandP, step 47m-15dm): **the mean over the links with the links of a tree fixed to 1 is the mean over all links**, for the weight of the box.
  The links of the tree have any values t and the free links the values y.  The gauge transformation G with G(root) = 1 and G(k+1) = G(parent) t_k makes the links of the tree 1 and
  multiplies the free links from both sides by factors which depend on t only.  The action does not see it and the mean over y does not see the factors.
    ad_g     **the action of the box does not change under a gauge transformation**
    gs       the transformation, by recursion along the tree
    key      the action at (t, y) is that of ym/GridCfg at L(t) y R(t)
    bi       a mean which is invariant up to a degree does not change under y ↦ L y R
    fix      **for every t the mean over y of the weight at (t, y) is that of ym/GridCfg**
    full     the same for the mean over t and y
  BandP, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.GridCfg
import ym.ChiConv
import ym.GaugeAct
import ym.TreeWt

namespace FixMean

open YMChain QBinom UVRec TwistGap SheetSum
open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open HalfOb TreeAll
open AxOne hiding ex
open FreeLnk
open GaussSum (sm)
open CubeMono (I I_cg)
open PolyInv (Ri Li)
open SliceGp (Un Cf unG cfG vl vl_un vl_mu)
open LinkInv (Pd PN wn ln)
open CurlMove (plq)
open SU2Char (cN)
open ExpGain (ex)
open BoxTurn (Ad df1 sm_cm d6 ad_cg)
open BoxPlq (PL D6 lb q1 sm_PL)
open BoxAt (nB u1)
open GridCfg (yc nu ty ty_1 ty_2 d4 d4_l mk yc_mk fw fw_pn de)
open GaugeAct (ul ul_vl)

/-! ## the action and the gauge -/

theorem qcc (a : H4 Q) : qc ratR (qc ratR a) = a := by
  cases a with | mk a0 a =>
  cases a
  apply h4_ext <;> (dsimp only [qc, ng]; try lib_ring)

theorem jn (p a q b r : H4 Q) (hq : TwistGap.qn ratR q = ratR.one) :
    qm ratR (qm ratR (qm ratR p a) (qc ratR q)) (qm ratR (qm ratR q b) (qc ratR r)) = qm ratR (qm ratR p (qm ratR a b)) (qc ratR r) := by
  rw [RectStokes.qm_assoc ratR (qm ratR p a) (qc ratR q), ← RectStokes.qm_assoc ratR (qc ratR q) (qm ratR q b), ← RectStokes.qm_assoc ratR (qc ratR q) q b, RectStokes.inv_l ratR q hq, RectStokes.one_qm,
    ← RectStokes.qm_assoc ratR (qm ratR p a) b (qc ratR r), RectStokes.qm_assoc ratR p a b]

theorem iv (p a q : H4 Q) : qc ratR (qm ratR (qm ratR p a) (qc ratR q)) = qm ratR (qm ratR q (qc ratR a)) (qc ratR p) := by
  rw [RectStokes.qc_qm, RectStokes.qc_qm, qcc, ← RectStokes.qm_assoc]

theorem re (p P : H4 Q) (hp : TwistGap.qn ratR p = ratR.one) : (qm ratR (qm ratR p P) (qc ratR p)).w = P.w := by
  have e : (qm ratR (qm ratR p P) (qc ratR p)).w = ratR.mul (TwistGap.qn ratR p) P.w := by
    cases p with | mk a0 v =>
    cases v
    cases P with | mk b0 u =>
    cases u
    dsimp only [qm, qc, TwistGap.qn, TwistGap.nr, TwistGap.dot, TwistGap.cr, TwistGap.sc, TwistGap.ad, TwistGap.ng]
    lib_ring
  rw [e, hp, ratR.one_mul]

section
variable {i j : Nat}

/-- **the action does not see the gauge** -/
theorem ad_g (g : Bx i j → H4 Q) (u : ∀ z, TwistGap.qn ratR (g z) = ratR.one) (L : Nat × Bx i j → H4 Q) :
    Ad i j (fun l => qm ratR (qm ratR (g l.2) (L l)) (qc ratR (g (nB i j l.1 l.2)))) = Ad i j L := by
  unfold Ad
  rw [sm_PL, sm_PL]
  refine sm_cm _ _ D6 (fun d _ => sm_cm _ _ _ (fun z _ => ?_))
  have cm : nB i j d.2 (nB i j d.1 z) = nB i j d.1 (nB i j d.2 z) := (BoxAt.flat i u1 j u1 u1 u1 d.2 d.1 z).1
  have w : (plq ratR (fun l : Nat × Bx i j => qm ratR (qm ratR (g l.2) (L l)) (qc ratR (g (nB i j l.1 l.2)))) (q1 (nB i j) d z)).w = (plq ratR L (q1 (nB i j) d z)).w := by
    unfold plq q1
    dsimp only
    rw [cm, jn _ _ _ _ _ (u _), iv, jn _ _ _ _ _ (u _), iv, jn _ _ _ _ _ (u _), re _ _ (u z)]
  show df1 _ _ = df1 _ _
  unfold df1
  rw [w]
end

/-! ## the gauge transformation of the tree -/

def pk (n i : Nat) (a b : Un ratR) : Decidable (i = n) → Un ratR
  | isTrue _ => a
  | isFalse _ => b

/-- G(0) = 1, G(k+1) = G(p k) t_k -/
def gs (t : Nat → Un ratR) (p : Nat → Nat) : Nat → Nat → Un ratR
  | 0, _ => (unG ratR).on
  | n + 1, i => pk (n + 1) i ((unG ratR).mu (gs t p n (p n)) (t n)) (gs t p n i) (Nat.decEq i (n + 1))

theorem gs_t (t : Nat → Un ratR) (p : Nat → Nat) (n : Nat) : gs t p (n + 1) (n + 1) = (unG ratR).mu (gs t p n (p n)) (t n) := by
  show pk (n + 1) (n + 1) _ _ (Nat.decEq (n + 1) (n + 1)) = _
  cases Nat.decEq (n + 1) (n + 1) with
  | isTrue _ => rfl
  | isFalse h => exact absurd rfl h
theorem gs_l (t : Nat → Un ratR) (p : Nat → Nat) (n i : Nat) (h : i ≤ n) : gs t p (n + 1) i = gs t p n i := by
  show pk (n + 1) i _ _ (Nat.decEq i (n + 1)) = _
  cases Nat.decEq i (n + 1) with
  | isTrue e => exact absurd (e ▸ h : n + 1 ≤ n) (Nat.not_succ_le_self n)
  | isFalse _ => rfl
theorem gs_s (t : Nat → Un ratR) (p : Nat → Nat) (m i : Nat) (hi : i ≤ m) (n : Nat) (h : m ≤ n) : gs t p n i = gs t p m i := by
  induction h with
  | refl => rfl
  | step k ih => exact (gs_l t p _ i (Nat.le_trans hi k)).trans ih

/-- **the step along the tree** -/
theorem gs_k (t : Nat → Un ratR) (p : Nat → Nat) (v k : Nat) (hk : k < v) (hp : p k ≤ k) : gs t p v (k + 1) = (unG ratR).mu (gs t p v (p k)) (t k) := by
  rw [gs_s t p (k + 1) (k + 1) (Nat.le_refl _) v hk, gs_t, gs_s t p k (p k) hp v (Nat.le_of_lt hk)]

/-- the links f below v, g after them -/
def se : Nat → (Nat → H4 Q) → (Nat → H4 Q) → Nat → H4 Q
  | 0, _, g, m => g m
  | _ + 1, f, _, 0 => f 0
  | v + 1, f, g, m + 1 => se v (fun k => f (k + 1)) g m
theorem se_1 : ∀ v f g m, m < v → se v f g m = f m
  | 0, _, _, m, h => absurd h (Nat.not_lt_zero m)
  | _ + 1, _, _, 0, _ => rfl
  | v + 1, f, g, m + 1, h => se_1 v (fun k => f (k + 1)) g m (Nat.lt_of_succ_lt_succ h)
theorem se_2 (g : Nat → H4 Q) (m : Nat) : ∀ v f, se v f g (v + m) = g m
  | 0, _ => congrArg g (Nat.zero_add m)
  | v + 1, f => by
    rw [Nat.succ_add]
    exact se_2 g m v (fun k => f (k + 1))

section
variable {i j : Nat} {T : Trs i j} (S : Sg T)

/-- the links of the box with the links t on the tree and y off it -/
def yt (t : Nat → Un ratR) (y : Cf ratR S.b) (l : Nat × Bx i j) : H4 Q := d4 (se T.v (fun m => (t m).1) (fun m => vl ratR S.b y m) (nu S l)) l.1

/-- the gauge transformation at a site -/
def gz (T : Trs i j) (t : Nat → Un ratR) (z : Bx i j) : Un ratR := gs t (fun k => (T.g k).2) T.v (T.κ' z)

/-- the factors of the free links -/
def lf (t : Nat → Un ratR) : Cf ratR S.b := mk S.b (fun m => gz T t (T.κ (S.t2 (T.v + m))))
def rf (t : Nat → Un ratR) : Cf ratR S.b := mk S.b (fun m => (unG ratR).iv (gz T t (nB i j (S.t1 (T.v + m)) (T.κ (S.t2 (T.v + m))))))

/-- **the action with any links on the tree** -/
theorem key (t : Nat → Un ratR) (y : Cf ratR S.b) : Ad i j (yt S t y) = Ad i j (yc S ((cfG ratR S.b).mu ((cfG ratR S.b).mu (lf S t) y) (rf S t))) := by
  rw [← ad_g (fun z => (gz T t z).1) (fun z => (gz T t z).2) (yt S t y)]
  refine ad_cg i j _ _ (fun d z hd => ?_)
  have N := N1 T
  have lt := S.hb.lt d _ hd (N.1 z)
  obtain ⟨e1, e2⟩ := S.hb.val d _ hd (N.1 z)
  have a1 : yt S t y (d, z) = se T.v (fun m => (t m).1) (fun m => vl ratR S.b y m) (S.σ ((1 + T.v) * d + T.κ' z)) := d4_l _ d hd
  have a2 : ∀ y' : Cf ratR S.b, yc S y' (d, z) = ty (fun m => vl ratR S.b y' m) T.v (S.σ ((1 + T.v) * d + T.κ' z)) := fun y' => d4_l _ d hd
  show qm ratR (qm ratR (gz T t z).1 (yt S t y (d, z))) (qc ratR (gz T t (nB i j d z)).1) = _
  rw [a1, a2]
  cases Nat.lt_or_ge (S.σ ((1 + T.v) * d + T.κ' z)) T.v with
  | inl q =>
    rw [se_1 _ _ _ _ q, ty_1 _ _ _ q]
    generalize S.σ ((1 + T.v) * d + T.κ' z) = l at q e1 e2
    obtain ⟨f1, f2⟩ := S.ht l q
    obtain ⟨_, g2, g3, _⟩ := T.hg l q
    have h1 : (T.g l).1 = d := f1.symm.trans e1
    have h2 : (T.g l).2 = T.κ' z := f2.symm.trans e2
    rw [h1, h2, N.2.1 z] at g3
    have l1 : l + 1 < 1 + T.v := by
      rw [Nat.add_comm 1 T.v]
      exact Nat.succ_lt_succ q
    have G : gz T t (nB i j d z) = (unG ratR).mu (gz T t z) (t l) := by
      unfold gz
      rw [g3, N.2.2.1 _ l1, gs_k t (fun k => (T.g k).2) T.v l q (Nat.le_of_lt_succ g2), h2]
    rw [G]
    exact RectStokes.inv_r ratR _ ((unG ratR).mu (gz T t z) (t l)).2
  | inr q =>
    generalize S.σ ((1 + T.v) * d + T.κ' z) = l at q e1 e2 lt
    have e : T.v + (l - T.v) = l := LibNatSub.add_sub_of_le q
    generalize l - T.v = k at e
    subst e
    have hk : k < S.b := Nat.lt_of_add_lt_add_left lt
    rw [se_2, ty_2, vl_mu, vl_mu]
    have b1 : vl ratR S.b (lf S t) k = (gz T t z).1 := by
      refine (yc_mk S.b _ k hk).trans ?_
      rw [e2, N.2.1 z]
    have b2 : vl ratR S.b (rf S t) k = qc ratR (gz T t (nB i j d z)).1 := by
      refine (yc_mk S.b _ k hk).trans ?_
      rw [e1, e2, N.2.1 z]
      rfl
    rw [b1, b2]

/-! ## the mean -/

section
variable (w : Un ratR → Q) (l : List (Un ratR)) (D : Nat) (hq : ∀ f, Pd D f → Ri ratR (unG ratR) w l f ∧ Li ratR (unG ratR) w l f)

include hq in
theorem b1 (f : Un ratR → Q) (h : Pd D f) (g k : Un ratR) : I ratR w l (fun x => f ((unG ratR).mu ((unG ratR).mu g x) k)) = I ratR w l f :=
  ((hq (fun x => f ((unG ratR).mu x k)) (ChiConv.pd_r D k f h)).2 g).trans ((hq f h).1 k)

include hq in
/-- **factors from both sides** -/
theorem bi : ∀ (n : Nat) (F : Cf ratR n → Q), PN D n F → ∀ g k : Cf ratR n, I ratR (wn w n) (ln l n) (fun x => F ((cfG ratR n).mu ((cfG ratR n).mu g x) k)) = I ratR (wn w n) (ln l n) F
  | 0, _, _, _, _ => rfl
  | n + 1, F, hF, g, k => by
    have s : Pd D (fun x => I ratR (wn w n) (ln l n) (fun y => F (x, y))) := LinkInv.pd_sm D (wn w n) (fun x y => F (x, y)) hF.1 (ln l n)
    show I ratR (PushProd.ww ratR w (wn w n)) (PushProd.px (ln l n) l) (fun z => F ((unG ratR).mu ((unG ratR).mu g.1 z.1) k.1, (cfG ratR n).mu ((cfG ratR n).mu g.2 z.2) k.2)) = I ratR (PushProd.ww ratR w (wn w n)) (PushProd.px (ln l n) l) F
    refine (PushProd.I_pr ratR w l (wn w n) (ln l n) (fun z : Un ratR × Cf ratR n => F ((unG ratR).mu ((unG ratR).mu g.1 z.1) k.1, (cfG ratR n).mu ((cfG ratR n).mu g.2 z.2) k.2))).trans (Eq.trans ?_ (PushProd.I_pr ratR w l (wn w n) (ln l n) F).symm)
    refine Eq.trans ?_ (b1 w l D hq _ s g.1 k.1)
    exact I_cg ratR w l _ _ (fun x => bi n (fun y => F ((unG ratR).mu ((unG ratR).mu g.1 x) k.1, y)) (hF.2 _) g.2 k.2)

variable (N : Nat) (lm K' : Q)

include hq in
/-- **the links of the tree can be 1** -/
theorem fix (hD : de 4 (N + 1) ≤ D) (t : Nat → Un ratR) :
    I ratR (wn w S.b) (ln l S.b) (fun y => ex N (ratR.add K' (ratR.neg (ratR.mul lm (Ad i j (yt S t y)))))) = I ratR (wn w S.b) (ln l S.b) (fw S N lm K') := by
  refine Eq.trans (I_cg ratR _ _ _ (fun y => fw S N lm K' ((cfG ratR S.b).mu ((cfG ratR S.b).mu (lf S t) y) (rf S t))) (fun y => ?_)) (bi w l D hq S.b _ (PolyMap.pn_le _ D hD _ _ (fw_pn S N lm K')) _ _)
  show _ = ex N (ratR.add K' (ratR.neg (ratR.mul lm (Ad i j (yc S ((cfG ratR S.b).mu ((cfG ratR S.b).mu (lf S t) y) (rf S t)))))))
  rw [← key S t y]

include hq in
/-- **the mean over all links** -/
theorem full (hD : de 4 (N + 1) ≤ D) (w1 : sm ratR w l = ratR.one) :
    I ratR (wn w T.v) (ln l T.v) (fun x => I ratR (wn w S.b) (ln l S.b) (fun y => ex N (ratR.add K' (ratR.neg (ratR.mul lm (Ad i j (yt S (ul T.v x) y))))))) = I ratR (wn w S.b) (ln l S.b) (fw S N lm K') := by
  refine Eq.trans (I_cg ratR _ _ _ (fun _ => I ratR (wn w S.b) (ln l S.b) (fw S N lm K')) (fun x => fix S w l D hq N lm K' hD (ul T.v x))) ?_
  exact TreeWt.cs1 (wn w T.v) (ln l T.v) (LinkInv.wn_one w l w1 T.v) _
end
end

end FixMean
#print axioms FixMean.qcc
#print axioms FixMean.jn
#print axioms FixMean.iv
#print axioms FixMean.re
#print axioms FixMean.ad_g
#print axioms FixMean.gs_t
#print axioms FixMean.gs_l
#print axioms FixMean.gs_s
#print axioms FixMean.gs_k
#print axioms FixMean.se_1
#print axioms FixMean.se_2
#print axioms FixMean.key
#print axioms FixMean.b1
#print axioms FixMean.bi
#print axioms FixMean.fix
#print axioms FixMean.full
