/-
  ym/PathSize — T45, CL1-b3 (Band0, region of BandP, step 47m-12a): the coordinates of a classical path of the lattice stay small, without any gap.
  The convexity of ym/LastAve bounds the form of every point of the path, with the best time links, by the form at the first point.  The size of the coordinates
  follows along the tree.
    tree     the time links from the covariant time curls and the tree links: |h_v| ≤ m (τ + ρ)
    rest     the other links: |y_l| ≤ τ + 2 m (τ + ρ)
    dec      the form with the best time links does not increase along the path
    stepq    **the form of every step of the path is at most three times the form at the first point**
    size     **with A(δ, δ) ≤ a σ² and ≤ n σ² every link of every point of the path is ≤ (4 m + 1) σ, and the time links are bounded by a polynomial in m times σ**
  m is the number of the vertices without the root.  This is the hypothesis Sh of ym/StpBox.  Lean 4 core only, no axioms.
-/
import ym.BoxCls

namespace PathSize

open YMChain QBinom UVRec TwistGap SheetSum RectStokes PathShift PlaqMove FlatStep CurlMove
open GaussSum (sm)
open FixBase (lq z0)
open StepForm (Ix cfg tq px py)
open TreeWt (Lf)
open StepZero (Tc tc_eq cj_z qc_z qa_z)
open SU2Char (cN)

section
variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem sm_ge {A : Type} (f : A → R) (f0 : ∀ a, O.le K.zero (f a)) : ∀ (L : List A) a, a ∈ L → O.le (f a) (sm K f L)
  | [], _, h => nomatch h
  | b :: L, a, h => by
    have s := GaussSum.sm_nn K O f L (fun x _ => f0 x)
    show O.le (f a) (K.add (f b) (sm K f L))
    cases h with
    | head => exact of_cert K O _ _ _ s (by lib_ring)
    | tail _ h => exact O.le_trans _ _ _ (sm_ge f f0 L a h) (of_cert K O _ _ _ (f0 b) (by lib_ring))

theorem mu_le (a x y : R) (a0 : O.le K.zero a) (h : O.le x y) : O.le (K.mul a x) (K.mul a y) :=
  of_cert K O _ _ _ (O.mul_nonneg _ _ a0 (to_sub K O _ _ h)) (by lib_ring)
theorem fac_le (a i x y : R) (i0 : O.le K.zero i) (h : K.mul i a = K.one) (s : O.le (K.mul a x) (K.mul a y)) : O.le x y := by
  refine of_cert K O _ _ _ (O.mul_nonneg _ _ i0 (to_sub K O _ _ s)) ?_
  refine Eq.trans (b := K.mul (K.mul i a) (K.add y (K.neg x))) ?_ (by lib_ring)
  rw [h, K.one_mul]

theorem nb_e (x y : H4 R) (c : R) (e : qn K x = qn K y) (h : Nb K O y c) : Nb K O x c := ⟨h.1, by
  rw [e]
  exact h.2⟩
theorem nb_z (c : R) (c0 : O.le K.zero c) : Nb K O (z0 K) c := ⟨c0, by
  have e : qn K (z0 K) = K.zero := by
    dsimp only [qn, nr, dot, z0]
    lib_ring
  rw [e]
  exact O.mul_nonneg _ _ c0 c0⟩
theorem cjn (a q : H4 R) (u : qn K a = K.one) : qn K (cj K a q) = qn K q := by
  unfold cj
  rw [qn_mul, qn_mul, qn_qc, u]
  lib_ring

theorem pk1 (a b c : H4 R) : a = qa K (qa K (qa K (qa K a b) c) (qg K b)) (qg K c) := by
  cases a with | mk a0 v =>
  cases v
  cases b with | mk b0 v =>
  cases v
  cases c with | mk c0 v =>
  cases v
  apply h4_ext <;> (dsimp only [qa, qg, ad, ng]; lib_ring)
theorem pk2 (a b c : H4 R) : b = qa K (qa K (qa K (qa K a b) c) (qg K a)) (qg K c) := by
  cases a with | mk a0 v =>
  cases v
  cases b with | mk b0 v =>
  cases v
  cases c with | mk c0 v =>
  cases v
  apply h4_ext <;> (dsimp only [qa, qg, ad, ng]; lib_ring)
theorem pk3 (a b c : H4 R) : c = qa K (qa K (qa K (qa K a b) c) (qg K a)) (qg K b) := by
  cases a with | mk a0 v =>
  cases v
  cases b with | mk b0 v =>
  cases v
  cases c with | mk c0 v =>
  cases v
  apply h4_ext <;> (dsimp only [qa, qg, ad, ng]; lib_ring)

/-! ## along the tree -/

section
variable (rt : Rt K O) (B : Ix → H4 R) (uB : ∀ i, qn K (B i) = K.one) (h y : Nat → H4 R) (s t : Nat → Nat)

include rt uB in
theorem three (l : Nat) (τ ρ κ : R) (e : Nb K O (Tc K B h y s t l) τ) :
    (Nb K O (y l) ρ → Nb K O (h (s l)) κ → Nb K O (h (t l)) (K.add (K.add τ ρ) κ)) ∧ (Nb K O (y l) ρ → Nb K O (h (t l)) κ → Nb K O (h (s l)) (K.add (K.add τ ρ) κ)) ∧
      (Nb K O (h (t l)) κ → Nb K O (h (s l)) κ → Nb K O (y l) (K.add (K.add τ κ) κ)) := by
  have u2 := un_mul K _ _ (uB (Sum.inr (Sum.inl l))) (uB (Sum.inl (t l)))
  have u3 := un_mul K _ _ u2 (show qn K (qc K (B (Sum.inr (Sum.inr l)))) = K.one by rw [qn_qc]; exact uB _)
  rw [tc_eq] at e
  have n1 := cjn K _ (h (t l)) u2
  have n2 := (cjn K _ (qc K (y l)) u2).trans (qn_qc K _)
  have n3 := (cjn K _ (qc K (h (s l))) u3).trans (qn_qc K _)
  generalize cj K (qm K (B (Sum.inr (Sum.inl l))) (B (Sum.inl (t l)))) (h (t l)) = p1 at e n1
  generalize cj K (qm K (B (Sum.inr (Sum.inl l))) (B (Sum.inl (t l)))) (qc K (y l)) = p2 at e n2
  generalize cj K (qm K (qm K (B (Sum.inr (Sum.inl l))) (B (Sum.inl (t l)))) (qc K (B (Sum.inr (Sum.inr l))))) (qc K (h (s l))) = p3 at e n3
  refine ⟨fun a b => nb_e K O _ _ _ n1.symm ?_, fun a b => nb_e K O _ _ _ n3.symm ?_, fun a b => nb_e K O _ _ _ n2.symm ?_⟩
  · have r := nb_add K O rt _ _ _ _ (nb_add K O rt _ _ _ _ e (BaseNear.nb_qg K O _ _ (nb_e K O _ _ _ n2 a))) (BaseNear.nb_qg K O _ _ (nb_e K O _ _ _ n3 b))
    rw [← pk1] at r
    exact r
  · have r := nb_add K O rt _ _ _ _ (nb_add K O rt _ _ _ _ e (BaseNear.nb_qg K O _ _ (nb_e K O _ _ _ n1 b))) (BaseNear.nb_qg K O _ _ (nb_e K O _ _ _ n2 a))
    rw [← pk3] at r
    refine Eq.mp (congrArg (Nb K O p3) ?_) r
    lib_ring
  · have r := nb_add K O rt _ _ _ _ (nb_add K O rt _ _ _ _ e (BaseNear.nb_qg K O _ _ (nb_e K O _ _ _ n1 a))) (BaseNear.nb_qg K O _ _ (nb_e K O _ _ _ n3 b))
    rw [← pk2] at r
    exact r

variable (m : Nat) (hr : h m = z0 K) (H : ∀ i, i < m → Lf (s i) (t i) i ∧ s i ≤ m ∧ t i ≤ m) (τ ρ : R) (τ0 : O.le K.zero τ) (ρ0 : O.le K.zero ρ)
  (hy : ∀ i, i < m → Nb K O (y i) ρ) (e : ∀ i, i < m → Nb K O (Tc K B h y s t i) τ)

include rt uB hr H τ0 ρ0 hy e in
/-- **the time links along the tree** -/
theorem tree : ∀ j v, v + j = m → ∀ w, v ≤ w → w ≤ m → Nb K O (h w) (K.mul (cN K j) (K.add τ ρ))
  | 0, v, q, w, a, b => by
    have q' : v = m := q
    rw [q'] at a
    rw [Nat.le_antisymm b a, hr]
    refine nb_z K O _ (R2aAbs.leq K O _ _ ?_)
    show K.zero = K.mul K.zero (K.add τ ρ)
    lib_ring
  | j + 1, v, q, w, a, b => by
    have i := tree j (v + 1) ((show v + 1 + j = v + (j + 1) by lib_nat).trans q)
    have tr0 := nn_add K O _ _ τ0 ρ0
    have ee : K.mul (cN K (j + 1)) (K.add τ ρ) = K.add (K.add τ ρ) (K.mul (cN K j) (K.add τ ρ)) := by
      show K.mul (K.add K.one (cN K j)) (K.add τ ρ) = _
      lib_ring
    rw [ee]
    cases Nat.lt_or_ge v w with
    | inl g => exact nb_mono K O _ _ _ (i w g b) (of_cert K O _ _ _ tr0 (by lib_ring))
    | inr g =>
      rw [Nat.le_antisymm g a]
      have vm : v < m := by
        rw [← q]
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_self v) (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le j)) v)
      obtain ⟨f, sm', tm⟩ := H v vm
      have al := three K O rt B uB h y s t v τ ρ (K.mul (cN K j) (K.add τ ρ)) (e v vm)
      cases f with
      | inl f =>
        have r := al.2.1 (hy v vm) (i _ f.2 tm)
        rw [f.1] at r
        exact r
      | inr f =>
        have r := al.1 (hy v vm) (i _ f.2 sm')
        rw [f.1] at r
        exact r
end
end

/-! ## the form along the path -/

section
open FormSwap (tw)
open ClassPath (Lb)
open GenSwap (Bl E3 q)
open LastAve (aa dd)
variable {R : Type} {K : DetChain.CRing R} (O : ORing K) {X : Type} {ad : X → X → X} {ng : X → X} {sc : R → X → X} {ze : X}
  {A C D : X → X → R} (bA : Lb K ad ng sc ze A) (bD : Lb K ad ng sc ze D) (bC : Bl K ad ng sc ze C) (q0 : ∀ x y, O.le K.zero (q K A C D x y))
  (Hs : X → Prop) (zA : ∀ η, Hs η → ∀ v, A η v = K.zero) (zC : ∀ η, Hs η → ∀ v, C η v = K.zero)
  (J1 J2 : X → X) (s1 : ∀ u, Hs (J1 u)) (s2 : ∀ u, Hs (J2 u)) (o1 : ∀ u η, Hs η → K.add (D (J1 u) η) (C u η) = K.zero) (o2 : ∀ u η, Hs η → D (ad u (J2 u)) η = K.zero)
  (tr : ∀ u, aa K A D J1 u = dd ad D J2 u) (D0 : ∀ u, O.le K.zero (D u u))

include bA bD bC q0 in
theorem a_nn (u : X) : O.le K.zero (A u u) := by
  have e := q0 u ze
  unfold q tw at e
  rw [bC.zr, bD.zr] at e
  exact O.le_trans _ _ _ e (R2aAbs.leq K O _ _ (by lib_ring))

include bA bD bC zA zC s1 s2 o1 o2 in
/-- the step when the time links are the best ones -/
theorem qe (x z : X) (e : ∀ η, Hs η → K.add (D z η) (C x η) = K.zero) : q K A C D x z = K.add (K.add (aa K A D J1 x) (tw K (C x (ad z (J2 z))))) (dd ad D J2 z) := by
  have a := LastAve.mix bA bD bC Hs zA zC J1 J2 s1 s2 o1 o2 x z e
  have b := e (J2 z) (s2 z)
  have c := o2 z (J2 z) (s2 z)
  have d : dd ad D J2 z = K.add (D z z) (D z (J2 z)) := by
    unfold dd
    rw [bD.bi.ar (ad z (J2 z)) z (J2 z), c, bD.bi.al, bD.bi.sy (J2 z) z]
    lib_ring
  rw [d]
  rw [bC.ar] at a ⊢
  unfold q tw
  generalize aa K A D J1 x = a0 at a ⊢
  generalize C x (J2 z) = c2 at a b ⊢
  generalize C x z = c1 at a ⊢
  generalize D z (J2 z) = d2 at b ⊢
  generalize D z z = d1
  generalize A x x = a1 at a ⊢
  have e1 : c2 = K.neg d2 := by
    refine Eq.trans (b := K.add (K.add d2 c2) (K.neg d2)) (by lib_ring) ?_
    rw [b]
    lib_ring
  have e2 : a1 = K.add (K.add a0 (K.add c1 c2)) (K.neg c1) := by
    rw [← a]
    lib_ring
  rw [e2, e1]
  lib_ring

variable (n : Nat) (h : Nat → X) (E : ∀ t s, t + s + 1 = n → E3 K A C D (h t) (h (t + 1)) (h (t + 2))) (hT : h (n + 1) = ze)

include bA bD bC q0 zA zC s1 s2 o1 o2 tr E hT in
/-- **the form does not increase** -/
theorem dec : ∀ t s, t + s = n → O.le (aa K A D J1 (h t)) (aa K A D J1 (h 0))
  | 0, _, _ => O.le_refl _
  | t + 1, s, e => by
    have c := LastAve.down K O (fun t => aa K A D J1 (h t)) (tw K (A (h n) (h n))) n
      (fun t s e => LastAve.conv O bA bD bC q0 Hs zA zC J1 J2 s1 s2 o1 o2 tr (h t) (h (t + 1)) (h (t + 2)) (h (t + 3)) (E t (s + 1) e) (E (t + 1) s ((show t + 1 + s + 1 = t + s + 2 by lib_nat).trans e)))
      (fun t e => by
        have f := E t 0 e
        have z : h (t + 2) = ze := by rw [show t + 2 = (t + 1) + 1 from rfl, e]; exact hT
        rw [z] at f
        have g := LastAve.fin O bA bD bC q0 Hs zA zC J1 J2 s1 s2 o1 o2 tr (h t) (h (t + 1)) f
        rw [← e]
        exact g)
      s t ((show t + s + 1 = t + 1 + s by lib_nat).trans e)
    have p := a_nn O bA bD bC q0 (h n)
    refine O.le_trans _ _ _ ?_ (dec t (s + 1) ((show t + (s + 1) = t + 1 + s by lib_nat).trans e))
    refine O.le_trans _ _ _ (of_cert K O _ _ _ (nn_add K O _ _ p p) ?_) c
    show K.add (K.add (aa K A D J1 (h (t + 1))) (tw K (A (h n) (h n)))) (K.neg (aa K A D J1 (h (t + 1)))) = K.add (A (h n) (h n)) (A (h n) (h n))
    unfold tw
    lib_ring

include bA bD bC q0 zA zC s1 s2 o1 o2 tr D0 E hT in
/-- the mixed term of a step -/
theorem next (t s : Nat) (e : t + s + 1 = n) : O.le (tw K (C (h t) (ad (h (t + 1)) (J2 (h (t + 1)))))) (aa K A D J1 (h 0)) := by
  have p : ∀ u, O.le K.zero (aa K A D J1 u) := fun u => by
    rw [tr]
    exact D0 _
  have f := E t s e
  have a := LastAve.elw bA bD bC Hs zA zC J2 s2 o2 _ _ _ f
  cases s with
  | zero =>
    have z : h (t + 2) = ze := by rw [show t + 2 = (t + 1) + 1 from rfl, show t + 1 = n from e]; exact hT
    rw [z, bC.zr] at a
    have p1 : O.le K.zero (dd ad D J2 (h (t + 1))) := D0 _
    have p2 := a_nn O bA bD bC q0 (h (t + 1))
    refine O.le_trans _ _ _ ?_ (p (h 0))
    generalize C (h t) (ad (h (t + 1)) (J2 (h (t + 1)))) = c1 at a ⊢
    generalize dd ad D J2 (h (t + 1)) = d1 at a p1
    generalize A (h (t + 1)) (h (t + 1)) = a1 at a p2
    have c : c1 = K.neg (K.add d1 a1) := by
      refine Eq.trans (b := K.add (K.add (K.add d1 c1) (K.add a1 K.zero)) (K.neg (K.add d1 a1))) (by lib_ring) ?_
      rw [a]
      lib_ring
    rw [c]
    refine of_cert K O _ _ _ (nn_add K O _ _ (nn_add K O _ _ p1 p2) (nn_add K O _ _ p1 p2)) ?_
    unfold tw
    lib_ring
  | succ s =>
    have e2 : t + 1 + s + 1 = n := (show t + 1 + s + 1 = t + (s + 1) + 1 by lib_nat).trans e
    have g := E (t + 1) s e2
    rw [LastAve.mix bA bD bC Hs zA zC J1 J2 s1 s2 o1 o2 _ _ (LastAve.elh bA bD bC Hs zA zC _ _ _ g)] at a
    have r := LastAve.red O bA bD bC q0 Hs J1 J2 s1 o1 o2 (h (t + 1)) (h (t + 2))
    have p1 := p (h (t + 1))
    refine O.le_trans _ _ _ ?_ (dec O bA bD bC q0 Hs zA zC J1 J2 s1 s2 o1 o2 tr n h E hT (t + 2) s ((show t + 2 + s = t + 1 + s + 1 by lib_nat).trans e2))
    rw [← tr] at a r
    generalize C (h t) (ad (h (t + 1)) (J2 (h (t + 1)))) = c1 at a ⊢
    generalize C (h (t + 1)) (ad (h (t + 2)) (J2 (h (t + 2)))) = c2 at a r
    generalize aa K A D J1 (h (t + 1)) = a1 at a r p1
    generalize aa K A D J1 (h (t + 2)) = a2 at r ⊢
    have c : c1 = K.neg (K.add a1 (K.add a1 c2)) := by
      refine Eq.trans (b := K.add (K.add (K.add a1 c1) (K.add a1 c2)) (K.neg (K.add a1 (K.add a1 c2)))) (by lib_ring) ?_
      rw [a]
      lib_ring
    rw [c]
    refine of_cert K O _ _ _ (nn_add K O _ _ r (nn_add K O _ _ p1 (nn_add K O _ _ p1 p1))) ?_
    unfold tw
    lib_ring

include bA bD bC q0 zA zC s1 s2 o1 o2 tr D0 E hT in
/-- **the form of a step of the path** -/
theorem stepq (t s : Nat) (e : t + s + 1 = n) : O.le (q K A C D (h t) (h (t + 1))) (K.add (K.add (aa K A D J1 (h 0)) (aa K A D J1 (h 0))) (aa K A D J1 (h 0))) := by
  rw [qe bA bD bC Hs zA zC J1 J2 s1 s2 o1 o2 _ _ (LastAve.elh bA bD bC Hs zA zC _ _ _ (E t s e)), ← tr]
  have dc := dec O bA bD bC q0 Hs zA zC J1 J2 s1 s2 o1 o2 tr n h E hT
  exact O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ (dc t (s + 1) e) (next O bA bD bC q0 Hs zA zC J1 J2 s1 s2 o1 o2 tr D0 n h E hT t s e)) (dc (t + 1) s ((show t + 1 + s = t + s + 1 by lib_nat).trans e))
end

/-! ## the lattice -/

section
open StepPt (Bt)
open StepRev (bs)
open VecSol (Vc co ze)
open BoxPt
open BoxCls
variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (nl m : Nat)

theorem xc_o (u : Vc R (dm nl m)) (i : Nat) (g : nl ≤ i) : xc K nl m u i = z0 K := by
  unfold xc
  rw [bl_f i nl g]
  rfl
theorem hc_o (u : Vc R (dm nl m)) (v : Nat) (g : m ≤ v) : hc K nl m u v = z0 K := by
  have b : dm nl m ≤ th (nl + v) := th_mo _ _ (Nat.add_le_add_left g nl)
  unfold hc pv
  rw [co_out K _ _ _ b, co_out K _ _ _ (Nat.le_trans b (Nat.le_add_right _ 1)), co_out K _ _ _ (Nat.le_trans b (Nat.le_add_right _ 2))]
  rfl

variable (X : Nat → H4 R) (a b n : R) (s t : Nat → Nat) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (Tr : List Nat)
variable (a0 : O.le K.zero a) (b0 : O.le K.zero b) (n0 : O.le K.zero n)

include a0 b0 n0 in
/-- the form of a step against its time curls and its tree links -/
theorem q_ge (u v : Vc R (dm nl m)) :
    (∀ i, i ∈ L → O.le (K.mul a (qn K (lq K (bs K X) (FormBase.la K (i1 K nl m u) (i2 K nl m v)) (tq s t i)))) (GenSwap.q K (Af K nl m X a b n s t L P Tr) (Cf K nl m X a b s t L P) (Df K nl m X a b n s t L P Tr) u v)) ∧
    (∀ i, i ∈ Tr → O.le (K.mul n (qn K (xc K nl m v i))) (GenSwap.q K (Af K nl m X a b n s t L P Tr) (Cf K nl m X a b s t L P) (Df K nl m X a b n s t L P Tr) u v)) := by
  have g : Bt K (bs K X) a b s t L P (FormBase.la K (i1 K nl m u) (i2 K nl m v)) (FormBase.la K (i1 K nl m u) (i2 K nl m v)) =
    K.add (K.add (Bt K (bs K X) a b s t L P (i1 K nl m u) (i1 K nl m u)) (FormSwap.tw K (Bt K (bs K X) a b s t L P (i1 K nl m u) (i2 K nl m v)))) (Bt K (bs K X) a b s t L P (i2 K nl m v) (i2 K nl m v)) :=
    StepPt.qs K (bs K X) a b s t L P (i1 K nl m) (i2 K nl m) u v
  rw [bt_qn] at g
  have f0 : ∀ q, O.le K.zero (qn K (lq K (bs K X) (FormBase.la K (i1 K nl m u) (i2 K nl m v)) q)) := fun q => qn0 K O _
  have s1 := GaussSum.sm_nn K O (fun p => qn K (lq K (bs K X) (FormBase.la K (i1 K nl m u) (i2 K nl m v)) (px p))) P (fun _ _ => f0 _)
  have s2 := GaussSum.sm_nn K O (fun p => qn K (lq K (bs K X) (FormBase.la K (i1 K nl m u) (i2 K nl m v)) (py p))) P (fun _ _ => f0 _)
  have sb := O.mul_nonneg _ _ b0 (nn_add K O _ _ s1 s2)
  have t1 := t_nn K O nl m n Tr n0 u
  have t2 := t_nn K O nl m n Tr n0 v
  have e : GenSwap.q K (Af K nl m X a b n s t L P Tr) (Cf K nl m X a b s t L P) (Df K nl m X a b n s t L P Tr) u v =
      K.add (K.add (K.add (K.mul a (sm K (fun i => qn K (lq K (bs K X) (FormBase.la K (i1 K nl m u) (i2 K nl m v)) (tq s t i))) L))
        (K.mul b (K.add (sm K (fun p => qn K (lq K (bs K X) (FormBase.la K (i1 K nl m u) (i2 K nl m v)) (px p))) P) (sm K (fun p => qn K (lq K (bs K X) (FormBase.la K (i1 K nl m u) (i2 K nl m v)) (py p))) P))))
        (Tf K nl m n Tr u u)) (Tf K nl m n Tr v v) := by
    rw [g]
    unfold GenSwap.q Af Cf Df
    generalize Bt K (bs K X) a b s t L P (i1 K nl m u) (i1 K nl m u) = x1
    generalize Bt K (bs K X) a b s t L P (i1 K nl m u) (i2 K nl m v) = x2
    generalize Bt K (bs K X) a b s t L P (i2 K nl m v) (i2 K nl m v) = x3
    unfold FormSwap.tw
    lib_ring
  have sa := O.mul_nonneg _ _ a0 (GaussSum.sm_nn K O (fun i => qn K (lq K (bs K X) (FormBase.la K (i1 K nl m u) (i2 K nl m v)) (tq s t i))) L (fun _ _ => f0 _))
  rw [e]
  constructor
  · intro i hi
    have k := sm_ge K O (fun i => qn K (lq K (bs K X) (FormBase.la K (i1 K nl m u) (i2 K nl m v)) (tq s t i))) (fun _ => f0 _) L i hi
    have k' : O.le (K.mul a (qn K (lq K (bs K X) (FormBase.la K (i1 K nl m u) (i2 K nl m v)) (tq s t i)))) (K.mul a (sm K (fun i => qn K (lq K (bs K X) (FormBase.la K (i1 K nl m u) (i2 K nl m v)) (tq s t i))) L)) :=
      mu_le K O _ _ _ a0 k
    refine O.le_trans _ _ _ k' (of_cert K O _ _ _ (nn_add K O _ _ (nn_add K O _ _ sb t1) t2) (by lib_ring))
  · intro i hi
    have k := sm_ge K O (fun i => qn K (xc K nl m v i)) (fun _ => qn0 K O _) Tr i hi
    have w : Tf K nl m n Tr v v = K.mul n (sm K (fun i => qn K (xc K nl m v i)) Tr) := congrArg (K.mul n) (CellLoss.sm_cg K _ _ (fun i => FormBase.ip_qn K _) Tr)
    rw [w]
    have k' : O.le (K.mul n (qn K (xc K nl m v i))) (K.mul n (sm K (fun i => qn K (xc K nl m v i)) Tr)) := mu_le K O _ _ _ n0 k
    refine O.le_trans _ _ _ k' (of_cert K O _ _ _ (nn_add K O _ _ (nn_add K O _ _ sa sb) t1) (by lib_ring))

theorem lq1 (u : Vc R (dm nl m)) (i : Nat) : lq K (bs K X) (i1 K nl m u) (tq s t i) = cj K (X i) (xc K nl m u i) := by
  have z : ∀ g, cj K g (qc K (z0 K)) = z0 K := fun g => by rw [qc_z, cj_z]
  show qa K (qa K (qa K (qa K (z0 K) (cj K (X i) (xc K nl m u i))) (cj K (qm K (X i) (qo K)) (z0 K))) (cj K (qm K (X i) (qo K)) (qc K (z0 K)))) (cj K (qm K (qm K (X i) (qo K)) (qc K (X i))) (qc K (z0 K))) = _
  rw [z, z, cj_z, FixBase.z_ad, qa_z, qa_z, qa_z]

variable (rt : Rt K O) (uX : ∀ l, qn K (X l) = K.one) (ia i' : R) (ia0 : O.le K.zero ia) (in0 : O.le K.zero i') (ha : K.mul ia a = K.one) (hn : K.mul i' n = K.one)

include a0 b0 n0 rt uX ia0 ha in
/-- the time curl of the second point -/
theorem tcb (u v : Vc R (dm nl m)) (τ ρ : R) (τ0 : O.le K.zero τ) (i : Nat) (hi : i ∈ L) (hx : Nb K O (xc K nl m u i) ρ)
    (hq : O.le (GenSwap.q K (Af K nl m X a b n s t L P Tr) (Cf K nl m X a b s t L P) (Df K nl m X a b n s t L P Tr) u v) (K.mul a (K.mul τ τ))) :
    Nb K O (Tc K (bs K X) (hc K nl m v) (xc K nl m v) s t i) (K.add τ ρ) := by
  have k := fac_le K O a ia _ _ ia0 ha (O.le_trans _ _ _ ((q_ge K O nl m X a b n s t L P Tr a0 b0 n0 u v).1 i hi) hq)
  have k' : Nb K O (lq K (bs K X) (FormBase.la K (i1 K nl m u) (i2 K nl m v)) (tq s t i)) τ := ⟨τ0, k⟩
  rw [FormBase.lq_ad, lq1] at k'
  have y := nb_add K O rt _ _ _ _ k' (BaseNear.nb_qg K O _ _ (nb_e K O _ _ _ (cjn K (X i) (xc K nl m u i) (uX i)) hx))
  have z : qa K (qa K (cj K (X i) (xc K nl m u i)) (lq K (bs K X) (i2 K nl m v) (tq s t i))) (qg K (cj K (X i) (xc K nl m u i))) = lq K (bs K X) (i2 K nl m v) (tq s t i) := by
    generalize cj K (X i) (xc K nl m u i) = p
    generalize lq K (bs K X) (i2 K nl m v) (tq s t i) = r
    cases p with | mk w v =>
    cases v
    cases r with | mk w v =>
    cases v
    apply h4_ext <;> (dsimp only [qa, qg, ad, ng]; lib_ring)
  rw [z] at y
  exact y

variable (hL : ∀ l, l ∈ L → s l ≤ m ∧ t l ≤ m) (cL : ∀ l, l < nl → l ∈ L) (hT : ∀ i, i < m → i ∈ L ∧ i ∈ Tr) (H : ∀ i, i < m → Lf (s i) (t i) i)
  (h10 : K.one ≠ K.zero) (inv : ∀ a : R, a ≠ K.zero → ∃ c, K.mul a c = K.one) (o10 : O.le K.zero K.one)

/-- the bound of the links -/
def Bx (σ : R) : R := K.add (K.add σ (K.mul (cN K m) (K.add σ σ))) (K.mul (cN K m) (K.add σ σ))
/-- the bound of the time links -/
def Bh (σ : R) : R := K.mul (cN K m) (K.add (K.add (K.add σ σ) (Bx K m σ)) (Bx K m σ))

include a0 b0 n0 rt uX ia0 in0 ha hn hL cL hT H h10 inv o10 in
/-- **the size of a classical path of the lattice** -/
theorem size (N : Nat) (h : Nat → Vc R (dm nl m)) (E : ∀ k j, k + j + 1 = N → GenSwap.E3 K (Af K nl m X a b n s t L P Tr) (Cf K nl m X a b s t L P) (Df K nl m X a b n s t L P Tr) (h k) (h (k + 1)) (h (k + 2)))
    (hT0 : h (N + 1) = ze K _) (σ : R) (σ0 : O.le K.zero σ) (w1 : O.le (Af K nl m X a b n s t L P Tr (h 0) (h 0)) (K.mul a (K.mul σ σ))) (w2 : O.le (Af K nl m X a b n s t L P Tr (h 0) (h 0)) (K.mul n (K.mul σ σ))) :
    (∀ k j, k + j = N → ∀ i, Nb K O (xc K nl m (h k) i) (Bx K m σ)) ∧ (∀ k j, k + j + 1 = N → ∀ v, Nb K O (hc K nl m (h (k + 1)) v) (Bh K m σ)) := by
  have bA := lA K nl m X a b n s t L P Tr
  have bD := lD K nl m X a b n s t L P Tr
  have bC := lC K nl m X a b s t L P
  have q0 := qf0 K O nl m X a b n s t L P Tr a0 b0 n0
  have D0 := d_nn K O nl m X a b n s t L P Tr a0 b0 n0
  obtain ⟨J1, s1, o1⟩ := best K O nl m X a b n s t L P Tr a0 b0 n0 rt uX ia i' ia0 in0 ha hn hL cL hT H h10 inv o10 (Cf K nl m X a b s t L P) bC
  obtain ⟨J2, s2, o2'⟩ := best K O nl m X a b n s t L P Tr a0 b0 n0 rt uX ia i' ia0 in0 ha hn hL cL hT H h10 inv o10 (Df K nl m X a b n s t L P Tr)
    { al := bD.bi.al, ar := bD.bi.ar, nl := bD.bi.nl, nr := bD.bi.nr, sl := fun c x z => by rw [bD.bi.sy, bD.sr, bD.bi.sy z x], sr := bD.sr, zl := fun z => by rw [bD.bi.sy, bD.zr], zr := bD.zr }
  have o2 : ∀ u η, Hz K nl m η → Df K nl m X a b n s t L P Tr (VecSol.ad K _ u (J2 u)) η = K.zero := fun u η h => by
    rw [bD.bi.al, K.add_comm]
    exact o2' u η h
  have tr := StepRev.turn O bD D0 (Hz K nl m) J1 J2 s1 s2 o1 o2 (f1 K nl m X a b n s t L P Tr) (f2 K nl m X a b n s t L P Tr)
  have dc := dec O bA bD bC q0 (Hz K nl m) (zA K nl m X a b n s t L P Tr) (zC K nl m X a b s t L P) J1 J2 s1 s2 o1 o2 tr N h E hT0
  have sq := stepq O bA bD bC q0 (Hz K nl m) (zA K nl m X a b n s t L P Tr) (zC K nl m X a b s t L P) J1 J2 s1 s2 o1 o2 tr D0 N h E hT0
  have a1 : O.le (LastAve.aa K (Af K nl m X a b n s t L P Tr) (Df K nl m X a b n s t L P Tr) J1 (h 0)) (Af K nl m X a b n s t L P Tr (h 0) (h 0)) := of_cert K O _ _ _ (D0 (J1 (h 0))) (by
    unfold LastAve.aa
    lib_ring)
  have HH : ∀ i, i < m → Lf (s i) (t i) i ∧ s i ≤ m ∧ t i ≤ m := fun i hi => ⟨H i hi, hL i (hT i hi).1⟩
  have uB := ubs K X uX
  have p1 : ∀ k j, k + j = N → ∀ i, Nb K O (xc K nl m (h k) i) (Bx K m σ) := fun k j e => by
    have d := dc k j e
    rw [tr] at d
    have d' : O.le (GenSwap.q K (Af K nl m X a b n s t L P Tr) (Cf K nl m X a b s t L P) (Df K nl m X a b n s t L P Tr) (ze K _) (VecSol.ad K _ (h k) (J2 (h k)))) (Af K nl m X a b n s t L P Tr (h 0) (h 0)) := by
      have z : GenSwap.q K (Af K nl m X a b n s t L P Tr) (Cf K nl m X a b s t L P) (Df K nl m X a b n s t L P Tr) (ze K _) (VecSol.ad K _ (h k) (J2 (h k))) = LastAve.dd (VecSol.ad K _) (Df K nl m X a b n s t L P Tr) J2 (h k) := by
        unfold GenSwap.q LastAve.dd FormSwap.tw
        rw [bA.zr, bC.zl]
        lib_ring
      rw [z]
      exact O.le_trans _ _ _ d a1
    have x : ∀ i, xc K nl m (VecSol.ad K _ (h k) (J2 (h k))) i = xc K nl m (h k) i := fun i => by rw [xc_ad, s2 (h k) i, qa_z]
    have c : ∀ i, i ∈ L → Nb K O (Tc K (bs K X) (hc K nl m (VecSol.ad K _ (h k) (J2 (h k)))) (xc K nl m (VecSol.ad K _ (h k) (J2 (h k)))) s t i) σ := fun i hi => by
      have r := tcb K O nl m X a b n s t L P Tr a0 b0 n0 rt uX ia ia0 ha (ze K _) (VecSol.ad K _ (h k) (J2 (h k))) σ K.zero σ0 i hi (by rw [xc_ze]; exact nb_z K O _ (O.le_refl _)) (O.le_trans _ _ _ d' w1)
      rw [show K.add σ K.zero = σ by lib_ring] at r
      exact r
    have y : ∀ i, i < m → Nb K O (xc K nl m (VecSol.ad K _ (h k) (J2 (h k))) i) σ := fun i hi =>
      ⟨σ0, fac_le K O n i' _ _ in0 hn (O.le_trans _ _ _ ((q_ge K O nl m X a b n s t L P Tr a0 b0 n0 (ze K _) _).2 i (hT i hi).2) (O.le_trans _ _ _ d' w2))⟩
    have T := tree K O rt (bs K X) uB _ _ s t m (hc_o K nl m _ m (Nat.le_refl m)) HH σ σ σ0 σ0 y (fun i hi => c i (hT i hi).1) m 0 (Nat.zero_add m)
    have h0 := (T 0 (Nat.le_refl 0) (Nat.zero_le m)).1
    intro i
    cases Nat.lt_or_ge i nl with
    | inl g =>
      have r := (three K O rt (bs K X) uB _ _ s t i σ σ _ (c i (cL i g))).2.2 (T _ (Nat.zero_le _) (hL i (cL i g)).2) (T _ (Nat.zero_le _) (hL i (cL i g)).1)
      rw [x] at r
      exact r
    | inr g =>
      rw [xc_o K nl m _ i g]
      exact nb_z K O _ (nn_add K O _ _ (nn_add K O _ _ σ0 h0) h0)
  refine ⟨p1, fun k j e v => ?_⟩
  have q1 := sq k j e
  have x0 := p1 k (j + 1) e
  have x1 := p1 (k + 1) j ((show k + 1 + j = k + j + 1 by lib_nat).trans e)
  have B0 := (x0 0).1
  have q2 : O.le (GenSwap.q K (Af K nl m X a b n s t L P Tr) (Cf K nl m X a b s t L P) (Df K nl m X a b n s t L P Tr) (h k) (h (k + 1))) (K.mul a (K.mul (K.add σ σ) (K.add σ σ))) := by
    refine O.le_trans _ _ _ q1 ?_
    have w := to_sub K O _ _ (O.le_trans _ _ _ a1 w1)
    refine of_cert K O _ _ _ (nn_add K O _ _ (nn_add K O _ _ (nn_add K O _ _ w w) w) (O.mul_nonneg _ _ a0 (O.mul_nonneg _ _ σ0 σ0))) ?_
    generalize LastAve.aa K (Af K nl m X a b n s t L P Tr) (Df K nl m X a b n s t L P Tr) J1 (h 0) = z
    lib_ring
  have c : ∀ i, i < m → Nb K O (Tc K (bs K X) (hc K nl m (h (k + 1))) (xc K nl m (h (k + 1))) s t i) (K.add (K.add σ σ) (Bx K m σ)) := fun i hi =>
    tcb K O nl m X a b n s t L P Tr a0 b0 n0 rt uX ia ia0 ha (h k) (h (k + 1)) (K.add σ σ) (Bx K m σ) (nn_add K O _ _ σ0 σ0) i (hT i hi).1 (x0 i) q2
  have T := tree K O rt (bs K X) uB _ _ s t m (hc_o K nl m _ m (Nat.le_refl m)) HH (K.add (K.add σ σ) (Bx K m σ)) (Bx K m σ) (nn_add K O _ _ (nn_add K O _ _ σ0 σ0) B0) B0 (fun i _ => x1 i) c m 0 (Nat.zero_add m)
  cases Nat.lt_or_ge m v with
  | inl g =>
    rw [hc_o K nl m _ v (Nat.le_of_lt g)]
    exact nb_z K O _ (T 0 (Nat.le_refl 0) (Nat.zero_le m)).1
  | inr g => exact T v (Nat.zero_le v) g
end

end PathSize
#print axioms PathSize.sm_ge
#print axioms PathSize.fac_le
#print axioms PathSize.nb_e
#print axioms PathSize.nb_z
#print axioms PathSize.cjn
#print axioms PathSize.pk1
#print axioms PathSize.pk2
#print axioms PathSize.pk3
#print axioms PathSize.three
#print axioms PathSize.tree
#print axioms PathSize.a_nn
#print axioms PathSize.qe
#print axioms PathSize.dec
#print axioms PathSize.next
#print axioms PathSize.stepq
#print axioms PathSize.xc_o
#print axioms PathSize.hc_o
#print axioms PathSize.q_ge
#print axioms PathSize.lq1
#print axioms PathSize.tcb
#print axioms PathSize.size
#print axioms PathSize.mu_le
