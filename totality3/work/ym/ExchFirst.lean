/-
  ym/ExchFirst — T45, CL1-b3 (Band0, region of BandP, step 47m-12e): the term of the exchange at the first time.
  y and o = y u(δ) are the two first points, h the classical path from δ to 0.  The term is the mixed part of the form at (δ, h₁) and u = φ(y) − φ(o) + δ.
    p0cs     **κ |mixed part| ≤ κ² q(x, y) + A(u, u)** for every κ
    q1       **q(δ, h₁) ≤ 3 A(δ, δ)** on the lattice, without a gap
    up       **A(u,u), D(u,u) ≤ M (4 c)² + n |T| c²** if all coordinates of u have size ≤ c, M the maximum of the action
    dif      **u has size ≤ β² + 2 r² + 2 β r + β²**: the coordinates of a product differ from the sums by second-order terms
    g0       the four together: κ |g₀| ≤ 3 κ² A(δ, δ) + M (4 c)² + n |T| c², c = β² + 2 r² + 2 β r + β²
  Lean 4 core only, no axioms.
-/
import ym.ExchEnd

namespace ExchFirst

open YMChain UVRec TwistGap SheetSum RectStokes PathShift PlaqMove FlatStep CurlMove
open QBinom hiding sumN
open GaussSum (sm)
open RadMom (ab ab_add ab_nn)
open FixBase (z0 lq f4)
open StepZero (qa_z)
open StepForm (Ix cfg tq px py Ts Mc)
open StepRev (bs)
open VecSol (Vc co ze)
open ClassPath (Lb)
open GenSwap (Bl E3)
open GenLast (Pp Rr)
open FormSwap (tw)
open SU2Char (cN)
open TreeWt (Lf)
open BoxPt
open BoxCls
open PathSize
open CayLink (sv)
open PtVec (Pt ph Nr shf Rs)
open StpBox (Pe rp Sh)
open ShiftNear (im im_err)

section
variable {R : Type} {K : DetChain.CRing R} (O : ORing K) {X : Type} {ad : X → X → X} {ng : X → X} {sc : R → X → X} {ze : X}
  {A C D : X → X → R} (bA : Lb K ad ng sc ze A) (bD : Lb K ad ng sc ze D) (bC : Bl K ad ng sc ze C)
variable (q0 : ∀ x y, O.le K.zero (GenSwap.q K A C D x y))

include bA bD bC q0 in
/-- **the mixed part against the form** -/
theorem p0cs (κ : R) (x y u : X) : ab K O (K.mul κ (Pp K A C x y u)) (K.add (K.mul (K.mul κ κ) (GenSwap.q K A C D x y)) (A u u)) := by
  have p := q0 (ad (sc κ x) u) (sc κ y)
  have m := q0 (ad (sc κ x) (ng u)) (sc κ y)
  unfold GenSwap.q at p m
  simp only [bA.bi.ar, bA.bi.al, bC.al, bC.sl, bC.sr, bA.sr, bD.sr, bA.bi.nr, bA.bi.nl, bC.nl] at p m
  rw [bA.bi.sy (sc κ x) x, bA.bi.sy (sc κ x) u, bA.sr, bA.sr, bD.bi.sy (sc κ y) y, bD.sr, bA.bi.sy u x] at p m
  unfold Pp GenSwap.q
  constructor
  · refine of_cert K O _ _ _ m ?_
    generalize A x x = a1
    generalize A x u = a2
    generalize A u u = a3
    generalize D y y = d1
    generalize C x y = c1
    generalize C u y = c2
    unfold tw
    lib_ring
  · refine of_cert K O _ _ _ p ?_
    generalize A x x = a1
    generalize A x u = a2
    generalize A u u = a3
    generalize D y y = d1
    generalize C x y = c1
    generalize C u y = c2
    unfold tw
    lib_ring
end

section
variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (nl m : Nat)
variable (X : Nat → H4 R) (a b n : R) (s t : Nat → Nat) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (Tr : List Nat)
variable (a0 : O.le K.zero a) (b0 : O.le K.zero b) (n0 : O.le K.zero n)

theorem sm_c {A : Type} (f : A → R) (M : R) (h : ∀ i, O.le (f i) M) : ∀ L : List A, O.le (sm K f L) (K.mul (cN K L.length) M)
  | [] => R2aAbs.leq K O _ _ (by
    show K.zero = K.mul K.zero M
    lib_ring)
  | i :: L => by
    have e : K.mul (cN K (i :: L).length) M = K.add M (K.mul (cN K L.length) M) := by
      show K.mul (K.add K.one (cN K L.length)) M = _
      lib_ring
    rw [e]
    exact O.add_le_add _ _ _ _ (h i) (sm_c f M h L)

variable (rt : Rt K O) (uX : ∀ l, qn K (X l) = K.one)

/-- the bound of the forms at coordinates of size c -/
def Ub (c : R) : R := K.add (K.mul (Mc K a b L P) (K.mul (f4 K c) (f4 K c))) (K.mul n (K.mul (cN K Tr.length) (K.mul c c)))

include a0 b0 rt uX in
theorem bt_up (l : Ix → H4 R) (c : R) (h : ∀ i, Nb K O (l i) c) : O.le (StepPt.Bt K (bs K X) a b s t L P l l) (K.mul (Mc K a b L P) (K.mul (f4 K c) (f4 K c))) := by
  have g : ∀ q, O.le (qn K (lq K (bs K X) l q)) (K.mul (f4 K c) (f4 K c)) := fun q => (FixBase.lq_nb K O rt (bs K X) l (ubs K X uX) c h q).2
  rw [bt_qn]
  have s1 := sm_c K O (fun i => qn K (lq K (bs K X) l (tq s t i))) _ (fun i => g _) L
  have s2 := sm_c K O (fun p => qn K (lq K (bs K X) l (px p))) _ (fun i => g _) P
  have s3 := sm_c K O (fun p => qn K (lq K (bs K X) l (py p))) _ (fun i => g _) P
  refine of_cert K O _ _ _ (nn_add K O _ _ (O.mul_nonneg _ _ a0 (to_sub K O _ _ s1)) (O.mul_nonneg _ _ b0 (nn_add K O _ _ (to_sub K O _ _ s2) (to_sub K O _ _ s3)))) ?_
  unfold Mc
  lib_ring

include n0 in
theorem tf_up (u : Vc R (dm nl m)) (c : R) (h : ∀ i, Nb K O (xc K nl m u i) c) : O.le (Tf K nl m n Tr u u) (K.mul n (K.mul (cN K Tr.length) (K.mul c c))) := by
  have e : Tf K nl m n Tr u u = K.mul n (sm K (fun i => qn K (xc K nl m u i)) Tr) := congrArg (K.mul n) (CellLoss.sm_cg K _ _ (fun i => FormBase.ip_qn K _) Tr)
  rw [e]
  exact mu_le K O _ _ _ n0 (sm_c K O (fun i => qn K (xc K nl m u i)) _ (fun i => (h i).2) Tr)

include a0 b0 n0 rt uX in
/-- **the forms at small coordinates** -/
theorem up (u : Vc R (dm nl m)) (c : R) (c0 : O.le K.zero c) (h : ∀ i, Nb K O (xc K nl m u i) c) (g : ∀ v, Nb K O (hc K nl m u v) c) :
    O.le (Af K nl m X a b n s t L P Tr u u) (Ub K a b n L P Tr c) ∧ O.le (Df K nl m X a b n s t L P Tr u u) (Ub K a b n L P Tr c) := by
  have z := PathSize.nb_z K O c c0
  have t1 := tf_up K O nl m n Tr n0 u c h
  exact ⟨O.add_le_add _ _ _ _ (bt_up K O X a b s t L P a0 b0 rt uX (i1 K nl m u) c (fun i => match i with
      | Sum.inl _ => z
      | Sum.inr (Sum.inl l) => h l
      | Sum.inr (Sum.inr _) => z)) t1,
    O.add_le_add _ _ _ _ (bt_up K O X a b s t L P a0 b0 rt uX (i2 K nl m u) c (fun i => match i with
      | Sum.inl v => g v
      | Sum.inr (Sum.inl _) => z
      | Sum.inr (Sum.inr l) => h l)) t1⟩

/-- the size of the difference -/
def Uc (β r : R) : R := K.add (K.add (K.add (K.mul β β) (K.add (K.mul r r) (K.mul r r))) (K.mul β (K.add r r))) (K.mul β β)

include rt in
theorem df1 (o1 : O.le K.zero K.one) (β r : R) (g q o ρ : H4 R) (hg : Sm K O β g) (ho : Sm K O β o) (e : o = qm K g q)
    (hq : Nb K O (m1 K q) (K.add r r)) (hp : Nb K O (qa K (m1 K q) (qg K ρ)) (K.add (K.mul r r) (K.mul r r))) :
    Nb K O (qa K (qa K (im K g) (qg K (im K o))) ρ) (Uc K β r) := by
  have p := ShiftNear.pr K O rt β (K.add r r) (K.mul β β) _ g q (im K g) ρ hg.nb hq (im_err K O rt o1 β g hg) hp
  rw [← e] at p
  have k := nb_add K O rt _ _ _ _ (BaseNear.nb_qg K O _ _ p) (im_err K O rt o1 β o ho)
  have x : qa K (qg K (qa K (m1 K o) (qg K (qa K (im K g) ρ)))) (qa K (m1 K o) (qg K (im K o))) = qa K (qa K (im K g) (qg K (im K o))) ρ := by
    generalize m1 K o = z1
    generalize im K g = z2
    generalize im K o = z3
    cases z1 with | mk w v =>
    cases v
    cases z2 with | mk w v =>
    cases v
    cases z3 with | mk w v =>
    cases v
    cases ρ with | mk w v =>
    cases v
    apply h4_ext <;> (dsimp only [qa, qg, ad, ng]; lib_ring)
  rw [x] at k
  exact k

/-- the vector in the term at the first time -/
def Du (y o : Pt R) (δ : Vc R (dm nl m)) : Vc R (dm nl m) := VecSol.ad K _ (VecSol.ad K _ (ph nl m y) (VecSol.ng K _ (ph nl m o))) δ

variable (iv : V3 R → R) (l : R) (hi : ∀ v, K.mul (sv K v) (iv v) = K.one) (i0 : ∀ v, O.le K.zero (iv v)) (hl : K.add l l = K.one)

include rt hi i0 hl in
/-- **the coordinates of a product against the sum** -/
theorem dif (o1 : O.le K.zero K.one) (β r : R) (r0 : O.le K.zero r) (y o : Pt R) (δ : Vc R (dm nl m)) (hy : Nr K O nl m β y) (ho : Nr K O nl m β o) (hd : Sh K O nl m r δ)
    (e : Pe o (shf K y (rp K nl m iv l δ))) : (∀ i, Nb K O (xc K nl m (Du K nl m y o δ) i) (Uc K β r)) ∧ (∀ v, Nb K O (hc K nl m (Du K nl m y o δ) v) (Uc K β r)) := by
  have q := StpBox.rs K O nl m iv l hi i0 hl r r0 δ hd
  constructor
  · intro i
    unfold Du
    rw [xc_ad, xc_ad, xc_ng, PtVec.xc_ph K nl m y hy.o, PtVec.xc_ph K nl m o ho.o]
    exact df1 K O rt o1 β r (y.g i) _ (o.g i) _ (hy.g i) (ho.g i) (e.g i) (q.g i).1.nb (q.g i).2.1
  · intro v
    have e1 : hc K nl m (Du K nl m y o δ) v = qa K (qa K (hc K nl m (ph nl m y) v) (qg K (hc K nl m (ph nl m o) v))) (hc K nl m δ v) := by
      unfold Du
      show pv K _ (VecSol.ad K _ (VecSol.ad K _ _ (VecSol.ng K _ _)) δ) (nl + v) = _
      rw [pv_ad, pv_ad, pv_ng]
      rfl
    rw [e1, PtVec.hc_ph K nl m y hy.o, PtVec.hc_ph K nl m o ho.o]
    exact df1 K O rt o1 β r (y.h v) _ (o.h v) _ (hy.h v) (ho.h v) (e.h v) (q.h v).1.nb (q.h v).2.1

variable (ia i' : R) (ia0 : O.le K.zero ia) (in0 : O.le K.zero i') (ha : K.mul ia a = K.one) (hn : K.mul i' n = K.one)
variable (hL : ∀ l, l ∈ L → s l ≤ m ∧ t l ≤ m) (cL : ∀ l, l < nl → l ∈ L) (hT : ∀ i, i < m → i ∈ L ∧ i ∈ Tr) (H : ∀ i, i < m → Lf (s i) (t i) i)
  (h10 : K.one ≠ K.zero) (inv : ∀ a : R, a ≠ K.zero → ∃ c, K.mul a c = K.one) (o10 : O.le K.zero K.one)

/-- three times -/
def t3 (x : R) : R := K.add (K.add x x) x

include a0 b0 n0 rt uX ia0 in0 ha hn hL cL hT H h10 inv o10 in
/-- **the form of the first step** -/
theorem q1 (N : Nat) (h : Nat → Vc R (dm nl m)) (E : ∀ k j, k + j + 1 = N → GenSwap.E3 K (Af K nl m X a b n s t L P Tr) (Cf K nl m X a b s t L P) (Df K nl m X a b n s t L P Tr) (h k) (h (k + 1)) (h (k + 2)))
    (hT0 : h (N + 1) = ze K _) : O.le (GenSwap.q K (Af K nl m X a b n s t L P Tr) (Cf K nl m X a b s t L P) (Df K nl m X a b n s t L P Tr) (h 0) (h 1)) (t3 K (Af K nl m X a b n s t L P Tr (h 0) (h 0))) := by
  cases N with
  | zero =>
    have bD := lD K nl m X a b n s t L P Tr
    have bC := lC K nl m X a b s t L P
    have p := qf0 K O nl m X a b n s t L P Tr a0 b0 n0 (h 0) (ze K _)
    rw [show h 1 = ze K _ from hT0]
    unfold GenSwap.q at p ⊢
    rw [bC.zr, bD.zr] at p ⊢
    generalize Af K nl m X a b n s t L P Tr (h 0) (h 0) = x at p ⊢
    refine of_cert K O _ _ _ (nn_add K O _ _ p p) ?_
    unfold t3 tw
    lib_ring
  | succ N =>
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
    have sq := stepq O bA bD bC q0 (Hz K nl m) (zA K nl m X a b n s t L P Tr) (zC K nl m X a b s t L P) J1 J2 s1 s2 o1 o2 tr D0 (N + 1) h E hT0
    have a1 : O.le (LastAve.aa K (Af K nl m X a b n s t L P Tr) (Df K nl m X a b n s t L P Tr) J1 (h 0)) (Af K nl m X a b n s t L P Tr (h 0) (h 0)) := of_cert K O _ _ _ (D0 (J1 (h 0))) (by
      unfold LastAve.aa
      lib_ring)

    refine O.le_trans _ _ _ (sq 0 N (by rw [Nat.zero_add])) ?_
    exact O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ a1 a1) a1

include a0 b0 n0 rt uX ia0 in0 ha hn hL cL hT H h10 inv o10 hi i0 hl in
/-- **the term at the first time** -/
theorem g0 (N : Nat) (h : Nat → Vc R (dm nl m)) (E : ∀ k j, k + j + 1 = N → GenSwap.E3 K (Af K nl m X a b n s t L P Tr) (Cf K nl m X a b s t L P) (Df K nl m X a b n s t L P Tr) (h k) (h (k + 1)) (h (k + 2)))
    (hT0 : h (N + 1) = ze K _) (β r : R) (β0 : O.le K.zero β) (r0 : O.le K.zero r) (y o : Pt R) (hy : Nr K O nl m β y) (ho : Nr K O nl m β o) (hd : Sh K O nl m r (h 0))
    (e : Pe o (shf K y (rp K nl m iv l (h 0)))) (κ : R) :
    ab K O (K.mul κ (Pp K (Af K nl m X a b n s t L P Tr) (Cf K nl m X a b s t L P) (h 0) (h 1) (Du K nl m y o (h 0))))
      (K.add (K.mul (K.mul κ κ) (t3 K (Af K nl m X a b n s t L P Tr (h 0) (h 0)))) (Ub K a b n L P Tr (Uc K β r))) := by
  have bA := lA K nl m X a b n s t L P Tr
  have bD := lD K nl m X a b n s t L P Tr
  have bC := lC K nl m X a b s t L P
  have c := p0cs O bA bD bC (qf0 K O nl m X a b n s t L P Tr a0 b0 n0) κ (h 0) (h 1) (Du K nl m y o (h 0))
  have q := q1 K O nl m X a b n s t L P Tr a0 b0 n0 rt uX ia i' ia0 in0 ha hn hL cL hT H h10 inv o10 N h E hT0
  have d := dif K O nl m rt iv l hi i0 hl o10 β r r0 y o (h 0) hy ho hd e
  have bb := O.mul_nonneg _ _ β0 β0
  have rr := O.mul_nonneg _ _ r0 r0
  have u0 : O.le K.zero (Uc K β r) := nn_add K O _ _ (nn_add K O _ _ (nn_add K O _ _ bb (nn_add K O _ _ rr rr)) (O.mul_nonneg _ _ β0 (nn_add K O _ _ r0 r0))) bb
  have v := (up K O nl m X a b n s t L P Tr a0 b0 n0 rt uX _ _ u0 d.1 d.2).1
  exact LinBd.ab_mo K O _ _ _ c (O.add_le_add _ _ _ _ (mu_le K O _ _ _ (TwistGap.sq0 K O κ) q) v)
end

end ExchFirst
#print axioms ExchFirst.p0cs
#print axioms ExchFirst.sm_c
#print axioms ExchFirst.bt_up
#print axioms ExchFirst.tf_up
#print axioms ExchFirst.up
#print axioms ExchFirst.df1
#print axioms ExchFirst.dif
#print axioms ExchFirst.q1
#print axioms ExchFirst.g0
