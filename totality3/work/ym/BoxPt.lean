/-
  ym/BoxPt — T45, CL1-b3 (Band0, region of BandP, step 47m-11u): the points of one step of the lattice as vectors, and their classical paths.
  nl links and m + 1 vertices of one slice, the root is the vertex m.  A point is a vector with 3 (nl + m) coordinates: three for every link of the slice and three
  for the time link over every vertex except the root, where the time link is 1.  The base is a configuration X of one slice at both times, with time links 1.
    Af Cf Df the parts of the form of one step (ym/StepPt), with the weight n on the tree links of both slices
    lA lD lC they are bilinear, qf0 the step is ≥ 0
    dfD      **D(v, v) = 0 only for v = 0**, for any unit X
    cls      **so from every δ there is a classical path to 0 in any number of steps**, over the field itself
  The links i < m are the tree (ym/TreeWt.Lf).  Lean 4 core only, no axioms.
-/
import ym.StepRev
import ym.VecGen

namespace BoxPt

open YMChain QBinom UVRec TwistGap SheetSum RectStokes PathShift PlaqMove FlatStep CurlMove
open GaussSum (sm)
open FixBase (lq z0)
open ClassPath (Lb lb_ad)
open GenSwap (Bl E3)
open FormBase (la ln ls lz ip_sy ip_ad ip_sc ip_qn)
open FixBase (ip_ng)
open StepForm (Ix cfg tq px py)
open StepPt (Bt Li)
open StepRev (bs)
open VecSol (Vc co ze)
open TreeWt (Lf)

/-- a < b as a Boolean -/
def bl : Nat → Nat → Bool
  | 0, 0 => false
  | _ + 1, 0 => false
  | 0, _ + 1 => true
  | a + 1, b + 1 => bl a b

theorem bl_t : ∀ a b, a < b → bl a b = true
  | 0, 0, h => absurd h (Nat.not_lt_zero 0)
  | a + 1, 0, h => absurd h (Nat.not_lt_zero (a + 1))
  | 0, _ + 1, _ => rfl
  | a + 1, b + 1, h => bl_t a b (Nat.lt_of_succ_lt_succ h)

/-- three times a number -/
def th : Nat → Nat
  | 0 => 0
  | n + 1 => th n + 3

theorem th_mo : ∀ a b, a ≤ b → th a ≤ th b
  | 0, b, _ => Nat.zero_le (th b)
  | a + 1, 0, h => absurd h (Nat.not_succ_le_zero a)
  | a + 1, b + 1, h => Nat.add_le_add_right (th_mo a b (Nat.le_of_succ_le_succ h)) 3

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem co_ng : ∀ d (x : Vc R d) i, co K d (VecSol.ng K d x) i = K.neg (co K d x i)
  | 0, _, _ => by
    show K.zero = K.neg K.zero
    lib_ring
  | _ + 1, _, 0 => rfl
  | d + 1, x, i + 1 => co_ng d x.2 i
theorem co_out : ∀ d (x : Vc R d) i, d ≤ i → co K d x i = K.zero
  | 0, _, _, _ => rfl
  | d + 1, _, 0, h => absurd h (Nat.not_succ_le_zero d)
  | d + 1, x, i + 1, h => co_out d x.2 i (Nat.le_of_succ_le_succ h)
theorem co_ext : ∀ d (x : Vc R d), (∀ i, i < d → co K d x i = K.zero) → x = ze K d
  | 0, _, _ => rfl
  | d + 1, x, h => by
    have a : x.1 = K.zero := h 0 (Nat.succ_pos d)
    have b := co_ext d x.2 (fun i hi => h (i + 1) (Nat.succ_lt_succ hi))
    show x = (K.zero, ze K d)
    rw [← a, ← b]
    rfl

theorem th_all (f : Nat → R) : ∀ N, (∀ j, j < N → f (th j) = K.zero ∧ f (th j + 1) = K.zero ∧ f (th j + 2) = K.zero) → ∀ i, i < th N → f i = K.zero
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | N + 1, h, i, hi => by
    have l := h N (Nat.lt_succ_self N)
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with
    | inl e => exact (congrArg f e).trans l.2.2
    | inr g =>
      cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ g) with
      | inl e => exact (congrArg f e).trans l.2.1
      | inr g' =>
        cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ g') with
        | inl e => exact (congrArg f e).trans l.1
        | inr g'' => exact th_all f N (fun j hj => h j (Nat.lt_succ_of_lt hj)) i g''

/-- the j-th three coordinates, without a real part -/
def pv (d : Nat) (u : Vc R d) (j : Nat) : H4 R := ⟨K.zero, ⟨co K d u (th j), co K d u (th j + 1), co K d u (th j + 2)⟩⟩
def cl (b : Bool) (q : H4 R) : H4 R :=
  match b with
  | true => q
  | false => z0 K

variable (nl m : Nat)
/-- the number of coordinates -/
def dm : Nat := th (nl + m)
/-- the coordinate of a link -/
def xc (u : Vc R (dm nl m)) (l : Nat) : H4 R := cl K (bl l nl) (pv K (dm nl m) u l)
/-- the coordinate of the time link over a vertex -/
def hc (u : Vc R (dm nl m)) (v : Nat) : H4 R := pv K (dm nl m) u (nl + v)
/-- the point at the first time, and at the second time with the time links between them -/
def i1 (u : Vc R (dm nl m)) : Ix → H4 R := cfg (fun _ => z0 K) (xc K nl m u) (fun _ => z0 K)
def i2 (u : Vc R (dm nl m)) : Ix → H4 R := cfg (hc K nl m u) (fun _ => z0 K) (xc K nl m u)

theorem pv_ad (d : Nat) (u v : Vc R d) (j : Nat) : pv K d (VecSol.ad K d u v) j = qa K (pv K d u j) (pv K d v j) := by
  unfold pv
  rw [VecSol.co_ad, VecSol.co_ad, VecSol.co_ad]
  apply h4_ext <;> (dsimp only [qa, ad]; try lib_ring)
theorem pv_ng (d : Nat) (u : Vc R d) (j : Nat) : pv K d (VecSol.ng K d u) j = qg K (pv K d u j) := by
  unfold pv
  rw [co_ng, co_ng, co_ng]
  apply h4_ext <;> (dsimp only [qg, ng]; try lib_ring)
theorem pv_sc (d : Nat) (c : R) (u : Vc R d) (j : Nat) : pv K d (VecSol.sc K d c u) j = FormBase.qs K c (pv K d u j) := by
  unfold pv
  rw [VecSol.co_sc, VecSol.co_sc, VecSol.co_sc]
  apply h4_ext <;> (dsimp only [FormBase.qs]; try lib_ring)
theorem pv_ze (d : Nat) (j : Nat) : pv K d (ze K d) j = z0 K := by
  unfold pv
  rw [VecSol.co_ze, VecSol.co_ze, VecSol.co_ze]
  rfl
theorem z_ad : qa K (z0 K) (z0 K) = z0 K := StepZero.qa_z K _
theorem z_ng : qg K (z0 K) = z0 K := by
  apply h4_ext <;> (dsimp only [z0, qg, ng]; lib_ring)
theorem z_sc (c : R) : FormBase.qs K c (z0 K) = z0 K := by
  apply h4_ext <;> (dsimp only [z0, FormBase.qs]; lib_ring)

theorem xc_ad (u v : Vc R (dm nl m)) (l : Nat) : xc K nl m (VecSol.ad K _ u v) l = qa K (xc K nl m u l) (xc K nl m v l) := by
  unfold xc
  cases bl l nl with
  | true => exact pv_ad K _ u v l
  | false => exact (z_ad K).symm
theorem xc_ng (u : Vc R (dm nl m)) (l : Nat) : xc K nl m (VecSol.ng K _ u) l = qg K (xc K nl m u l) := by
  unfold xc
  cases bl l nl with
  | true => exact pv_ng K _ u l
  | false => exact (z_ng K).symm
theorem xc_sc (c : R) (u : Vc R (dm nl m)) (l : Nat) : xc K nl m (VecSol.sc K _ c u) l = FormBase.qs K c (xc K nl m u l) := by
  unfold xc
  cases bl l nl with
  | true => exact pv_sc K _ c u l
  | false => exact (z_sc K c).symm
theorem xc_ze (l : Nat) : xc K nl m (ze K _) l = z0 K := by
  unfold xc
  cases bl l nl with
  | true => exact pv_ze K _ l
  | false => rfl

theorem li1 : Li K (VecSol.ad K _) (VecSol.ng K _) (VecSol.sc K _) (ze K _) (i1 K nl m) where
  a := fun u v j => match j with
    | Sum.inl _ => (z_ad K).symm
    | Sum.inr (Sum.inl l) => xc_ad K nl m u v l
    | Sum.inr (Sum.inr _) => (z_ad K).symm
  n := fun u j => match j with
    | Sum.inl _ => (z_ng K).symm
    | Sum.inr (Sum.inl l) => xc_ng K nl m u l
    | Sum.inr (Sum.inr _) => (z_ng K).symm
  s := fun c u j => match j with
    | Sum.inl _ => (z_sc K c).symm
    | Sum.inr (Sum.inl l) => xc_sc K nl m c u l
    | Sum.inr (Sum.inr _) => (z_sc K c).symm
  z := fun j => match j with
    | Sum.inl _ => rfl
    | Sum.inr (Sum.inl l) => xc_ze K nl m l
    | Sum.inr (Sum.inr _) => rfl
theorem li2 : Li K (VecSol.ad K _) (VecSol.ng K _) (VecSol.sc K _) (ze K _) (i2 K nl m) where
  a := fun u v j => match j with
    | Sum.inl w => pv_ad K _ u v (nl + w)
    | Sum.inr (Sum.inl _) => (z_ad K).symm
    | Sum.inr (Sum.inr l) => xc_ad K nl m u v l
  n := fun u j => match j with
    | Sum.inl w => pv_ng K _ u (nl + w)
    | Sum.inr (Sum.inl _) => (z_ng K).symm
    | Sum.inr (Sum.inr l) => xc_ng K nl m u l
  s := fun c u j => match j with
    | Sum.inl w => pv_sc K _ c u (nl + w)
    | Sum.inr (Sum.inl _) => (z_sc K c).symm
    | Sum.inr (Sum.inr l) => xc_sc K nl m c u l
  z := fun j => match j with
    | Sum.inl w => pv_ze K _ (nl + w)
    | Sum.inr (Sum.inl _) => rfl
    | Sum.inr (Sum.inr l) => xc_ze K nl m l

section
variable (X : Nat → H4 R) (a b n : R) (s t : Nat → Nat) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (Tr : List Nat)

/-- the weight of the tree links -/
def Tf (u v : Vc R (dm nl m)) : R := K.mul n (sm K (fun i => ip K (xc K nl m u i) (xc K nl m v i)) Tr)
def Af (u v : Vc R (dm nl m)) : R := K.add (Bt K (bs K X) a b s t L P (i1 K nl m u) (i1 K nl m v)) (Tf K nl m n Tr u v)
def Cf (u v : Vc R (dm nl m)) : R := Bt K (bs K X) a b s t L P (i1 K nl m u) (i2 K nl m v)
def Df (u v : Vc R (dm nl m)) : R := K.add (Bt K (bs K X) a b s t L P (i2 K nl m u) (i2 K nl m v)) (Tf K nl m n Tr u v)

theorem lT : Lb K (VecSol.ad K _) (VecSol.ng K _) (VecSol.sc K _) (ze K _) (Tf K nl m n Tr) :=
  StepPt.lb_mu K n {
    bi := {
      sy := fun u v => CellLoss.sm_cg K _ _ (fun i => ip_sy K _ _) Tr
      ar := fun u v w => by
        rw [← CellLoss.sm_ad]
        exact CellLoss.sm_cg K _ _ (fun i => by rw [xc_ad, ip_ad]) Tr
      nr := fun u v => by
        rw [← FormBase.sm_ng]
        exact CellLoss.sm_cg K _ _ (fun i => by rw [xc_ng, ip_ng]) Tr }
    sr := fun c u v => by
      rw [← CellLoss.sm_sc]
      exact CellLoss.sm_cg K _ _ (fun i => by rw [xc_sc, ip_sc]) Tr
    zr := fun u => by
      have e : ∀ q : H4 R, ip K q (z0 K) = K.zero := fun q => by
        have h := ip_sc K q (z0 K) K.zero
        rw [z_sc] at h
        rw [h]
        generalize ip K q (z0 K) = y
        lib_ring
      refine (CellLoss.sm_cg K _ (fun _ => K.mul K.zero K.zero) (fun i => ?_) Tr).trans ?_
      · rw [xc_ze, e]
        lib_ring
      · rw [CellLoss.sm_sc]
        generalize sm K (fun _ => K.zero) Tr = y
        lib_ring }

theorem lA : Lb K (VecSol.ad K _) (VecSol.ng K _) (VecSol.sc K _) (ze K _) (Af K nl m X a b n s t L P Tr) :=
  lb_ad (StepPt.lbi K (bs K X) a b s t L P (i1 K nl m) (li1 K nl m)) (lT K nl m n Tr)
theorem lD : Lb K (VecSol.ad K _) (VecSol.ng K _) (VecSol.sc K _) (ze K _) (Df K nl m X a b n s t L P Tr) :=
  lb_ad (StepPt.lbi K (bs K X) a b s t L P (i2 K nl m) (li2 K nl m)) (lT K nl m n Tr)
theorem lC : Bl K (VecSol.ad K _) (VecSol.ng K _) (VecSol.sc K _) (ze K _) (Cf K nl m X a b s t L P) :=
  StepPt.bli K (bs K X) a b s t L P (i1 K nl m) (i2 K nl m) (li1 K nl m) (li2 K nl m)

variable (a0 : O.le K.zero a) (b0 : O.le K.zero b) (n0 : O.le K.zero n)

include n0 in
theorem t_nn (u : Vc R (dm nl m)) : O.le K.zero (Tf K nl m n Tr u u) :=
  O.mul_nonneg _ _ n0 (GaussSum.sm_nn K O _ Tr (fun i _ => by
    show O.le K.zero (ip K (xc K nl m u i) (xc K nl m u i))
    rw [ip_qn]
    exact qn0 K O _))

include a0 b0 n0 in
/-- **the step is ≥ 0** -/
theorem qf0 (u v : Vc R (dm nl m)) : O.le K.zero (GenSwap.q K (Af K nl m X a b n s t L P Tr) (Cf K nl m X a b s t L P) (Df K nl m X a b n s t L P Tr) u v) := by
  have h1 : O.le K.zero (K.add (K.add (Bt K (bs K X) a b s t L P (i1 K nl m u) (i1 K nl m u)) (FormSwap.tw K (Bt K (bs K X) a b s t L P (i1 K nl m u) (i2 K nl m v)))) (Bt K (bs K X) a b s t L P (i2 K nl m v) (i2 K nl m v))) :=
    StepPt.q_nn K O (bs K X) a b s t L P (i1 K nl m) (i2 K nl m) a0 b0 u v
  refine of_cert K O _ _ _ (nn_add K O _ _ h1 (nn_add K O _ _ (t_nn K O nl m n Tr n0 u) (t_nn K O nl m n Tr n0 v))) ?_
  unfold GenSwap.q Af Cf Df
  generalize Tf K nl m n Tr u u = x1
  generalize Tf K nl m n Tr v v = x2
  generalize Bt K (bs K X) a b s t L P (i1 K nl m u) (i1 K nl m u) = x3
  generalize Bt K (bs K X) a b s t L P (i1 K nl m u) (i2 K nl m v) = x4
  generalize Bt K (bs K X) a b s t L P (i2 K nl m v) (i2 K nl m v) = x5
  unfold FormSwap.tw
  lib_ring

include a0 b0 n0 in
theorem d_nn (u : Vc R (dm nl m)) : O.le K.zero (Df K nl m X a b n s t L P Tr u u) :=
  nn_add K O _ _ (StepPt.bt_nn K O (bs K X) a b s t L P a0 b0 _) (t_nn K O nl m n Tr n0 u)

theorem ubs (uX : ∀ l, qn K (X l) = K.one) : ∀ i, qn K (bs K X i) = K.one
  | Sum.inl _ => by
    show qn K (qo K) = K.one
    dsimp only [qn, nr, dot, qo]
    lib_ring
  | Sum.inr (Sum.inl l) => uX l
  | Sum.inr (Sum.inr l) => uX l

theorem pv_z (d : Nat) (u : Vc R d) (j : Nat) (h : pv K d u j = z0 K) : co K d u (th j) = K.zero ∧ co K d u (th j + 1) = K.zero ∧ co K d u (th j + 2) = K.zero :=
  ⟨congrArg (fun q => q.v.x) h, congrArg (fun q => q.v.y) h, congrArg (fun q => q.v.z) h⟩

variable (rt : Rt K O) (uX : ∀ l, qn K (X l) = K.one) (ia i' : R) (ia0 : O.le K.zero ia) (in0 : O.le K.zero i') (ha : K.mul ia a = K.one) (hn : K.mul i' n = K.one)
  (hL : ∀ l, l ∈ L → s l ≤ m ∧ t l ≤ m) (cL : ∀ l, l < nl → l ∈ L) (hT : ∀ i, i < m → i ∈ L ∧ i ∈ Tr) (H : ∀ i, i < m → Lf (s i) (t i) i)

include a0 b0 n0 rt uX ia0 in0 ha hn hL cL hT H in
/-- **the form of the second point is definite** -/
theorem dfD (v : Vc R (dm nl m)) (z : Df K nl m X a b n s t L P Tr v v = K.zero) : v = ze K _ := by
  have hr : hc K nl m v m = z0 K := by
    unfold hc pv
    rw [co_out K (dm nl m) v (th (nl + m)) (Nat.le_refl _), co_out K (dm nl m) v (th (nl + m) + 1) (Nat.le_succ _), co_out K (dm nl m) v (th (nl + m) + 2) (Nat.le_add_right _ 2)]
    rfl
  have B0 : ∀ Q, O.le K.zero (FormBase.B K (bs K X) Q (i2 K nl m v) (i2 K nl m v)) := fun Q => FormBase.nn K O _ Q _
  have w := StepZero.dfn K O rt (bs K X) (ubs K X uX) (hc K nl m v) (xc K nl m v) s t m hr a n ia i' a0 n0 ia0 in0 ha hn L hL Tr hT H
    (K.mul b (K.add (FormBase.B K (bs K X) (P.map px) (i2 K nl m v) (i2 K nl m v)) (FormBase.B K (bs K X) (P.map py) (i2 K nl m v) (i2 K nl m v))))
    (O.mul_nonneg _ _ b0 (nn_add K O _ _ (B0 _) (B0 _))) (R2aAbs.leq K O _ _ (by
      refine Eq.trans ?_ z
      have e1 : ∀ L : List Nat, sm K (fun l => qn K (StepZero.Tc K (bs K X) (hc K nl m v) (xc K nl m v) s t l)) L = FormBase.B K (bs K X) (L.map (tq s t)) (i2 K nl m v) (i2 K nl m v) := fun L => by
        induction L with
        | nil => rfl
        | cons l L ih =>
          show K.add (qn K (StepZero.Tc K (bs K X) (hc K nl m v) (xc K nl m v) s t l)) _ = K.add (ip K (lq K (bs K X) (i2 K nl m v) (tq s t l)) (lq K (bs K X) (i2 K nl m v) (tq s t l))) (FormBase.B K (bs K X) (L.map (tq s t)) (i2 K nl m v) (i2 K nl m v))
          rw [ip_qn, ← ih]
          rfl
      have e2 : sm K (fun i => qn K (xc K nl m v i)) Tr = sm K (fun i => ip K (xc K nl m v i) (xc K nl m v i)) Tr := CellLoss.sm_cg K _ _ (fun i => (ip_qn K _).symm) Tr
      rw [e1, e2]
      rfl))
  refine co_ext K _ v (th_all K _ (nl + m) (fun j hj => pv_z K _ v j ?_))
  cases Nat.lt_or_ge j nl with
  | inl g =>
    have e := w.2 j (cL j g)
    unfold xc at e
    rw [bl_t j nl g] at e
    exact e
  | inr g =>
    obtain ⟨i, hi⟩ := ConcHalf.le_ex nl j g
    rw [hi] at hj ⊢
    exact w.1 i (Nat.le_of_lt (Nat.lt_of_add_lt_add_left hj))

include a0 b0 n0 rt uX ia0 in0 ha hn hL cL hT H in
/-- **classical paths of the lattice** -/
theorem cls (h10 : K.one ≠ K.zero) (inv : ∀ a : R, a ≠ K.zero → ∃ c, K.mul a c = K.one) (N : Nat) (δ : Vc R (dm nl m)) :
    ∃ h : Nat → Vc R (dm nl m), h 0 = δ ∧ (∀ k, h (N + 1 + k) = ze K _) ∧
      ∀ k j, k + j + 1 = N → E3 K (Af K nl m X a b n s t L P Tr) (Cf K nl m X a b s t L P) (Df K nl m X a b n s t L P Tr) (h k) (h (k + 1)) (h (k + 2)) :=
  VecGen.path K O h10 inv _ _ _ _ (lA K nl m X a b n s t L P Tr) (lD K nl m X a b n s t L P Tr) (lC K nl m X a b s t L P) (qf0 K O nl m X a b n s t L P Tr a0 b0 n0)
    (d_nn K O nl m X a b n s t L P Tr a0 b0 n0) (fun x _ _ z => dfD K O nl m X a b n s t L P Tr a0 b0 n0 rt uX ia i' ia0 in0 ha hn hL cL hT H x z) N δ
end

end BoxPt
#print axioms BoxPt.bl_t
#print axioms BoxPt.th_mo
#print axioms BoxPt.co_ng
#print axioms BoxPt.co_out
#print axioms BoxPt.co_ext
#print axioms BoxPt.th_all
#print axioms BoxPt.pv_ad
#print axioms BoxPt.pv_ng
#print axioms BoxPt.pv_sc
#print axioms BoxPt.pv_ze
#print axioms BoxPt.z_ad
#print axioms BoxPt.z_ng
#print axioms BoxPt.z_sc
#print axioms BoxPt.xc_ad
#print axioms BoxPt.xc_ng
#print axioms BoxPt.xc_sc
#print axioms BoxPt.xc_ze
#print axioms BoxPt.li1
#print axioms BoxPt.li2
#print axioms BoxPt.lT
#print axioms BoxPt.lA
#print axioms BoxPt.lD
#print axioms BoxPt.lC
#print axioms BoxPt.t_nn
#print axioms BoxPt.qf0
#print axioms BoxPt.d_nn
#print axioms BoxPt.ubs
#print axioms BoxPt.pv_z
#print axioms BoxPt.dfD
#print axioms BoxPt.cls
