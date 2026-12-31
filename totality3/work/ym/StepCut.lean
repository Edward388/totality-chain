/-
  ym/StepCut — T45, CL1-b3 (Band0, region of BandP, step 47m-12q): the kernel of the box cut at the energy of a step.
  A step is kept if its energy is at most D and the tree links of both slices have real part ≥ 0.
    te       the test a ≤ b for rational numbers
    tr_b     a tree link with |im|² ≤ D/n and real part ≥ 0 is within σ of 1, if 2 D ≤ n σ²
    move     **in a step which is kept every time link is within m (r + 2 σ) of 1 and every link of the slice moves by at most r + 2 m (r + 2 σ)**, if D ≤ a r²
    loc      **for a path of at most M such steps from a cell the cut at distance c from the base changes nothing**
  Lean 4 core only, no axioms.
-/
import ym.LocKern
import ym.KerPt

namespace StepCut

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open TwistGap (V3 H4 qn qm qc)
open SheetSum (qo)
open GaussSum CellLoss
open PlaqMove (Nb)
open SliceGp (Cf vl vl_un)
open EnBase (Cp E0 pt)
open GaugeNear (di)
open SU2Char (cN)
open ShiftNear (im)
open KerPt (tl)
open LocKern (al al_t Ne Vb)

/-- **the test for the order** -/
def te (a b : Q) : Bool :=
  match (sub ratR b a).num with
  | Int.ofNat _ => true
  | Int.negSucc _ => false
theorem te_1 (a b : Q) (h : te a b = true) : ratO.le a b := by
  show ∃ k : Nat, (sub ratR b a).num = (k : Int)
  unfold te at h
  cases e : (sub ratR b a).num with
  | ofNat k => exact ⟨k, rfl⟩
  | negSucc k =>
    rw [e] at h
    exact Bool.noConfusion h
theorem te_2 (a b : Q) (h : ratO.le a b) : te a b = true := by
  obtain ⟨k, e⟩ := (h : ∃ k : Nat, (sub ratR b a).num = (k : Int))
  unfold te
  rw [e]

/-- a common factor -/
theorem canc (x y c : Q) (c0 : ratO.le ratR.zero c) (cn : c ≠ ratR.zero) (h : ratO.le (ratR.mul c x) (ratR.mul c y)) : ratO.le x y := by
  refine ratO.pos_cancel x y c c0 cn ?_
  rw [ratR.mul_comm x c, ratR.mul_comm y c]
  exact h

/-- **a tree link** -/
theorem tr_b (u : H4 Q) (hu : qn ratR u = ratR.one) (hw : ratO.le ratR.zero u.w) (n D σ : Q) (n0 : ratO.le ratR.zero n) (nn : n ≠ ratR.zero) (σ0 : ratO.le ratR.zero σ)
    (h : ratO.le (ratR.mul n (qn ratR (im ratR u))) D) (hD : ratO.le (ratR.add D D) (ratR.mul n (ratR.mul σ σ))) : Nb ratR ratO (di ratR u (qo ratR)) σ := by
  refine ⟨σ0, canc _ _ n n0 nn (ratO.le_trans _ _ _ ?_ hD)⟩
  have w1 := (TrunStep.wb u hu).2
  have e1 : qn ratR (di ratR u (qo ratR)) = ratR.add (ratR.add ratR.one (ratR.neg u.w)) (ratR.add ratR.one (ratR.neg u.w)) := CurlMove.qn_m1 ratR u hu
  have e2 : qn ratR (im ratR u) = ratR.add ratR.one (ratR.neg (ratR.mul u.w u.w)) := by
    rw [← hu]
    dsimp only [qn, ShiftNear.im, TwistGap.nr, TwistGap.dot]
    lib_ring
  rw [e1]
  rw [e2] at h
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ h) (to_sub ratR ratO _ _ h)) (ratO.mul_nonneg _ _ n0 (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ hw w1) (ratO.mul_nonneg _ _ hw w1)))) ?_
  generalize u.w = w
  lib_ring

variable (nl m : Nat) (a b n : Q) (s t : Nat → Nat) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (D : Q)

/-- the steps which are kept -/
def ct (x y : Cp nl m) : Bool :=
  match te (E0 nl m a b n s t L P (tl m (fun i => i)) x y) D with
  | true => match al (fun i => te ratR.zero (vl ratR nl x.2 i).w) m with
    | true => al (fun i => te ratR.zero (vl ratR nl y.2 i).w) m
    | false => false
  | false => false

theorem ct_t (x y : Cp nl m) (h : ct nl m a b n s t L P D x y = true) :
    ratO.le (E0 nl m a b n s t L P (tl m (fun i => i)) x y) D ∧ (∀ i, i < m → ratO.le ratR.zero (vl ratR nl x.2 i).w) ∧ ∀ i, i < m → ratO.le ratR.zero (vl ratR nl y.2 i).w := by
  unfold ct at h
  cases q : te (E0 nl m a b n s t L P (tl m (fun i => i)) x y) D with
  | false =>
    rw [q] at h
    exact Bool.noConfusion h
  | true =>
    rw [q] at h
    cases q' : al (fun i => te ratR.zero (vl ratR nl x.2 i).w) m with
    | false =>
      rw [q'] at h
      exact Bool.noConfusion h
    | true =>
      rw [q'] at h
      exact ⟨te_1 _ _ q, fun i hi => te_1 _ _ (al_t _ m q' i hi), fun i hi => te_1 _ _ (al_t _ m h i hi)⟩

/-- **a kernel cut at the energy** -/
def kc (F : Cp nl m → Cp nl m → Q) (x y : Cp nl m) : Q :=
  match ct nl m a b n s t L P D x y with
  | true => F x y
  | false => ratR.zero

theorem kc_c (F : Cp nl m → Cp nl m → Q) (x y : Cp nl m) : kc nl m a b n s t L P D F x y = ratR.zero ∨ (ct nl m a b n s t L P D x y = true ∧ kc nl m a b n s t L P D F x y = F x y) := by
  unfold kc
  cases ct nl m a b n s t L P D x y with
  | false => exact Or.inl rfl
  | true => exact Or.inr ⟨rfl, rfl⟩

variable (a0 : ratO.le ratR.zero a) (an : a ≠ ratR.zero) (b0 : ratO.le ratR.zero b) (n0 : ratO.le ratR.zero n) (nn : n ≠ ratR.zero)
  (hs : ∀ i, i < m → s i = i) (ht : ∀ i, i < m → i < t i ∧ t i ≤ m) (hT : ∀ l, l ∈ L → s l ≤ m ∧ t l ≤ m) (hL : ∀ l, l < nl → l ∈ L) (hm : m ≤ nl)
  (r σ : Q) (r0 : ratO.le ratR.zero r) (σ0 : ratO.le ratR.zero σ) (hr : ratO.le D (ratR.mul a (ratR.mul r r))) (hσ : ratO.le (ratR.add D D) (ratR.mul n (ratR.mul σ σ)))

/-- the size of the time links -/
def Hh : Q := ratR.mul (cN ratR m) (ratR.add r (ratR.add σ σ))
/-- the size of the motion of a link -/
def Rh : Q := ratR.add r (ratR.add (Hh m r σ) (Hh m r σ))

include a0 an b0 n0 nn hs ht hT hL hm r0 σ0 hr hσ in
/-- **the links in a step which is kept** -/
theorem move (x y : Cp nl m) (h : ct nl m a b n s t L P D x y = true) :
    (∀ v, v ≤ m → Nb ratR ratO (di ratR (vl ratR m y.1 v) (qo ratR)) (Hh m r σ)) ∧ ∀ l, l < nl → Nb ratR ratO (di ratR (vl ratR nl x.2 l) (vl ratR nl y.2 l)) (Rh m r σ) := by
  obtain ⟨hE, wx, wy⟩ := ct_t nl m a b n s t L P D x y h
  have q0 := PlaqQuad.qn0 ratR ratO
  have tx : ∀ i, i < m → Nb ratR ratO (di ratR (vl ratR nl x.2 i) (qo ratR)) σ := fun i hi => by
    refine tr_b _ (vl_un ratR nl x.2 i) (wx i hi) n D σ n0 nn σ0 (ratO.le_trans _ _ _ ?_ (ratO.le_trans _ _ _ (NearStep.en_n nl m a b n s t L P (tl m (fun i => i)) a0 b0 n0 x y i (KerPt.mem_tl m (fun i => i) i hi)) hE)) hσ
    refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ n0 (q0 (im ratR (vl ratR nl y.2 i)))) ?_
    generalize qn ratR (im ratR (vl ratR nl y.2 i)) = u
    generalize qn ratR (im ratR (vl ratR nl x.2 i)) = v
    lib_ring
  have ty : ∀ i, i < m → Nb ratR ratO (di ratR (vl ratR nl y.2 i) (qo ratR)) σ := fun i hi => by
    refine tr_b _ (vl_un ratR nl y.2 i) (wy i hi) n D σ n0 nn σ0 (ratO.le_trans _ _ _ ?_ (ratO.le_trans _ _ _ (NearStep.en_n nl m a b n s t L P (tl m (fun i => i)) a0 b0 n0 x y i (KerPt.mem_tl m (fun i => i) i hi)) hE)) hσ
    refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ n0 (q0 (im ratR (vl ratR nl x.2 i)))) ?_
    generalize qn ratR (im ratR (vl ratR nl y.2 i)) = u
    generalize qn ratR (im ratR (vl ratR nl x.2 i)) = v
    lib_ring
  have tp : ∀ l, l ∈ L → Nb ratR ratO (di ratR (vl ratR nl x.2 l) (qm ratR (qm ratR (vl ratR m y.1 (s l)) (vl ratR nl y.2 l)) (qc ratR (vl ratR m y.1 (t l))))) r := fun l hl => by
    have e := NearStep.en_t nl m a b n s t L P (tl m (fun i => i)) a0 b0 n0 x y l hl
    rw [NearStep.df_t] at e
    exact ⟨r0, canc _ _ a a0 an (ratO.le_trans _ _ _ e (ratO.le_trans _ _ _ hE hr))⟩
  have rt := PolyLoss.rtQ
  have o1 := GaussPos.one_nn ratR ratO
  have hm1 : vl ratR m y.1 m = qo ratR := EnBase.vl_out m y.1 m (Nat.le_refl m)
  have hL' : ∀ i, i < m → i ∈ L := fun i hi => hL i (Nat.lt_of_lt_of_le hi hm)
  exact ⟨fun v hv => NearStep.nh ratR ratO rt o1 m s t hs ht L hL' (vl ratR m y.1) (vl ratR nl x.2) (vl ratR nl y.2) (vl_un ratR m y.1) hm1 r σ tp tx ty v hv r0 σ0,
    fun l hl => NearStep.near ratR ratO rt o1 m s t hs ht L hL' hT (vl ratR m y.1) (vl ratR nl x.2) (vl ratR nl y.2) (vl_un ratR m y.1) (vl_un ratR nl y.2) hm1 r σ tp tx ty r0 σ0 l (hL l hl)⟩

/-- the points after k steps from a cell of size c₀ at the base B -/
def Pk (B : Cf ratR nl) (c c0 : Q) (k : Nat) (x : Cp nl m) : Prop :=
  (∀ v, v < m → Nb ratR ratO (di ratR (vl ratR m x.1 v) (qo ratR)) c) ∧ ∀ l, l < nl → Nb ratR ratO (di ratR (vl ratR nl x.2 l) (vl ratR nl B l)) (ratR.add c0 (ratR.mul (cN ratR k) (Rh m r σ)))

include r0 σ0 in
theorem rh0 : ratO.le ratR.zero (Hh m r σ) ∧ ratO.le ratR.zero (Rh m r σ) := by
  have h := ratO.mul_nonneg _ _ (SU2CharExp.cN_nn ratR ratO (GaussPos.one_nn ratR ratO) m) (nn_add ratR ratO _ _ r0 (nn_add ratR ratO _ _ σ0 σ0))
  exact ⟨h, nn_add ratR ratO _ _ r0 (nn_add ratR ratO _ _ h h)⟩

include a0 an b0 n0 nn hs ht hT hL hm r0 σ0 hr hσ in
/-- **the paths from a cell** -/
theorem loc (F : Cp nl m → Cp nl m → Q) (B : Cf ratR nl) (c c0 : Q) (M : Nat) (hc : ratO.le (Hh m r σ) c) (hM : ratO.le (ratR.add c0 (ratR.mul (cN ratR M) (Rh m r σ))) c)
    (w : Cp nl m → Q) (ls : List (Cp nl m)) (k : Nat) (hk : k < M) (y z : Cp nl m) (hy : Pk nl m r σ B c c0 0 y) :
    pow ratR w (kc nl m a b n s t L P D F) ls k y z = pow ratR w (Vb nl m te (kc nl m a b n s t L P D F) c B) ls k y z := by
  have o1 := GaussPos.one_nn ratR ratO
  have R0 := (rh0 m r σ r0 σ0).2
  have ne : ∀ j x, j ≤ M → Pk nl m r σ B c c0 j x → Ne nl m c B x := fun j x hj hx => by
    refine ⟨fun v hv => (hx.1 v hv).2, fun l hl => ?_⟩
    have g := hx.2 l hl
    have q : ratO.le (ratR.add c0 (ratR.mul (cN ratR j) (Rh m r σ))) (ratR.add c0 (ratR.mul (cN ratR M) (Rh m r σ))) := by
      refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ (SU2CharExp.cN_mono ratR ratO o1 j M hj)) R0) ?_
      generalize cN ratR j = u
      generalize cN ratR M = v
      generalize Rh m r σ = z
      lib_ring
    exact (CurlMove.nb_mono ratR ratO _ _ _ g (ratO.le_trans _ _ _ q hM)).2
  refine LocKern.pw_loc ratR w ls _ _ (Pk nl m r σ B c c0) M (fun j x x' hj hx => ?_) k 0 y z (by rw [Nat.zero_add]; exact hk) hy
  cases kc_c nl m a b n s t L P D F x x' with
  | inl e =>
    refine ⟨?_, Or.inl e⟩
    cases LocKern.vb_c nl m te (kc nl m a b n s t L P D F) c B x x' with
    | inl g => rw [e, g]
    | inr g => exact g.2.symm
  | inr e =>
    obtain ⟨h1, h2⟩ := move nl m a b n s t L P D a0 an b0 n0 nn hs ht hT hL hm r σ r0 σ0 hr hσ x x' e.1
    have hx' : Pk nl m r σ B c c0 (j + 1) x' := by
      refine ⟨fun v hv => CurlMove.nb_mono ratR ratO _ _ _ (h1 v (Nat.le_of_lt hv)) hc, fun l hl => ?_⟩
      have g := NearStep.tri ratR ratO PolyLoss.rtQ _ _ _ _ _ (NearStep.nb_e ratR ratO (NearStep.di_s ratR (vl ratR nl x'.2 l) (vl ratR nl x.2 l)) (h2 l hl)) (hx.2 l hl)
      have q : ratR.add (Rh m r σ) (ratR.add c0 (ratR.mul (cN ratR j) (Rh m r σ))) = ratR.add c0 (ratR.mul (cN ratR (j + 1)) (Rh m r σ)) := by
        show _ = ratR.add c0 (ratR.mul (ratR.add ratR.one (cN ratR j)) (Rh m r σ))
        generalize cN ratR j = u
        generalize Rh m r σ = z
        lib_ring
      rw [q] at g
      exact g
    exact ⟨(LocKern.vb_e nl m te te_2 _ c B x x' (ne j x (Nat.le_of_lt hj) hx) (ne (j + 1) x' hj hx')).symm, Or.inr hx'⟩

end StepCut
#print axioms StepCut.te_1
#print axioms StepCut.te_2
#print axioms StepCut.canc
#print axioms StepCut.tr_b
#print axioms StepCut.ct_t
#print axioms StepCut.kc_c
#print axioms StepCut.move
#print axioms StepCut.rh0
#print axioms StepCut.loc
