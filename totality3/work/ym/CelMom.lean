/-
  ym/CelMom — T45, CL1-b3 (Band0, region of BandP, step 47m-10h): the mean condition of the comparison on cells becomes a moment at one time.
  The ratio is taken of the form G(y,z) = f(y) + f(z).
    third    the closed paths with a factor f at the time after a + 1 steps: by the translation of time this is the sum with f at the starting point
    mom      **the mean of G over the closed paths at both times is four times the sum Σ w(y) f(y) V^(n+1)(y,y)**
    Pw       the pointwise comparison of the first steps on the cells: u_c(y) W_c(z) ≤ V^(a+1)(y,z) ≤ (f(y) + f(z)) u_c(y) W_c(z)
    box      **for the box: Pw on N cells and Σ w f V^(n+1)(y,y) ≤ b Σ w V^(n+1)(y,y) give TN(n)² ≤ 4 (8 b)⁴ N TN(2 n + 1)**, all constants chosen
  So what is left for BandP is Pw and the mean of f at one time in the measure of the box itself, both OPEN.
  Lean 4 core only, no axioms.
-/
import ym.BoxCel

namespace CelMom

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP HaarGenI
open UVRec (to_sub of_sub of_cert nn_add)
open YMChain (Pos)
open GaussSum CellLoss GroupMv PairCube CubeMono PolyInv SliceGp PushProd LinkInv GaugeAct TrunStep SliceLoss HaarSum KerSum
open SU2Char (cN)
open ChiExp (Exa)
open BoxKer (Tr)
open LossOrd (TN U)
open FibOne (mk3)
open BoxCel (Md)
open BoxModes (li)

section
variable {R : Type} (K : DetChain.CRing R) (O : YMChain.ORing K) {A : Type} (w : A → R) (l : List A) (V : A → A → R)

/-- the closed paths of n + 1 steps with f at the starting point -/
def T1 (f : A → R) (n : Nat) : R := I K w l (fun y => K.mul (f y) (pow K w V l n y y))

/-- a sum over the cells -/
theorem sm_li (g : A → R) : ∀ C : List (List A), sm K g (li (fun c => c) C) = sm K (fun c => sm K g c) C
  | [] => rfl
  | c :: C => by
    show sm K g (c ++ li (fun c => c) C) = K.add (sm K g c) (sm K (fun c => sm K g c) C)
    rw [← sm_li g C]
    exact sm_app K _ _ c

variable (sV : ∀ x y, V x y = V y x)

/-- the closed paths through y, z, z' -/
def X (a m : Nat) (y z z' : A) : R := K.mul (K.mul (pow K w V l a y z) (Md K w l V m z z')) (pow K w V l a y z')

include sV in
/-- **the factor at the later time** -/
theorem third (a m : Nat) (f : A → R) :
    sm K (fun y => K.mul (w y) (sm K (fun z => sm K (fun z' => K.mul (X K w l V a m y z z') (f z')) l) l)) l = T1 K w l V f (a + (m + a + 1) + 1) := by
  have e1 : ∀ y, sm K (fun z => sm K (fun z' => K.mul (X K w l V a m y z z') (f z')) l) l =
      I K w l (fun z' => K.mul (K.mul (pow K w V l a y z') (f z')) (pow K w V l (a + m + 1) y z')) := fun y => by
    refine Eq.trans (b := I K w l (fun z => I K w l (fun z' => K.mul (K.mul (pow K w V l a y z') (f z')) (K.mul (pow K w V l a y z) (pow K w V l m z z'))))) ?_ ?_
    · refine sm_cg K _ _ (fun z => ?_) l
      refine Eq.trans ?_ (sm_sc K (w z) (fun z' => K.mul (w z') (K.mul (K.mul (pow K w V l a y z') (f z')) (K.mul (pow K w V l a y z) (pow K w V l m z z')))) l)
      refine sm_cg K _ _ (fun z' => ?_) l
      show K.mul (K.mul (K.mul (pow K w V l a y z) (K.mul (K.mul (w z) (pow K w V l m z z')) (w z'))) (pow K w V l a y z')) (f z') = _
      generalize pow K w V l a y z = x1
      generalize pow K w V l m z z' = x2
      generalize pow K w V l a y z' = x3
      generalize f z' = x4
      generalize w z = x5
      generalize w z' = x6
      lib_ring
    · refine (I_sw K w l (fun z z' => K.mul (K.mul (pow K w V l a y z') (f z')) (K.mul (pow K w V l a y z) (pow K w V l m z z')))).trans ?_
      refine I_cg K w l _ _ (fun z' => ?_)
      rw [I_c, ← PowSym.sg K w l V m a y z']
  refine (sm_cg K _ (fun y => K.mul (w y) (I K w l (fun z' => K.mul (K.mul (pow K w V l a y z') (f z')) (pow K w V l (a + m + 1) y z')))) (fun y => congrArg (K.mul (w y)) (e1 y)) l).trans ?_
  refine (I_sw K w l (fun y z' => K.mul (K.mul (pow K w V l a y z') (f z')) (pow K w V l (a + m + 1) y z'))).trans ?_
  refine I_cg K w l _ _ (fun z' => ?_)
  have e2 : ∀ y, K.mul (K.mul (pow K w V l a y z') (f z')) (pow K w V l (a + m + 1) y z') = K.mul (f z') (K.mul (pow K w V l a z' y) (pow K w V l (a + m + 1) y z')) := fun y => by
    rw [PowSym.sy K w l V sV a z' y]
    generalize pow K w V l a y z' = x1
    generalize pow K w V l (a + m + 1) y z' = x2
    generalize f z' = x3
    lib_ring
  rw [I_cg K w l _ _ e2, I_c, ← PowSym.sg K w l V (a + m + 1) a z' z', show a + (a + m + 1) + 1 = a + (m + a + 1) + 1 by lib_nat]

theorem md_sy (m : Nat) (sV : ∀ x y, V x y = V y x) (z z' : A) : Md K w l V m z z' = Md K w l V m z' z := by
  unfold Md
  rw [PowSym.sy K w l V sV m z z']
  generalize pow K w V l m z' z = x1
  generalize w z = x2
  generalize w z' = x3
  lib_ring

include sV in
/-- **the mean at two times is a moment at one time** -/
theorem mom (a m : Nat) (f : A → R) :
    sm K (fun y => K.mul (w y) (FibAve.gm K l (Md K w l V m) (pow K w V l a) (fun y z => K.add (f y) (f z)) y)) l =
      K.add (K.add (T1 K w l V f (a + (m + a + 1) + 1)) (T1 K w l V f (a + (m + a + 1) + 1))) (K.add (T1 K w l V f (a + (m + a + 1) + 1)) (T1 K w l V f (a + (m + a + 1) + 1))) := by
  have e : ∀ y, FibAve.gm K l (Md K w l V m) (pow K w V l a) (fun y z => K.add (f y) (f z)) y =
      K.add (K.add (K.mul (f y) (pow K w V l (a + (m + a + 1) + 1) y y)) (K.mul (f y) (pow K w V l (a + (m + a + 1) + 1) y y)))
        (K.add (sm K (fun z => sm K (fun z' => K.mul (X K w l V a m y z z') (f z')) l) l) (sm K (fun z => sm K (fun z' => K.mul (X K w l V a m y z z') (f z')) l) l)) := fun y => by
    have p1 : K.mul (f y) (pow K w V l (a + (m + a + 1) + 1) y y) = sm K (fun z => sm K (fun z' => K.mul (f y) (X K w l V a m y z z')) l) l := by
      rw [BoxCel.thr K w l V sV a m y y]
      refine (sm_sc K (f y) (fun z => sm K (fun z' => X K w l V a m y z z') l) l).symm.trans ?_
      exact sm_cg K _ _ (fun z => (sm_sc K (f y) (fun z' => X K w l V a m y z z') l).symm) l
    have p2 : sm K (fun z => sm K (fun z' => K.mul (X K w l V a m y z z') (f z')) l) l = sm K (fun z => sm K (fun z' => K.mul (X K w l V a m y z z') (f z)) l) l := by
      refine (FibPro.sw K (fun z z' => K.mul (X K w l V a m y z z') (f z')) l l).trans ?_
      refine sm_cg K _ _ (fun z => sm_cg K _ _ (fun z' => ?_) l) l
      show K.mul (K.mul (K.mul (pow K w V l a y z') (Md K w l V m z' z)) (pow K w V l a y z)) (f z) = K.mul (K.mul (K.mul (pow K w V l a y z) (Md K w l V m z z')) (pow K w V l a y z')) (f z)
      rw [md_sy K w l V m sV z' z]
      generalize pow K w V l a y z' = x1
      generalize pow K w V l a y z = x2
      generalize Md K w l V m z z' = x3
      generalize f z = x4
      lib_ring
    have s2 : ∀ F H : A → A → R, K.add (sm K (fun z => sm K (F z) l) l) (sm K (fun z => sm K (H z) l) l) = sm K (fun z => sm K (fun z' => K.add (F z z') (H z z')) l) l := fun F H => by
      rw [← sm_ad]
      exact sm_cg K _ _ (fun z => (sm_ad K (F z) (H z) l).symm) l
    have p3 : K.add (sm K (fun z => sm K (fun z' => K.mul (X K w l V a m y z z') (f z')) l) l) (sm K (fun z => sm K (fun z' => K.mul (X K w l V a m y z z') (f z')) l) l) =
        K.add (sm K (fun z => sm K (fun z' => K.mul (X K w l V a m y z z') (f z)) l) l) (sm K (fun z => sm K (fun z' => K.mul (X K w l V a m y z z') (f z')) l) l) :=
      congrArg (fun s => K.add s (sm K (fun z => sm K (fun z' => K.mul (X K w l V a m y z z') (f z')) l) l)) p2
    rw [p3, p1, s2, s2, s2]
    refine sm_cg K _ _ (fun z => sm_cg K _ _ (fun z' => ?_) l) l
    show K.mul (X K w l V a m y z z') (K.add (K.add (f y) (f z)) (K.add (f y) (f z'))) = _
    generalize X K w l V a m y z z' = x1
    generalize f y = x2
    generalize f z = x3
    generalize f z' = x4
    lib_ring
  have q := third K w l V sV a m f
  generalize hn : a + (m + a + 1) + 1 = n at e q ⊢
  refine Eq.trans (b := K.add (K.add (T1 K w l V f n) (T1 K w l V f n))
    (K.add (sm K (fun y => K.mul (w y) (sm K (fun z => sm K (fun z' => K.mul (X K w l V a m y z z') (f z')) l) l)) l)
      (sm K (fun y => K.mul (w y) (sm K (fun z => sm K (fun z' => K.mul (X K w l V a m y z z') (f z')) l) l)) l))) ?_ (by rw [q])
  unfold T1 I
  rw [← sm_ad, ← sm_ad, ← sm_ad]
  refine sm_cg K _ _ (fun y => ?_) l
  dsimp only
  rw [e y]
  generalize sm K (fun z => sm K (fun z' => K.mul (X K w l V a m y z z') (f z')) l) l = x1
  generalize K.mul (f y) (pow K w V l n y y) = x2
  generalize w y = x3
  lib_ring

/-- **the pointwise comparison on the cells (open for the box)** -/
def Pw (a : Nat) (C : List (List A)) (u W : List A → A → R) (f : A → R) : Prop :=
  (∀ c y, O.le K.zero (u c y)) ∧ (∀ c z, O.le K.zero (W c z)) ∧ (∀ y, O.le K.zero (f y)) ∧
  ∀ c, c ∈ C → ∀ y, y ∈ c → ∀ z, O.le (K.mul (u c y) (W c z)) (pow K w V l a y z) ∧
    O.le (pow K w V l a y z) (K.mul (K.add (f y) (f z)) (K.mul (u c y) (W c z)))

include sV in
/-- the comparison of ym/FibCel -/
theorem cmp (a m : Nat) (C : List (List A)) (hC : li (fun c => c) C = l) (u W : List A → A → R) (f : A → R) (H : Pw K O w l V a C u W f) (b : R)
    (hb : O.le (T1 K w l V f (a + (m + a + 1) + 1)) (K.mul b (I K w l (fun p => pow K w V l (a + (m + a + 1) + 1) p p)))) :
    FibCel.Cmp K O l (Md K w l V m) (pow K w V l a) w C u W (fun _ y z => K.add (f y) (f z)) (K.add (K.add b b) (K.add b b)) := by
  obtain ⟨u0, W0, f0, h⟩ := H
  refine ⟨⟨u0, W0, fun _ y z => nn_add K O _ _ (f0 y) (f0 z)⟩, h, ?_⟩
  rw [← sm_li K (fun y => K.mul (w y) (FibAve.gm K l (Md K w l V m) (pow K w V l a) (fun y z => K.add (f y) (f z)) y)) C, hC, mom K w l V sV a m f]
  have t : tr K w (fun y y' => mk3 K l (Md K w l V m) (pow K w V l a y) (pow K w V l a y')) l = I K w l (fun p => pow K w V l (a + (m + a + 1) + 1) p p) :=
    sm_cg K _ _ (fun p => congrArg (K.mul (w p)) (BoxCel.thr K w l V sV a m p p).symm) l
  rw [t]
  have d := to_sub K O _ _ hb
  refine of_cert K O _ _ _ (nn_add K O _ _ (nn_add K O _ _ d d) (nn_add K O _ _ d d)) ?_
  generalize T1 K w l V f (a + (m + a + 1) + 1) = x1
  generalize I K w l (fun p => pow K w V l (a + (m + a + 1) + 1) p p) = x2
  lib_ring
end

/-! ## the box, with all constants chosen -/

/-- eight times -/
def e8 (b : Q) : Q := ratR.add (ratR.add (ratR.add b b) (ratR.add b b)) (ratR.add (ratR.add b b) (ratR.add b b))

theorem half_le (s t X : Q) (hs : ratR.add s s = ratR.one) (h : ratO.le (ratR.mul (ratR.mul s t) (ratR.mul s t)) X) : ratO.le (ratR.mul t t) (ratR.add (ratR.add X X) (ratR.add X X)) := by
  have d := to_sub ratR ratO _ _ h
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ d d) (nn_add ratR ratO _ _ d d)) ?_
  have e : ratR.mul t t = ratR.mul (ratR.mul (ratR.add s s) t) (ratR.mul (ratR.add s s) t) := by
    rw [hs]
    lib_ring
  rw [e]
  lib_ring

section
variable (L : Tr) (m : Nat) (hV : L.1 * L.2.1 * L.2.2 = m + 1) (g : Q) (hg : ratO.le ratR.zero g)

include hV hg in
/-- **the loss of the box from a pointwise comparison and a moment at one time** -/
theorem box (a q : Nat) : ∃ N1, ∀ j, ∃ D0, ∀ D (w : Un ratR → Q) (l : List (Un ratR)), D0 ≤ D → (∀ u, ratO.le ratR.zero (w u)) → Exa w l D →
    ∀ (C : List (List (SliceGp.Cf ratR (m + m + 3 + m)))), li (fun c => c) C = ln l (m + m + 3 + m) →
    ∀ (u W : List (SliceGp.Cf ratR (m + m + 3 + m)) → SliceGp.Cf ratR (m + m + 3 + m) → Q) (f : SliceGp.Cf ratR (m + m + 3 + m) → Q) (b : Q), Pos ratR ratO b →
    Pw ratR ratO (wn w (m + m + 3 + m)) (ln l (m + m + 3 + m)) (U L m g (N1 + j)) a C u W f →
    ratO.le (T1 ratR (wn w (m + m + 3 + m)) (ln l (m + m + 3 + m)) (U L m g (N1 + j)) f (a + (q + a + 1) + 1))
      (ratR.mul b (I ratR (wn w (m + m + 3 + m)) (ln l (m + m + 3 + m)) (fun p => pow ratR (wn w (m + m + 3 + m)) (U L m g (N1 + j)) (ln l (m + m + 3 + m)) (a + (q + a + 1) + 1) p p))) →
    ratO.le (ratR.mul (TN L g (N1 + j) (a + (q + a + 1) + 1)) (TN L g (N1 + j) (a + (q + a + 1) + 1)))
      (ratR.add
        (ratR.add (ratR.mul (ratR.mul (ratR.mul (ratR.mul (e8 b) (e8 b)) (ratR.mul (e8 b) (e8 b))) (cN ratR C.length)) (TN L g (N1 + j) (a + (q + a + 1) + 1 + (a + (q + a + 1) + 1) + 1)))
          (ratR.mul (ratR.mul (ratR.mul (ratR.mul (e8 b) (e8 b)) (ratR.mul (e8 b) (e8 b))) (cN ratR C.length)) (TN L g (N1 + j) (a + (q + a + 1) + 1 + (a + (q + a + 1) + 1) + 1))))
        (ratR.add (ratR.mul (ratR.mul (ratR.mul (ratR.mul (e8 b) (e8 b)) (ratR.mul (e8 b) (e8 b))) (cN ratR C.length)) (TN L g (N1 + j) (a + (q + a + 1) + 1 + (a + (q + a + 1) + 1) + 1)))
          (ratR.mul (ratR.mul (ratR.mul (ratR.mul (e8 b) (e8 b)) (ratR.mul (e8 b) (e8 b))) (cN ratR C.length)) (TN L g (N1 + j) (a + (q + a + 1) + 1 + (a + (q + a + 1) + 1) + 1))))) := by
  obtain ⟨N1, h⟩ := BoxCel.box L m hV g hg a q
  refine ⟨N1, fun j => ?_⟩
  obtain ⟨D0, h⟩ := h j
  refine ⟨D0, fun D w l hD w0 hx C hC u W f b hb H hm => ?_⟩
  have f0 := H.2.2.1
  have pa : ∀ x y, Pos ratR ratO x → ratO.le ratR.zero y → Pos ratR ratO (ratR.add x y) := fun x y hx hy =>
    BallMass.pos_up _ _ hx (of_cert ratR ratO _ _ _ hy (by lib_ring))
  have b2 := pa b b hb hb.1
  have b4 := pa _ _ b2 b2.1
  have p8 : Pos ratR ratO (e8 b) := pa _ _ b4 b4.1
  have inv : ∀ x, Pos ratR ratO x → ratR.mul (invQ x) x = ratR.one := fun x hx => (ratR.mul_comm _ _).trans (mul_invQ x hx.2)
  have hk := inv _ p8
  have hh : ratR.add (ratR.mul (invQ (e8 b)) (ratR.add (ratR.add b b) (ratR.add b b))) (ratR.mul (invQ (e8 b)) (ratR.add (ratR.add b b) (ratR.add b b))) = ratR.one := by
    refine Eq.trans ?_ hk
    show _ = ratR.mul (invQ (e8 b)) (ratR.add (ratR.add (ratR.add b b) (ratR.add b b)) (ratR.add (ratR.add b b) (ratR.add b b)))
    generalize invQ (e8 b) = x1
    lib_ring
  have s0 : ratO.le ratR.zero (ratR.mul (invQ (e8 b)) (ratR.add (ratR.add b b) (ratR.add b b))) := ratO.mul_nonneg _ _ (SphPos.inv_pos _ p8).1 b4.1
  have pg : ∀ y z, Pos ratR ratO (ratR.add (e8 b) (ratR.add (f y) (f z))) := fun y z => pa _ _ p8 (nn_add ratR ratO _ _ (f0 y) (f0 z))
  have r := h D w l hD w0 hx C hC u W (fun _ y z => ratR.add (f y) (f z)) (fun _ y z => invQ (ratR.add (e8 b) (ratR.add (f y) (f z)))) _
    (cmp ratR ratO (wn w (m + m + 3 + m)) (ln l (m + m + 3 + m)) (U L m g (N1 + j)) (LossOrd.u_sy L m hV g (N1 + j)) a q C hC u W f H b hm)
    (e8 b) (invQ (e8 b)) p8.1 (SphPos.inv_pos _ p8).1 hk (fun _ y z => (SphPos.inv_pos _ (pg y z)).1) (fun _ y z => inv _ (pg y z)) (by
      refine of_cert ratR ratO _ _ _ s0 ?_
      rw [← hh]
      lib_ring)
  generalize ratR.mul (invQ (e8 b)) (ratR.add (ratR.add b b) (ratR.add b b)) = s at hh r
  have e : ratR.add ratR.one (ratR.neg s) = s := by
    rw [← hh]
    lib_ring
  rw [e] at r
  exact half_le s _ _ hh r
end

end CelMom
#print axioms CelMom.sm_li
#print axioms CelMom.third
#print axioms CelMom.md_sy
#print axioms CelMom.mom
#print axioms CelMom.cmp
#print axioms CelMom.half_le
#print axioms CelMom.box
