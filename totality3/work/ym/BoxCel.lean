/-
  ym/BoxCel — T45, CL1-b3 (Band0, region of BandP, step 47m-10g): the loss of the box from the comparison on cells.
    thr      the power of the order a + (m + a + 1) + 1 of a symmetric kernel in three parts, over a finite weighted sum
    lossP    the comparison ym/FibCel.Cmp for the power of the order a bounds the loss of that power
    u_nn     the normalised values of the kernel of the box are ≥ 0 at all large orders of truncation
    box      **the comparison Cmp for the first a + 1 steps of the box, on N cells and with mean B, gives
             ((1 - k B) TN(n))² ≤ c⁴ N TN(2 n + 1), n = a + (m + a + 1) + 1, k c = 1**, TN the normalised trace of ym/LossOrd (n + 1 steps)
  No positivity is assumed any more; the comparison Cmp itself is a hypothesis and OPEN for the box.
  Lean 4 core only, no axioms.
-/
import ym.FibCel
import ym.LossOrd

namespace BoxCel

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP HaarGenI
open UVRec (to_sub of_sub of_cert nn_add)
open YMChain (Pos)
open GaussSum CellLoss GroupMv PairCube CubeMono PolyInv SliceGp PushProd LinkInv GaugeAct TrunStep SliceLoss HaarSum KerSum
open SU2Char (cN)
open ChiExp (Exa)
open BoxKer (Tr)
open SliceTree (sL tL Lb Pb)
open StepVal (Kn Mg step2 ex_ge)
open ExpGain (ex)
open LossOrd (TN U)
open FibOne (mk3)

section
variable {R : Type} (K : DetChain.CRing R) (O : YMChain.ORing K) {A : Type} (w : A → R) (l : List A) (V : A → A → R)

/-- the middle part with the weights -/
def Md (m : Nat) (z z' : A) : R := K.mul (K.mul (w z) (pow K w V l m z z')) (w z')

/-- **the power in three parts** -/
theorem thr (sV : ∀ x y, V x y = V y x) (a m : Nat) (x y : A) :
    pow K w V l (a + (m + a + 1) + 1) x y = mk3 K l (Md K w l V m) (pow K w V l a x) (pow K w V l a y) := by
  rw [PowSym.sg K w l V (m + a + 1) a x y]
  refine sm_cg K _ _ (fun z => ?_) l
  dsimp only
  rw [PowSym.sg K w l V a m z y]
  refine Eq.trans ?_ ((sm_sc K (K.mul (w z) (pow K w V l a x z)) (fun z' => K.mul (w z') (K.mul (pow K w V l m z z') (pow K w V l a z' y))) l).symm.trans
    (sm_cg K _ _ (fun z' => ?_) l))
  · show K.mul (w z) (K.mul (pow K w V l a x z) (sm K (fun z' => K.mul (w z') (K.mul (pow K w V l m z z') (pow K w V l a z' y))) l)) = _
    generalize sm K (fun z' => K.mul (w z') (K.mul (pow K w V l m z z') (pow K w V l a z' y))) l = s
    generalize w z = r
    generalize pow K w V l a x z = r'
    lib_ring
  · rw [PowSym.sy K w l V sV a z' y]
    show K.mul (K.mul (w z) (pow K w V l a x z)) (K.mul (w z') (K.mul (pow K w V l m z z') (pow K w V l a y z'))) =
      K.mul (K.mul (pow K w V l a x z) (K.mul (K.mul (w z) (pow K w V l m z z')) (w z'))) (pow K w V l a y z')
    generalize w z = r1
    generalize w z' = r2
    generalize pow K w V l a x z = r3
    generalize pow K w V l m z z' = r4
    generalize pow K w V l a y z' = r5
    lib_ring

/-- the sum of squares as an iterated integral -/
theorem hs_I (P : A → A → R) : hs K w P l = I K w l (fun p => I K w l (fun q => K.mul (P p q) (P p q))) :=
  sm_cg K _ _ (fun x => by
    refine Eq.trans ?_ (sm_sc K (w x) (fun y => K.mul (w y) (K.mul (P x y) (P x y))) l)
    refine sm_cg K _ _ (fun y => ?_) l
    generalize K.mul (P x y) (P x y) = s
    generalize w x = r1
    generalize w y = r2
    lib_ring) l

/-- **the loss of a power from the comparison on cells** -/
theorem lossP (h1 : O.le K.zero K.one) (w0 : ∀ z, O.le K.zero (w z)) (V0 : ∀ x y, O.le K.zero (V x y)) (sV : ∀ x y, V x y = V y x) (a m : Nat)
    (L : List (List A)) (hL : BoxModes.li (fun c => c) L = l) (u W : List A → A → R) (G v : List A → A → A → R) (B : R)
    (H : FibCel.Cmp K O l (Md K w l V m) (pow K w V l a) w L u W G B) (c k : R) (c0 : O.le K.zero c) (k0 : O.le K.zero k)
    (hk : K.mul k c = K.one) (v0 : ∀ i y z, O.le K.zero (v i y z)) (hv : ∀ i y z, K.mul (v i y z) (K.add c (G i y z)) = K.one) (d1 : O.le (K.mul k B) K.one) :
    O.le (K.mul (K.mul (K.add K.one (K.neg (K.mul k B))) (I K w l (fun p => pow K w V l (a + (m + a + 1) + 1) p p)))
        (K.mul (K.add K.one (K.neg (K.mul k B))) (I K w l (fun p => pow K w V l (a + (m + a + 1) + 1) p p))))
      (K.mul (K.mul (K.mul (K.mul c c) (K.mul c c)) (cN K L.length))
        (I K w l (fun p => I K w l (fun q => K.mul (pow K w V l (a + (m + a + 1) + 1) p q) (pow K w V l (a + (m + a + 1) + 1) p q))))) := by
  have r := FibCel.main K O l (Md K w l V m) (pow K w V l a) w L h1
    (fun z z' => O.mul_nonneg _ _ (O.mul_nonneg _ _ (w0 z) (PathShift.pow_nn K O w V l w0 V0 m z z')) (w0 z')) (fun y z => PathShift.pow_nn K O w V l w0 V0 a y z) w0 u W G v B H c k c0 k0 hk v0 hv d1
  rw [hL, hs_I] at r
  have t : tr K w (fun y y' => mk3 K l (Md K w l V m) (pow K w V l a y) (pow K w V l a y')) l = I K w l (fun p => pow K w V l (a + (m + a + 1) + 1) p p) :=
    sm_cg K _ _ (fun p => congrArg (K.mul (w p)) (thr K w l V sV a m p p).symm) l
  have h : I K w l (fun p => I K w l (fun q => K.mul (mk3 K l (Md K w l V m) (pow K w V l a p) (pow K w V l a q)) (mk3 K l (Md K w l V m) (pow K w V l a p) (pow K w V l a q)))) =
      I K w l (fun p => I K w l (fun q => K.mul (pow K w V l (a + (m + a + 1) + 1) p q) (pow K w V l (a + (m + a + 1) + 1) p q))) :=
    I_cg K w l _ _ (fun p => I_cg K w l _ _ (fun q => by rw [thr K w l V sV a m p q]))
  rw [t, h] at r
  exact r
end

/-! ## the box -/

section
variable (L : Tr) (m : Nat) (hV : L.1 * L.2.1 * L.2.2 = m + 1) (g : Q) (hg : ratO.le ratR.zero g)

include hg in
theorem mg_nn : ratO.le ratR.zero (Mg L m g) :=
  nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ hg LimLe.two_pos.1) (CellPick.cn_nn (Lb L m).length))
    (ratO.mul_nonneg _ _ hg (nn_add ratR ratO _ _ (CellPick.cn_nn (Pb L m).length) (CellPick.cn_nn (Pb L m).length)))

include hV hg in
/-- **the values of the kernel of the box are ≥ 0** -/
theorem u_nn : ∃ N0, ∀ j, ∃ D0, ∀ D (w : Un ratR → Q) (l : List (Un ratR)), D0 ≤ D → (∀ u, ratO.le ratR.zero (w u)) → Exa w l D →
    ∀ x y : SliceGp.Cf ratR (m + m + 3 + m), ratO.le ratR.zero (U L m g (N0 + j) x y) := by
  obtain ⟨Ns, hs⟩ := step2 L m hV g hg
  refine ⟨Ns, fun j => ?_⟩
  obtain ⟨Ds, s1⟩ := hs j
  refine ⟨Ds, fun D w l hD w0 hx x y => ?_⟩
  have a0 : ratO.le ratR.zero (ratR.mul g (ratR.add ratR.one ratR.one)) := ratO.mul_nonneg _ _ hg LimLe.two_pos.1
  have c0 : Pos ratR ratO (ratR.mul (ratR.add ratR.one ratR.one) (ex (Ns + j) (Mg L m g))) :=
    HomPos.pos_mul _ _ LimLe.two_pos (BallMass.pos_up _ _ LimLe.one_pos (ex_ge (Ns + j) _ (mg_nn L m g hg)))
  have p : ratO.le ratR.zero (Wt (m + m + 3 + m) (m + 1) (sL L m) (tL L m) (ratR.mul g (ratR.add ratR.one ratR.one)) g (Lb L m) (Pb L m) (Ns + j) w l x y) :=
    I_nn ratR ratO _ _ (wn_nn w w0 (m + 1)) _ (fun t => ve_nn (m + m + 3 + m) _ g (Lb L m) (Pb L m) a0 hg _ _ _)
  refine LossOrd.can _ _ _ c0 (ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (DetChain.mul_zero ratR _)) (ratO.le_trans _ _ _ p
    (ratO.le_trans _ _ _ (s1 D w l hD w0 hx x y).1 (R2aAbs.leq ratR ratO _ _ (ratR.mul_assoc _ _ _).symm))))

include hV hg in
/-- **the loss of the box from the comparison on cells** -/
theorem box (a q : Nat) : ∃ N1, ∀ j, ∃ D0, ∀ D (w : Un ratR → Q) (l : List (Un ratR)), D0 ≤ D → (∀ u, ratO.le ratR.zero (w u)) → Exa w l D →
    ∀ (C : List (List (SliceGp.Cf ratR (m + m + 3 + m)))), BoxModes.li (fun c => c) C = ln l (m + m + 3 + m) →
    ∀ (u W : List (SliceGp.Cf ratR (m + m + 3 + m)) → SliceGp.Cf ratR (m + m + 3 + m) → Q)
      (G v : List (SliceGp.Cf ratR (m + m + 3 + m)) → SliceGp.Cf ratR (m + m + 3 + m) → SliceGp.Cf ratR (m + m + 3 + m) → Q) (B : Q),
    FibCel.Cmp ratR ratO (ln l (m + m + 3 + m)) (Md ratR (wn w (m + m + 3 + m)) (ln l (m + m + 3 + m)) (U L m g (N1 + j)) q)
      (pow ratR (wn w (m + m + 3 + m)) (U L m g (N1 + j)) (ln l (m + m + 3 + m)) a) (wn w (m + m + 3 + m)) C u W G B →
    ∀ (c k : Q), ratO.le ratR.zero c → ratO.le ratR.zero k → ratR.mul k c = ratR.one → (∀ i y z, ratO.le ratR.zero (v i y z)) →
    (∀ i y z, ratR.mul (v i y z) (ratR.add c (G i y z)) = ratR.one) → ratO.le (ratR.mul k B) ratR.one →
    ratO.le (ratR.mul (ratR.mul (ratR.add ratR.one (ratR.neg (ratR.mul k B))) (TN L g (N1 + j) (a + (q + a + 1) + 1)))
        (ratR.mul (ratR.add ratR.one (ratR.neg (ratR.mul k B))) (TN L g (N1 + j) (a + (q + a + 1) + 1))))
      (ratR.mul (ratR.mul (ratR.mul (ratR.mul c c) (ratR.mul c c)) (cN ratR C.length)) (TN L g (N1 + j) (a + (q + a + 1) + 1 + (a + (q + a + 1) + 1) + 1))) := by
  obtain ⟨N1, hu⟩ := u_nn L m hV g hg
  refine ⟨N1, fun j => ?_⟩
  obtain ⟨Du, u0⟩ := hu j
  generalize N1 + j = N at u0 ⊢
  generalize hn : a + (q + a + 1) + 1 = n
  obtain ⟨D1, n1⟩ := LossOrd.norm L m hV g N n
  obtain ⟨D2, n2⟩ := LossOrd.norm L m hV g N (n + n + 1)
  refine ⟨Du + (D1 + D2), fun D w l hD w0 hx C hC u W G v B H c k c0 k0 hk v0 hv d1 => ?_⟩
  have i1 : Du ≤ D := Nat.le_trans (Nat.le_add_right _ _) hD
  have i2 : D1 ≤ D := Nat.le_trans (Nat.le_trans (Nat.le_add_right D1 D2) (Nat.le_add_left _ _)) hD
  have i3 : D2 ≤ D := Nat.le_trans (Nat.le_trans (Nat.le_add_left D2 D1) (Nat.le_add_left _ _)) hD
  have r := lossP ratR ratO (wn w (m + m + 3 + m)) (ln l (m + m + 3 + m)) (U L m g N) (GaussPos.one_nn ratR ratO) (wn_nn w w0 (m + m + 3 + m)) (u0 D w l i1 w0 hx)
    (LossOrd.u_sy L m hV g N) a q C hC u W G v B H c k c0 k0 hk v0 hv d1
  rw [hn, LossOrd.hs_tr (wn w (m + m + 3 + m)) (ln l (m + m + 3 + m)) (U L m g N) n (LossOrd.u_sy L m hV g N), ← n1 D w l i2 hx, ← n2 D w l i3 hx] at r
  exact r
end

end BoxCel
#print axioms BoxCel.thr
#print axioms BoxCel.hs_I
#print axioms BoxCel.lossP
#print axioms BoxCel.mg_nn
#print axioms BoxCel.u_nn
#print axioms BoxCel.box
