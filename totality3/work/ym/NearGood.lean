/-
  ym/NearGood — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-16r): the loss of a slice from good values of the holonomies which
  are near to each other; no number in it contains the volume or the number of time steps except through C₀.
  Notation of ym/HolMean and ym/HolSup; X the largest value of the weight B, C = (48 (M+8)³)^j.
    flat, hol, slice1   as in ym/HolMean, but the inequality t(x) t(x') ≤ c h(x,x') is asked only for near pairs of good values; the pairs which are
              not near carry at most η X (Σ t)², and **2 C (η + 2 δ) ≤ 1** is enough
    slice     **(tr W^T)² ≤ 2 C₀ ρ κ² C Σ Σ W^T(p,q)² from HolMean.GoodHol at the values with t(x) ≥ δ times the mean**, when
              κ^(4 m(m−1)/2) ι² κ² C₀ ≤ ρ^m, ι μ δ ≥ 1 and 2 C (η + 2 δ) ≤ 1
  In ym/HolMean a pair which is not near was compared with h(x,x') ≥ 1, so η had to be smaller than an exponential of the coupling times the volume
  times the number of steps, and M was as large as that exponent.  Here η is a power of 1/C.
  What is left for Band0 along this route: GoodHol with C₀ uniform in the box, and the choice of the numbers.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.HolSup
import ym.GoodTr

namespace NearGood

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec TwistGap SheetSum GaussSum CellLoss PathShift PathMean TwoLoop CellPair GroupMv PairCube CubeMono PolyInv SliceGp PushProd LinkInv PolyMap PushPoly PolyLoss GaugeAct
open CellMean (pk)
open BoxLoss (Cw)
open WeightLow (mu1)
open FibLoss (dg ov tr_e hs_e)
open FarWeight (B B_pn)
open FlatLoss (join V' I_join pn_dg I_two)
open HolLoss (V0 Wp pn_joiny)
open GaugeFix (Tree)
open TrunStep SliceLoss
open SU2Char (cN)

open HolMean (gg gg1 Bad GoodHol)
open SlicePath (smb s1b)

section
variable (w : Un ratR → Q) (l : List (Un ratR))
variable (n j : Nat) (V : Cf ratR (n + j) → Cf ratR (n + j) → Q) (gd : Cf ratR j → Bool) (δ : Q)
/-- the condition at pairs of good values which are near -/
def NFib (θ : Q) (c : Q) : Prop := ∀ x x', gd x = true → gd x' = true → smb θ j ((cfG ratR j).mu x ((cfG ratR j).iv x')) = true →
  ratO.le (ratR.mul (dg ratR (wn w n) (ln l n) (V' n j V) x) (dg ratR (wn w n) (ln l n) (V' n j V) x')) (ratR.mul c (ov ratR (wn w n) (ln l n) (V' n j V) x x'))
/-- the weight of near pairs -/
def Bn (θ : Q) (M : Nat) (x x' : Cf ratR j) : Q := cond (smb θ j ((cfG ratR j).mu x ((cfG ratR j).iv x'))) (B M j 0 ((cfG ratR j).mu x ((cfG ratR j).iv x'))) ratR.zero

variable (D : Nat) (w1 : sm ratR w l = ratR.one) (w0 : ∀ u, ratO.le ratR.zero (w u))
  (hq : ∀ f, Pd D f → Ri ratR (unG ratR) w l f ∧ Li ratR (unG ratR) w l f) (hx : ChiExp.Exa w l D)
  (M E : Nat) (hD : (M + 2) + 3 * E + 9 ≤ D) (a : Nat) (hE : a + a ≤ E) (hE' : M + 11 + (a + a) ≤ E)
  (δ0 : ratO.le ratR.zero δ) (θ η : Q) (η0 : ratO.le ratR.zero η) (hf : ∀ g, smb θ j g = false → ratO.le (B M j 0 g) (ratR.mul η (pk (CellPick.pkM (M + 7)) j)))
  (hδ : ratO.le (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (pk (Cw M) j)) (ratR.add η (ratR.add δ δ))) ratR.one)

include w1 w0 hq hx hD hE hE' δ0 η0 hf hδ in
/-- **the loss with a weight on j links, good values only** -/
theorem flat (c : Q) (c0 : ratO.le ratR.zero c) (hV : PN a (n + j) (fun p => V p p)) (V00 : ∀ p, ratO.le ratR.zero (V p p))
    (F : NFib w l n j V gd θ c) (hB : Bad w l n j V gd δ) :
    ratO.le (ratR.mul (I ratR (wn w (n + j)) (ln l (n + j)) (fun p => V p p)) (I ratR (wn w (n + j)) (ln l (n + j)) (fun p => V p p)))
      (ratR.mul (ratR.mul (ratR.add c c) (pk (Cw M) j)) (I ratR (wn w (n + j)) (ln l (n + j)) (fun p => I ratR (wn w (n + j)) (ln l (n + j)) (fun q => ratR.mul (V p q) (V p q))))) := by
  have dP := pn_dg w l n j V a hV
  have lo := WeightLow.low2 w l D w1 w0 hq hx M E hD a hE j 0 _ dP
  have ED : E ≤ D := Nat.le_trans (by lib_nat_le) hD
  have cf := conf w l D hq j
  have sa := same ratR (cfG ratR j) (asC j) (wn w j) (ln l j) (B M j 0) (dg ratR (wn w n) (ln l n) (V' n j V)) (fun z => (cf _ (pn_le _ D (Nat.le_trans (Nat.le_trans (by lib_nat_le) hE') ED) j _
    (pn_mu ((M + 11) * 1) a j _ _ (pn_cmp (M + 11) 1 j _ _ (cm_mu 1 0 j _ _ (cm_id j) (cm_c 0 j _)) (B_pn M j 0)) (pn_cs a j _ _ dP)))).1)
  rw [← sa] at lo
  have H00 : ∀ x x', ratO.le ratR.zero (ov ratR (wn w n) (ln l n) (V' n j V) x x') := fun x x' =>
    I_nn ratR ratO _ _ (wn_nn w w0 n) _ (fun y => I_nn ratR ratO _ _ (wn_nn w w0 n) _ (fun y' => TwistGap.sq0 ratR ratO _))
  have X0 := BlockFib.pk_nn M j
  have T0 : ∀ x, ratO.le ratR.zero (dg ratR (wn w n) (ln l n) (V' n j V) x) := fun x => I_nn ratR ratO _ _ (wn_nn w w0 n) _ (fun _ => V00 _)
  have b0 : ∀ x x', ratO.le ratR.zero (Bn j θ M x x') := fun x x' => by
    unfold Bn
    cases smb θ j ((cfG ratR j).mu x ((cfG ratR j).iv x')) with
    | true => exact FarWeight.B_nn M j 0 _
    | false => exact ratO.le_refl _
  have bX : ∀ x x', ratO.le (Bn j θ M x x') (pk (CellPick.pkM (M + 7)) j) := fun x x' => by
    unfold Bn
    cases smb θ j ((cfG ratR j).mu x ((cfG ratR j).iv x')) with
    | true => exact BlockFib.B_pk M j 0 _
    | false => exact X0
  -- the pairs which are not near carry a small part
  have far : ∀ x x', ratO.le (ratR.mul (B M j 0 ((cfG ratR j).mu x ((cfG ratR j).iv x'))) (ratR.mul (dg ratR (wn w n) (ln l n) (V' n j V) x) (dg ratR (wn w n) (ln l n) (V' n j V) x')))
      (ratR.add (ratR.mul (Bn j θ M x x') (ratR.mul (dg ratR (wn w n) (ln l n) (V' n j V) x) (dg ratR (wn w n) (ln l n) (V' n j V) x')))
        (ratR.mul (ratR.mul η (pk (CellPick.pkM (M + 7)) j)) (ratR.mul (dg ratR (wn w n) (ln l n) (V' n j V) x) (dg ratR (wn w n) (ln l n) (V' n j V) x')))) := fun x x' => by
    have tt := ratO.mul_nonneg _ _ (T0 x) (T0 x')
    have r0 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ η0 X0) tt
    unfold Bn
    cases hs : smb θ j ((cfG ratR j).mu x ((cfG ratR j).iv x')) with
    | true =>
      refine of_cert ratR ratO _ _ _ r0 ?_
      show ratR.add (ratR.add (ratR.mul (B M j 0 ((cfG ratR j).mu x ((cfG ratR j).iv x'))) _) _) _ = _
      generalize B M j 0 ((cfG ratR j).mu x ((cfG ratR j).iv x')) = u
      generalize ratR.mul (dg ratR (wn w n) (ln l n) (V' n j V) x) (dg ratR (wn w n) (ln l n) (V' n j V) x') = y
      lib_ring
    | false =>
      refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ (hf _ hs)) tt) ?_
      show ratR.add (ratR.add (ratR.mul ratR.zero _) _) _ = _
      generalize B M j 0 ((cfG ratR j).mu x ((cfG ratR j).iv x')) = u
      generalize ratR.mul (dg ratR (wn w n) (ln l n) (V' n j V) x) (dg ratR (wn w n) (ln l n) (V' n j V) x') = y
      lib_ring
  have s := I_mo ratR ratO (wn w j) (ln l j) (wn_nn w w0 j) _ _ (fun x => I_mo ratR ratO (wn w j) (ln l j) (wn_nn w w0 j) _ _ (far x))
  have es : I ratR (wn w j) (ln l j) (fun x => I ratR (wn w j) (ln l j) (fun x' => ratR.add (ratR.mul (Bn j θ M x x') (ratR.mul (dg ratR (wn w n) (ln l n) (V' n j V) x) (dg ratR (wn w n) (ln l n) (V' n j V) x')))
        (ratR.mul (ratR.mul η (pk (CellPick.pkM (M + 7)) j)) (ratR.mul (dg ratR (wn w n) (ln l n) (V' n j V) x) (dg ratR (wn w n) (ln l n) (V' n j V) x'))))) =
      ratR.add (I ratR (wn w j) (ln l j) (fun x => I ratR (wn w j) (ln l j) (fun x' => ratR.mul (Bn j θ M x x') (ratR.mul (dg ratR (wn w n) (ln l n) (V' n j V) x) (dg ratR (wn w n) (ln l n) (V' n j V) x')))))
        (ratR.mul (ratR.mul η (pk (CellPick.pkM (M + 7)) j)) (ratR.mul (I ratR (wn w j) (ln l j) (dg ratR (wn w n) (ln l n) (V' n j V))) (I ratR (wn w j) (ln l j) (dg ratR (wn w n) (ln l n) (V' n j V))))) := by
    rw [BlockCS.sq ratR (wn w j) (ln l j), ← I_c ratR (wn w j) (ln l j) (ratR.mul η (pk (CellPick.pkM (M + 7)) j)), ← I_ad]
    refine I_cg ratR (wn w j) (ln l j) _ _ (fun x => ?_)
    rw [← I_c ratR (wn w j) (ln l j) (ratR.mul η (pk (CellPick.pkM (M + 7)) j)), ← I_ad]
  rw [es] at s
  have lo1 := ratO.le_trans _ _ _ lo s
  have lo2 : ratO.le (ratR.mul (ratR.add (pk (mu1 w l M) j) (ratR.neg (ratR.mul η (pk (CellPick.pkM (M + 7)) j)))) (ratR.mul (I ratR (wn w j) (ln l j) (dg ratR (wn w n) (ln l n) (V' n j V))) (I ratR (wn w j) (ln l j) (dg ratR (wn w n) (ln l n) (V' n j V)))))
      (I ratR (wn w j) (ln l j) (fun x => I ratR (wn w j) (ln l j) (fun x' => ratR.mul (Bn j θ M x x') (ratR.mul (dg ratR (wn w n) (ln l n) (V' n j V) x) (dg ratR (wn w n) (ln l n) (V' n j V) x'))))) := by
    refine of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ lo1) ?_
    generalize ratR.mul (I ratR (wn w j) (ln l j) (dg ratR (wn w n) (ln l n) (V' n j V))) (I ratR (wn w j) (ln l j) (dg ratR (wn w n) (ln l n) (V' n j V))) = y
    generalize pk (mu1 w l M) j = z
    generalize ratR.mul η (pk (CellPick.pkM (M + 7)) j) = u
    lib_ring
  have up := FibMean.loss ratR ratO (wn w j) (ln l j) (wn_nn w w0 j) (gg gd) (Bn j θ M) (gg1 gd)
    (pk (CellPick.pkM (M + 7)) j) (ratR.mul c (pk (CellPick.pkM (M + 7)) j)) _ δ X0 b0 bX
    (wn w n) (ln l n) (V' n j V) (wn_nn w w0 n) (fun p => V00 _) (fun x x' => by
      have r0 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ c0 X0) (H00 x x')
      unfold gg
      cases e : gd x with
      | false =>
        refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) r0
        generalize cond (gd x') ratR.one ratR.zero = y
        show ratR.mul (ratR.mul ratR.zero y) _ = _
        lib_ring
      | true =>
        cases e' : gd x' with
        | false =>
          refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) r0
          show ratR.mul (ratR.mul ratR.one ratR.zero) _ = _
          lib_ring
        | true =>
          unfold Bn
          cases hs : smb θ j ((cfG ratR j).mu x ((cfG ratR j).iv x')) with
          | false =>
            refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) r0
            show ratR.mul (ratR.mul ratR.one ratR.one) (ratR.mul ratR.zero _) = _
            lib_ring
          | true =>
            have f := F x x' e e' hs
            have p := ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ (BlockFib.B_pk M j 0 ((cfG ratR j).mu x ((cfG ratR j).iv x')))) (ratO.mul_nonneg _ _ (T0 x) (T0 x'))
            refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ p (ratO.mul_nonneg _ _ X0 (to_sub ratR ratO _ _ f))) ?_
            show ratR.add _ (ratR.neg (ratR.mul (ratR.mul ratR.one ratR.one) (ratR.mul (B M j 0 ((cfG ratR j).mu x ((cfG ratR j).iv x'))) _))) = _
            generalize B M j 0 ((cfG ratR j).mu x ((cfG ratR j).iv x')) = u
            generalize pk (CellPick.pkM (M + 7)) j = y
            generalize dg ratR (wn w n) (ln l n) (V' n j V) x = z
            generalize dg ratR (wn w n) (ln l n) (V' n j V) x' = z'
            generalize ov ratR (wn w n) (ln l n) (V' n j V) x x' = h
            lib_ring) hB lo2
  have t1 : I ratR (ww ratR (wn w j) (wn w n)) (px (ln l n) (ln l j)) (fun p => V' n j V p p) = I ratR (wn w (n + j)) (ln l (n + j)) (fun p => V p p) :=
    (I_two w l n j (fun p => V p p)).symm
  have t2 : I ratR (ww ratR (wn w j) (wn w n)) (px (ln l n) (ln l j)) (fun p => I ratR (ww ratR (wn w j) (wn w n)) (px (ln l n) (ln l j)) (fun q => ratR.mul (V' n j V p q) (V' n j V p q))) =
      I ratR (wn w (n + j)) (ln l (n + j)) (fun p => I ratR (wn w (n + j)) (ln l (n + j)) (fun q => ratR.mul (V p q) (V p q))) := by
    refine Eq.trans ?_ (I_two w l n j _).symm
    exact I_cg ratR _ _ _ _ (fun p => (I_two w l n j (fun q => ratR.mul (V (join n j p.1 p.2) q) (V (join n j p.1 p.2) q))).symm)
  rw [t1, t2] at up
  have H0 : ratO.le ratR.zero (I ratR (wn w (n + j)) (ln l (n + j)) (fun p => I ratR (wn w (n + j)) (ln l (n + j)) (fun q => ratR.mul (V p q) (V p q)))) :=
    I_nn ratR ratO _ _ (wn_nn w w0 _) _ (fun p => I_nn ratR ratO _ _ (wn_nn w w0 _) _ (fun q => TwistGap.sq0 ratR ratO _))
  have hM : M + 7 + 4 ≤ D := Nat.le_trans (Nat.le_trans (by lib_nat_le) (Nat.add_le_add_right (Nat.le_add_right (M + 2) (3 * E)) 9)) hD
  have pp : ratO.le ratR.zero (CellPick.pkM (M + 7)) := ratO.le_trans _ _ _ (CellPick.be_nn (M + 7) (unG ratR).on) (CellPick.be_pk (M + 7) _)
  have r := BoxLoss.pk_mo _ _ pp (BoxLoss.rat w l D hx M hM) j
  rw [BoxLoss.pk_mul] at r
  have m := BoxLoss.pk_p _ (BoxLoss.mu_pos w l D w0 hx M hM) j
  refine ratO.pos_cancel _ _ (pk (mu1 w l M) j) m.1 m.2 ?_
  generalize I ratR (wn w (n + j)) (ln l (n + j)) (fun p => V p p) = x1 at *
  generalize I ratR (wn w (n + j)) (ln l (n + j)) (fun p => I ratR (wn w (n + j)) (ln l (n + j)) (fun q => ratR.mul (V p q) (V p q))) = x2 at *
  generalize pk (mu1 w l M) j = x4 at *
  generalize pk (Cw M) j = x5 at *
  generalize pk (CellPick.pkM (M + 7)) j = x6 at *
  have q1 := TwistGap.sq0 ratR ratO x1
  have s1 := nn_add ratR ratO _ _ (to_sub ratR ratO _ _ up) (to_sub ratR ratO _ _ up)
  have s2 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (nn_add ratR ratO _ _ c0 c0) H0) (to_sub ratR ratO _ _ r)
  have s3 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (nn_add ratR ratO _ _ η0 (nn_add ratR ratO _ _ δ0 δ0)) q1) (to_sub ratR ratO _ _ r)
  have s4 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ m.1 q1) (to_sub ratR ratO _ _ hδ)
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ s1 s2) (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ s3 s3) s4)) ?_
  lib_ring
end

section
variable (w : Un ratR → Q) (l : List (Un ratR)) (D : Nat) (w1 : sm ratR w l = ratR.one) (w0 : ∀ u, ratO.le ratR.zero (w u))
  (hq : ∀ f, Pd D f → Ri ratR (unG ratR) w l f ∧ Li ratR (unG ratR) w l f) (hx : ChiExp.Exa w l D)
  (M E : Nat) (hD : (M + 2) + 3 * E + 9 ≤ D) (a : Nat) (hE : a + a + (a + a) ≤ E) (hE' : M + 11 + (a + a + (a + a)) ≤ E)
variable (v n j m : Nat) (s t : Nat → Nat) (T : Tree v m s t) (gd : Cf ratR j → Bool) (δ : Q)
  (δ0 : ratO.le ratR.zero δ) (θ η : Q) (η0 : ratO.le ratR.zero η) (hf : ∀ g, smb θ j g = false → ratO.le (B M j 0 g) (ratR.mul η (pk (CellPick.pkM (M + 7)) j)))
  (hδ : ratO.le (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (pk (Cw M) j)) (ratR.add η (ratR.add δ δ))) ratR.one)

include w1 w0 hq hx hD hE hE' T δ0 η0 hf hδ in
/-- **the assembly, good values only** -/
theorem hol (V : Cf ratR (n + j + m) → Cf ratR (n + j + m) → Q) (hV : TK a (n + j + m) V) (V00 : ∀ p, ratO.le ratR.zero (V p p))
    (H1 : ∀ h x y, V (ga v (n + j + m) s t h x) y = V x y) (H2 : ∀ h x y, V x (ga v (n + j + m) s t h y) = V x y) (c : Q) (c0 : ratO.le ratR.zero c)
    (F : NFib w l n j (V0 (n + j) m V) gd θ c) (hB : Bad w l n j (V0 (n + j) m V) gd δ) :
    ratO.le (ratR.mul (I ratR (wn w (n + j + m)) (ln l (n + j + m)) (fun p => V p p)) (I ratR (wn w (n + j + m)) (ln l (n + j + m)) (fun p => V p p)))
      (ratR.mul (ratR.mul (ratR.add c c) (pk (Cw M) j)) (I ratR (wn w (n + j + m)) (ln l (n + j + m)) (fun p => I ratR (wn w (n + j + m)) (ln l (n + j + m)) (fun q => ratR.mul (V p q) (V p q))))) := by
  have ED : a + a ≤ D := Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) hE) (Nat.le_trans (by lib_nat_le) hD)
  have dV := tk_d a (n + j + m) V hV
  have t1 := GaugeFix.fix v w l w1 D hq (n + j) m s t (fun p => V p p) T (pn_le (a + a) D ED _ _ dV) (fun h z => (H1 h z _).trans (H2 h z z))
  have t2 := GaugeFix.fix2 v w l w1 D hq (n + j) m s t T (fun p q => ratR.mul (V p q) (V p q))
    (fun y => pn_le (a + a) D ED _ _ (pn_mu a a _ _ _ (tk_x a _ V y hV) (tk_x a _ V y hV)))
    (fun x => pn_le (a + a) D ED _ _ (pn_mu a a _ _ _ (tk_y a _ V x hV) (tk_y a _ V x hV)))
    (fun h x y => by rw [H1]) (fun h x y => by rw [H2])
  rw [t1, t2]
  exact flat w l n j (V0 (n + j) m V) gd δ D w1 w0 hq hx M E hD (a + a) hE hE' δ0 θ η η0 hf hδ c c0 (pn_joiny (a + a) (n + j) m _ (fun p => V p p) dV) (fun p => V00 _) F hB
end

section
variable (v n j m : Nat) (s t : Nat → Nat) (a b : Q) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (N : Nat) (w1 : Un ratR → Q) (l1 : List (Un ratR)) (k M : Nat)
variable (gd : Cf ratR j → Bool) (δ : Q)
variable (hL : ∀ l, l ∈ L → l < n + j + m) (hP : ∀ p, p ∈ P → Cl (n + j + m) s t p) (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b)
  (w0 : ∀ u, ratO.le ratR.zero (w1 u)) (w11 : sm ratR w1 l1 = ratR.one)
  (E D : Nat) (hq : ∀ f, Pd D f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f) (hx : ChiExp.Exa w1 l1 D)
  (hE : M + 11 + 12 * dgr a b L P N ≤ E) (hE' : (n + j + m) * (dgr a b L P N * 2) ≤ E) (hD : (M + 2) + 3 * E + 9 ≤ D) (T : Tree v m s t)
  (δ0 : ratO.le ratR.zero δ) (θ η : Q) (η0 : ratO.le ratR.zero η) (hf : ∀ g, smb θ j g = false → ratO.le (B M j 0 g) (ratR.mul η (pk (CellPick.pkM (M + 7)) j)))
  (hδ : ratO.le (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (pk (Cw M) j)) (ratR.add η (ratR.add δ δ))) ratR.one)

include hL hP a0 b0 w0 w11 hq hx hE hE' hD T δ0 η0 hf hδ in
/-- the slice from the condition at pairs of good values -/
theorem slice1 (c : Q) (c0 : ratO.le ratR.zero c) (F : NFib w1 l1 n j (V0 (n + j) m (Wp v n j m s t a b L P N w1 l1 k)) gd θ c)
    (hB : Bad w1 l1 n j (V0 (n + j) m (Wp v n j m s t a b L P N w1 l1 k)) gd δ) :
    ratO.le (ratR.mul (I ratR (wn w1 (n + j + m)) (ln l1 (n + j + m)) (fun p => Wp v n j m s t a b L P N w1 l1 k p p)) (I ratR (wn w1 (n + j + m)) (ln l1 (n + j + m)) (fun p => Wp v n j m s t a b L P N w1 l1 k p p)))
      (ratR.mul (ratR.mul (ratR.add c c) (pk (Cw M) j)) (I ratR (wn w1 (n + j + m)) (ln l1 (n + j + m)) (fun p => I ratR (wn w1 (n + j + m)) (ln l1 (n + j + m)) (fun q =>
        ratR.mul (Wp v n j m s t a b L P N w1 l1 k p q) (Wp v n j m s t a b L P N w1 l1 k p q))))) := by
  have ED : E ≤ D := Nat.le_trans (by lib_nat_le) hD
  have hqE : ∀ f, Pd E f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f := fun f hf => hq f (pd_le E D ED f hf)
  have H := conf w1 l1 E hqE (n + j + m)
  have Hv := conf w1 l1 E hqE v
  have U := wn_one w1 l1 w11 v
  have h12 : 12 * dgr a b L P N ≤ E := Nat.le_trans (Nat.le_add_left _ _) hE
  have tV : TK (dgr a b L P N) (n + j + m) (Wp v n j m s t a b L P N w1 l1 k) :=
    tk_pow (n + j + m) (wn w1 (n + j + m)) (ln l1 (n + j + m)) (dgr a b L P N) _
      (SliceTK.tk_W (n + j + m) v s t _ _ (SliceTK.tk_po (n + j + m) 4 _ (SliceTK.tk_ax (n + j + m) a b L P) (cof (Mx a b L P) N)) (wn w1 v) (ln l1 v)) (k + k + 1)
  have S := SliceTK.sl (n + j + m) v s t a b L P hL hP (cof (Mx a b L P) N) (fun _ => ratR.one) 0 (pn_c 0 ratR.one _) (wn w1 (n + j + m)) (ln l1 (n + j + m)) E
    (Nat.le_trans (Nat.le_of_eq (Nat.zero_add _)) h12) H (wn w1 v) (ln l1 v) E hE' U Hv (k + k + 1)
  have H2 : ∀ h x y, Wp v n j m s t a b L P N w1 l1 k x (ga v (n + j + m) s t h y) = Wp v n j m s t a b L P N w1 l1 k x y := S.2.1
  have sy : ∀ x y, Wp v n j m s t a b L P N w1 l1 k x y = Wp v n j m s t a b L P N w1 l1 k y x :=
    (sm_pd (n + j + m) v s t a b L P hL hP a0 b0 N w1 l1 w0 w11 E hqE h12 hE' (k + k + 1)).1
  have H1 : ∀ h x y, Wp v n j m s t a b L P N w1 l1 k (ga v (n + j + m) s t h x) y = Wp v n j m s t a b L P N w1 l1 k x y := fun h x y =>
    (sy _ _).trans ((H2 h y x).trans (sy _ _))
  have W00 : ∀ p, ratO.le ratR.zero (Wp v n j m s t a b L P N w1 l1 k p p) := fun p => pow_nn ratR ratO _ _ _ (wn_nn w1 w0 _)
    (fun x y => I_nn ratR ratO _ _ (wn_nn w1 w0 v) _ (fun h => ve_nn _ a b L P a0 b0 N _ _)) (k + k + 1) p p
  exact hol w1 l1 D w11 w0 hq hx M E hD (dgr a b L P N) (Nat.le_trans (by lib_nat_le) h12) (Nat.le_trans (by lib_nat_le) hE) v n j m s t T gd δ δ0 θ η η0 hf hδ _ tV W00 H1 H2 c c0 F hB
end


section
variable (v n j m : Nat) (s t : Nat → Nat) (a b : Q) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (N d : Nat) (w1 : Un ratR → Q) (l1 : List (Un ratR)) (k : Nat)
variable (hL : ∀ l, l ∈ L → l < n + j + m) (hP : ∀ p, p ∈ P → Cl (n + j + m) s t p)
  (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b) (hN : ratO.le (ratR.mul (cN ratR 8) (Mx a b L P)) (cN ratR (N + 1)))
variable (w0 : ∀ u, ratO.le ratR.zero (w1 u)) (w11 : sm ratR w1 l1 = ratR.one)
  (E D M : Nat) (hq : ∀ f, Pd D f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f) (hx : ChiExp.Exa w1 l1 D)
  (hE : M + 11 + 12 * dgr a b L P (N + (d + 1)) ≤ E) (hE' : (n + j + m) * (dgr a b L P (N + (d + 1)) * 2) ≤ E) (hD : (M + 2) + 3 * E + 9 ≤ D) (T : Tree v m s t)
variable (θ τ c κ : Q) (θ0 : ratO.le ratR.zero θ) (o1 : s1b θ (qo ratR) = true) (τ0 : ratO.le ratR.zero τ) (c0 : ratO.le ratR.zero c)
  (hτ : ratO.le (ratR.mul θ θ) (ratR.add τ τ))
  (hc : ratO.le (FlatStep.cs ratR a b τ θ (MoveLocal.ct (BlockMove.rk m j) L) (MoveLocal.ct (MoveLocal.rp (BlockMove.rk m j)) P)) c)
  (hκ : ratO.le (ratR.mul (cN ratR (2 ^ (d + 1) + 1)) (ExpGain.ex (N + (d + 1) + (N + (d + 1))) c)) (ratR.mul (cN ratR (2 ^ (d + 1))) κ)) (κ0 : ratO.le ratR.zero κ)
variable (q η : Q) (q0 : ratO.le ratR.zero q) (hq4 : ratR.mul (ratR.add (cN ratR 4) (ratR.mul θ θ)) q = cN ratR 16)
  (η0 : ratO.le ratR.zero η) (hη : ratO.le (ratR.mul (HaarChi.pw q (M + 7)) (CellPick.pkM 0)) (ratR.mul η (CellPick.pkM (M + 7))))
variable (C0 δ ι ρ : Q) (nC : ratO.le ratR.zero C0) (δ0 : ratO.le ratR.zero δ) (nι : ratO.le ratR.zero ι) (ρ0 : ratO.le ratR.zero ρ)
  (hι : ratO.le ratR.one (ratR.mul ι (ratR.mul (TrFloor.mun θ w1 l1 j) δ)))
  (hδ : ratO.le (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (pk (Cw M) j)) (ratR.add η (ratR.add δ δ))) ratR.one) (e : Nat)
  (hρ : ratO.le (ratR.mul (SemiConv.pw ratR (ratR.mul (ratR.mul κ κ) (ratR.mul κ κ)) (SemiConv.tri (2 ^ e))) (ratR.mul (ratR.mul ι ι) (ratR.mul (ratR.mul κ κ) C0))) (SemiConv.pw ratR ρ (2 ^ e)))

include hL hP a0 b0 hN w0 w11 hq hx hE hE' hD T θ0 o1 τ0 c0 hτ hc hκ κ0 q0 hq4 η0 hη nC δ0 nι ρ0 hι hδ hρ in
/-- **the loss of the slice from the good values, without the volume in the size of the cells** -/
theorem slice (G : GoodHol v n j m s t a b L P N (d + 1) w1 l1 k (GoodTr.gs v n j m s t a b L P N d w1 l1 k δ) C0) :
    ratO.le (ratR.mul (I ratR (wn w1 (n + j + m)) (ln l1 (n + j + m)) (fun p => Wp v n j m s t a b L P (N + (d + 1)) w1 l1 k p p)) (I ratR (wn w1 (n + j + m)) (ln l1 (n + j + m)) (fun p => Wp v n j m s t a b L P (N + (d + 1)) w1 l1 k p p)))
      (ratR.mul (ratR.mul (ratR.add (ratR.mul C0 (ratR.mul ρ (ratR.mul κ κ))) (ratR.mul C0 (ratR.mul ρ (ratR.mul κ κ)))) (pk (Cw M) j))
        (I ratR (wn w1 (n + j + m)) (ln l1 (n + j + m)) (fun p => I ratR (wn w1 (n + j + m)) (ln l1 (n + j + m)) (fun q =>
          ratR.mul (Wp v n j m s t a b L P (N + (d + 1)) w1 l1 k p q) (Wp v n j m s t a b L P (N + (d + 1)) w1 l1 k p q))))) := by
  have ED : E ≤ D := Nat.le_trans (by lib_nat_le) hD
  have hqE : ∀ f, Pd E f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f := fun f hf => hq f (pd_le E D ED f hf)
  have h12 : 12 * dgr a b L P (N + (d + 1)) ≤ E := Nat.le_trans (Nat.le_add_left _ _) hE
  exact slice1 v n j m s t a b L P (N + (d + 1)) w1 l1 k M (GoodTr.gs v n j m s t a b L P N d w1 l1 k δ) δ hL hP a0 b0 w0 w11 E D hq hx hE hE' hD T δ0 θ η η0
    (fun g hs => BlockFib.far_pk M q θ η q0 hq4 η0 hη j 0 g hs) hδ _ (ratO.mul_nonneg _ _ nC (ratO.mul_nonneg _ _ ρ0 (ratO.mul_nonneg _ _ κ0 κ0)))
    (fun x x' e1 e2 hs => HolSup.near v n j m s t a b L P hL hP a0 b0 N (d + 1) hN w1 l1 w0 w11 E hqE k h12 hE' θ τ c κ θ0 o1 τ0 c0 hτ hc hκ κ0 C0 δ ι nC δ0 nι hι ρ ρ0 e hρ x x'
      (GoodTr.gd_t _ _ _ δ x e1) (G x e1) (G x' e2) hs)
    (GoodTr.bad v n j m s t a b L P N d w1 l1 k a0 b0 w0 w11 δ δ0)
end

end NearGood
#print axioms NearGood.flat
#print axioms NearGood.hol
#print axioms NearGood.slice1
#print axioms NearGood.slice
