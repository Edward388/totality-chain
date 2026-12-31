/-
  ym/FlatLoss — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 46b-2): a weight on j links only.
  A configuration of n + j links is a pair of j chosen links x and n others y (join x y).  The weight is the product of the be (M+7) over the
  j chosen links; the n others are treated as the fibre of ym/FibLoss.
    I_join    a sum over n + j links as a sum over j links and a sum over n links
    main      **if the blocks satisfy β(x x'*) dg x dg x' ≤ c βmax ov x x', then (tr W)² ≤ c (48 (M+8)³)^j Σ_p Σ_q W(p,q)²**
  The power is the number j of the chosen links, not the number of all links.  The condition on the blocks (FibLoss.Fib) with c uniform in
  the box is open for the slice of the lattice.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.FibLoss
import ym.BoxLoss

namespace FlatLoss

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec TwistGap GaussSum CellLoss PathShift PathMean TwoLoop CellPair GroupMv PairCube CubeMono PolyInv SliceGp PushProd LinkInv PolyMap PushPoly PolyLoss
open CellMean (pk)
open BoxLoss (Cw)
open WeightLow (mu1)
open FibLoss (dg ov Fib tr_e hs_e)
open FarWeight (B B_pn)

/-- j chosen links and n others -/
def join (n : Nat) : (j : Nat) → Cf ratR j → Cf ratR n → Cf ratR (n + j)
  | 0, _, y => y
  | j + 1, x, y => (x.1, join n j x.2 y)

section
variable (w : Un ratR → Q) (l : List (Un ratR))

/-- **a sum over n + j links** -/
theorem I_join (n : Nat) : ∀ (j : Nat) (F : Cf ratR (n + j) → Q),
    I ratR (wn w (n + j)) (ln l (n + j)) F = I ratR (wn w j) (ln l j) (fun x => I ratR (wn w n) (ln l n) (fun y => F (join n j x y)))
  | 0, F => by
    show I ratR (wn w n) (ln l n) F = ratR.add (ratR.mul ratR.one (I ratR (wn w n) (ln l n) F)) ratR.zero
    generalize I ratR (wn w n) (ln l n) F = z
    lib_ring
  | j + 1, F => by
    refine (I_pr ratR w l (wn w (n + j)) (ln l (n + j)) F).trans (Eq.trans (I_cg ratR w l _ _ (fun u => I_join n j (fun z => F (u, z)))) ?_)
    exact (I_pr ratR w l (wn w j) (ln l j) (fun x => I ratR (wn w n) (ln l n) (fun y => F (join n (j + 1) x y)))).symm

/-- the same as one sum over pairs -/
theorem I_two (n j : Nat) (F : Cf ratR (n + j) → Q) :
    I ratR (wn w (n + j)) (ln l (n + j)) F = I ratR (ww ratR (wn w j) (wn w n)) (px (ln l n) (ln l j)) (fun p => F (join n j p.1 p.2)) :=
  (I_join w l n j F).trans (I_pr ratR (wn w j) (ln l j) (wn w n) (ln l n) (fun p => F (join n j p.1 p.2))).symm

/-- polynomials in the chosen links -/
theorem pn_join (D n : Nat) (y : Cf ratR n) : ∀ (j : Nat) (F : Cf ratR (n + j) → Q), PN D (n + j) F → PN D j (fun x => F (join n j x y))
  | 0, _, _ => trivial
  | j + 1, F, h => ⟨fun x => h.1 (join n j x y), fun u => pn_join D n y j (fun z => F (u, z)) (h.2 u)⟩

variable (n j : Nat) (V : Cf ratR (n + j) → Cf ratR (n + j) → Q)

/-- the kernel in the two groups of links -/
def V' (p q : Cf ratR j × Cf ratR n) : Q := V (join n j p.1 p.2) (join n j q.1 q.2)

theorem pn_dg (a : Nat) (h : PN a (n + j) (fun p => V p p)) : PN a j (dg ratR (wn w n) (ln l n) (V' n j V)) :=
  pn_sm a (wn w n) (ln l n) j (fun x y => V (join n j x y) (join n j x y)) (fun y => pn_join a n y j (fun p => V p p) h)

variable (D : Nat) (w1 : sm ratR w l = ratR.one) (w0 : ∀ u, ratO.le ratR.zero (w u))
  (hq : ∀ f, Pd D f → Ri ratR (unG ratR) w l f ∧ Li ratR (unG ratR) w l f) (hx : ChiExp.Exa w l D)
  (M E : Nat) (hD : (M + 2) + 3 * E + 9 ≤ D) (a : Nat) (hE : a + a ≤ E) (hE' : M + 11 + (a + a) ≤ E)

include w1 w0 hq hx hD hE hE' in
/-- **the loss with a weight on j links** -/
theorem main (c : Q) (c0 : ratO.le ratR.zero c) (hV : PN a (n + j) (fun p => V p p))
    (F : Fib ratR ratO (wn w n) (ln l n) (V' n j V) (fun x x' => B M j 0 ((cfG ratR j).mu x ((cfG ratR j).iv x'))) (ratR.mul c (pk (CellPick.pkM (M + 7)) j))) :
    ratO.le (ratR.mul (I ratR (wn w (n + j)) (ln l (n + j)) (fun p => V p p)) (I ratR (wn w (n + j)) (ln l (n + j)) (fun p => V p p)))
      (ratR.mul (ratR.mul c (pk (Cw M) j)) (I ratR (wn w (n + j)) (ln l (n + j)) (fun p => I ratR (wn w (n + j)) (ln l (n + j)) (fun q => ratR.mul (V p q) (V p q))))) := by
  have dP := pn_dg w l n j V a hV
  have lo := WeightLow.low2 w l D w1 w0 hq hx M E hD a hE j 0 _ dP
  have ED : E ≤ D := Nat.le_trans (by lib_nat_le) hD
  have cf := conf w l D hq j
  have sa := same ratR (cfG ratR j) (asC j) (wn w j) (ln l j) (B M j 0) (dg ratR (wn w n) (ln l n) (V' n j V)) (fun z => (cf _ (pn_le _ D (Nat.le_trans (Nat.le_trans (by lib_nat_le) hE') ED) j _
    (pn_mu ((M + 11) * 1) a j _ _ (pn_cmp (M + 11) 1 j _ _ (cm_mu 1 0 j _ _ (cm_id j) (cm_c 0 j _)) (B_pn M j 0)) (pn_cs a j _ _ dP)))).1)
  rw [← sa] at lo
  have up := FibLoss.loss ratR ratO (wn w j) (ln l j) (wn w n) (ln l n) (V' n j V) _ _ (pk (mu1 w l M) j) (wn_nn w w0 j) F lo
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
  have c2 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ c0 H0) (to_sub ratR ratO _ _ r)
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ c2 (to_sub ratR ratO _ _ up)) ?_
  generalize I ratR (wn w (n + j)) (ln l (n + j)) (fun p => V p p) = x1
  generalize I ratR (wn w (n + j)) (ln l (n + j)) (fun p => I ratR (wn w (n + j)) (ln l (n + j)) (fun q => ratR.mul (V p q) (V p q))) = x2
  generalize pk (mu1 w l M) j = x4
  generalize pk (Cw M) j = x5
  generalize pk (CellPick.pkM (M + 7)) j = x6
  lib_ring

end

end FlatLoss

#print axioms FlatLoss.I_join
#print axioms FlatLoss.pn_dg
#print axioms FlatLoss.main
