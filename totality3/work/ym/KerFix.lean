/-
  ym/KerFix — T45, CL1-b3 (Band0, region of BandP, step 47m-10t): the gauge of the box is fixed along a tree without loss.
  The kernel W of a slice with the time links summed satisfies the hypotheses of ym/TreeBox.
    jq_ga    the links of a transformed configuration are polynomials of degree 1 in the links
    w_1 w_2 w_d   W is a polynomial in each argument, and on the diagonal
    slice    **for a slice with links L and plaquettes P: a bound tr(k)² ≤ R tr(2 k + 1) for the powers of W summed with the weight d Π ψ of the tree links gives the
             same bound for the powers of W with the invariant sums**
    box      **the same for the periodic slice of a box of any three sides**, with its own tree
  What is left for the loss of the box is a bound with the gauge fixed, where the links of the tree are small when ψ is chosen near 1.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.TreeBox

namespace KerFix

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open GaussSum CellLoss PathShift FlatStep GroupMv PairCube CubeMono PolyInv SliceGp PushProd LinkInv PolyMap PolyLoss JointPoly GaugeAct TrunStep
open TwistGap SheetSum
open StepCost (S)
open SliceLoss (Wt)
open TreeWt (Lf)
open TreeBox (TF TG)

theorem jq_cg (D n : Nat) (φ φ' : Cf ratR n → H4 Q) (e : ∀ x, φ' x = φ x) (h : JQ D n φ) : JQ D n φ' :=
  fun i => jn_cg D n _ _ (fun x => congrArg (fun q => co q i) (e x)) (h i)

/-- **a link of a transformed configuration** -/
theorem jq_ga (v n : Nat) (s t : Nat → Nat) (h : Cf ratR v) (i : Nat) : JQ 1 n (fun x => vl ratR n (ga v n s t h x) i) := by
  cases Nat.lt_or_ge i n with
  | inl q => exact jq_cg 1 n _ _ (fun x => vl_ga v n s t h x i q) (jq_mu 1 0 n _ _ (jq_mu 0 1 n _ _ (jq_c 0 n (vl ratR v h (s i))) (jq_vl n i)) (jq_c 0 n (qc ratR (vl ratR v h (t i)))))
  | inr q => exact jq_cg 1 n (fun _ => ((unG ratR).on).1) _ (fun x => by rw [← ul_vl, GaugeFix.ul_ge n _ i q]) (jq_c 1 n _)

section
variable (n v : Nat) (s t : Nat → Nat) (a b : Q) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (N : Nat) (w1 : Un ratR → Q) (l1 : List (Un ratR))

/-- the degree -/
def dg : Nat := (cof (Mx a b L P) N).length * 4

/-- the plaquettes of a transformed configuration -/
theorem jn_up (h : Cf ratR v) : JN 4 n (fun x => up ratR P (vl ratR n (ga v n s t h x))) := by
  have c := jq_ga v n s t h
  exact jn_su 4 n (fun p x => pl ratR (vl ratR n (ga v n s t h x)) p) (fun p => jq_mu 3 1 n _ _ (jq_mu 2 1 n _ _ (jq_mu 1 1 n _ _ (c p.1) (c p.2.1)) (jq_qc 1 n _ (c p.2.2.1))) (jq_qc 1 n _ (c p.2.2.2)) 0) P

theorem jn_u0 : JN 4 n (fun x => up ratR P (vl ratR n x)) := by
  have c := jq_vl n
  exact jn_su 4 n (fun p x => pl ratR (vl ratR n x) p) (fun p => jq_mu 3 1 n _ _ (jq_mu 2 1 n _ _ (jq_mu 1 1 n _ _ (c p.1) (c p.2.1)) (jq_qc 1 n _ (c p.2.2.1))) (jq_qc 1 n _ (c p.2.2.2)) 0) P

/-- the action as a function of the second configuration, before the transformation -/
theorem ax_2 (h : Cf ratR v) (x : Cf ratR n) : JN 4 n (fun y => ax ratR a b L P n x (ga v n s t h y)) := by
  have t1 : JN 4 n (fun y => tp ratR L (vl ratR n x) (vl ratR n (ga v n s t h y))) :=
    jn_su 4 n (fun l y => S ratR (vl ratR n x l) (vl ratR n (ga v n s t h y) l)) (fun l => jn_le (0 + 1) 4 (by decide) n _
      (jq_mu 0 1 n (fun _ => vl ratR n x l) (fun y => qc ratR (vl ratR n (ga v n s t h y) l)) (jq_c 0 n _) (jq_qc 1 n _ (jq_ga v n s t h l)) 0)) L
  exact jn_ad 4 n _ _ (jn_sc 4 n a _ t1) (jn_sc 4 n b _ (jn_ad 4 n _ _ (jn_c 4 (up ratR P (vl ratR n x)) n) (jn_up n v s t P h)))

/-- the action between a configuration and its transform -/
theorem ax_d (h : Cf ratR v) : JN 4 n (fun x => ax ratR a b L P n x (ga v n s t h x)) := by
  have t1 : JN 4 n (fun x => tp ratR L (vl ratR n x) (vl ratR n (ga v n s t h x))) :=
    jn_su 4 n (fun l x => S ratR (vl ratR n x l) (vl ratR n (ga v n s t h x) l)) (fun l => jn_le (1 + 1) 4 (by decide) n _
      (jq_mu 1 1 n (fun x => vl ratR n x l) (fun x => qc ratR (vl ratR n (ga v n s t h x) l)) (jq_vl n l) (jq_qc 1 n _ (jq_ga v n s t h l)) 0)) L
  exact jn_ad 4 n _ _ (jn_sc 4 n a _ t1) (jn_sc 4 n b _ (jn_ad 4 n _ _ (jn_u0 n P) (jn_up n v s t P h)))

/-- **W as a function of the second configuration** -/
theorem w_2 (x : Cf ratR n) : PN (dg a b L P N) n (Wt n v s t a b L P N w1 l1 x) :=
  pn_sm (dg a b L P N) (wn w1 v) (ln l1 v) n (fun y h => Ve n a b L P N x (ga v n s t h y)) (fun h => jn_pn _ n _ (jn_po 4 n _ (ax_2 n v s t a b L P h x) (cof (Mx a b L P) N)))

/-- **of the first** -/
theorem w_1 (y : Cf ratR n) : PN (dg a b L P N) n (fun x => Wt n v s t a b L P N w1 l1 x y) :=
  pn_sm (dg a b L P N) (wn w1 v) (ln l1 v) n (fun x h => Ve n a b L P N x (ga v n s t h y)) (fun h => jn_pn _ n _
    (jn_po 4 n _ (jn_cg 4 n _ _ (fun x => ax_cm n a b L P x (ga v n s t h y)) (jn_ax n a b L P (ga v n s t h y))) (cof (Mx a b L P) N)))

/-- **on the diagonal** -/
theorem w_d : PN (dg a b L P N) n (fun x => Wt n v s t a b L P N w1 l1 x x) :=
  pn_sm (dg a b L P N) (wn w1 v) (ln l1 v) n (fun x h => Ve n a b L P N x (ga v n s t h x)) (fun h => jn_pn _ n _ (jn_po 4 n _ (ax_d n v s t a b L P h) (cof (Mx a b L P) N)))

variable (hL : ∀ l, l ∈ L → l < n) (hP : ∀ p, p ∈ P → Cl n s t p) (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b)
  (w0 : ∀ u, ratO.le ratR.zero (w1 u)) (w11 : sm ratR w1 l1 = ratR.one)
  (E : Nat) (hq : ∀ f, Pd E f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f)
  (c : Nat) (ψ : Un ratR → Q) (hψ : Pd c ψ) (ψ0 : ∀ x, ratO.le ratR.zero (ψ x)) (hs : ∀ x, ψ ((unG ratR).iv x) = ψ x)
  (m : Nat) (e : Nat → Nat) (hm : m ≤ v) (he : ∀ i, i < m → e i < n) (H : ∀ i, i < m → Lf (s (e i)) (t (e i)) i)
  (d : Q) (d0 : ratO.le ratR.zero d) (hd : ratR.mul (MomSize.pw ratR (I ratR w1 l1 ψ) m) d = ratR.one)
  (hc : c ≤ E) (hE : m * c + (0 + (dg a b L P N + dg a b L P N)) ≤ E) (hE' : n * (dg a b L P N * 2) ≤ E)

include hL hP a0 b0 w0 w11 hq hψ ψ0 hs hm he H d0 hd hc hE hE' in
/-- **the loss of a slice from the loss with the gauge fixed** -/
theorem slice (k : Nat) (Rr : Q) (R0 : ratO.le ratR.zero Rr)
    (h : ratO.le (ratR.mul (TF w1 l1 n (Wt n v s t a b L P N w1 l1) ψ m e d k) (TF w1 l1 n (Wt n v s t a b L P N w1 l1) ψ m e d k))
      (ratR.mul Rr (TF w1 l1 n (Wt n v s t a b L P N w1 l1) ψ m e d (k + k + 1)))) :
    ratO.le (ratR.mul (TG w1 l1 n (Wt n v s t a b L P N w1 l1) k) (TG w1 l1 n (Wt n v s t a b L P N w1 l1) k)) (ratR.mul Rr (TG w1 l1 n (Wt n v s t a b L P N w1 l1) (k + k + 1))) := by
  have e2 : dg a b L P N + dg a b L P N ≤ E := Nat.le_trans (Nat.le_trans (Nat.le_add_left _ 0) (Nat.le_add_left _ (m * c))) hE
  have q := GaugeAct.slice v n s t a b L P hL hP (cof (Mx a b L P) N) (wn w1 n) (ln l1 n) E e2 (LinkInv.conf w1 l1 E hq n) (wn w1 v) (ln l1 v) E hE' (wn_one w1 l1 w11 v) (LinkInv.conf w1 l1 E hq v) 0
  exact TreeBox.gone w1 l1 w0 w11 E hq n v s t (dg a b L P N) (Wt n v s t a b L P N w1 l1) q.2.2 q.2.1 (w_1 n v s t a b L P N w1 l1) (w_2 n v s t a b L P N w1 l1)
    (pn_le _ _ (Nat.le_add_right _ _) n _ (w_d n v s t a b L P N w1 l1)) c ψ hψ ψ0 hs hc m e hm he H d d0 hd hE
    (fun x y => I_nn ratR ratO _ _ (wn_nn w1 w0 v) _ (fun h => ve_nn n a b L P a0 b0 N _ _)) k Rr R0 h
end

/-! ## the box -/

section
open SliceTree (sL tL Lb Pb links closed)
variable (L : Nat × Nat × Nat) (m : Nat) (hV : L.1 * L.2.1 * L.2.2 = m + 1) (a b : Q) (N : Nat) (w1 : Un ratR → Q) (l1 : List (Un ratR))

/-- the kernel of the slice of the box -/
def Wx : Cf ratR (m + m + 3 + m) → Cf ratR (m + m + 3 + m) → Q := Wt (m + m + 3 + m) (m + 1) (sL L m) (tL L m) a b (Lb L m) (Pb L m) N w1 l1

include hV in
/-- **the loss of the slice of a box from the loss with the gauge fixed along its tree** -/
theorem box (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b) (w0 : ∀ u, ratO.le ratR.zero (w1 u)) (w11 : sm ratR w1 l1 = ratR.one)
    (E : Nat) (hq : ∀ f, Pd E f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f)
    (c : Nat) (ψ : Un ratR → Q) (hψ : Pd c ψ) (ψ0 : ∀ x, ratO.le ratR.zero (ψ x)) (hs : ∀ x, ψ ((unG ratR).iv x) = ψ x)
    (d : Q) (d0 : ratO.le ratR.zero d) (hd : ratR.mul (MomSize.pw ratR (I ratR w1 l1 ψ) m) d = ratR.one)
    (hc : c ≤ E) (hE : m * c + (0 + (dg a b (Lb L m) (Pb L m) N + dg a b (Lb L m) (Pb L m) N)) ≤ E) (hE' : (m + m + 3 + m) * (dg a b (Lb L m) (Pb L m) N * 2) ≤ E)
    (k : Nat) (Rr : Q) (R0 : ratO.le ratR.zero Rr)
    (h : ratO.le (ratR.mul (TF w1 l1 (m + m + 3 + m) (Wx L m a b N w1 l1) ψ m (fun i => i) d k) (TF w1 l1 (m + m + 3 + m) (Wx L m a b N w1 l1) ψ m (fun i => i) d k))
      (ratR.mul Rr (TF w1 l1 (m + m + 3 + m) (Wx L m a b N w1 l1) ψ m (fun i => i) d (k + k + 1)))) :
    ratO.le (ratR.mul (TG w1 l1 (m + m + 3 + m) (Wx L m a b N w1 l1) k) (TG w1 l1 (m + m + 3 + m) (Wx L m a b N w1 l1) k))
      (ratR.mul Rr (TG w1 l1 (m + m + 3 + m) (Wx L m a b N w1 l1) (k + k + 1))) :=
  slice (m + m + 3 + m) (m + 1) (sL L m) (tL L m) a b (Lb L m) (Pb L m) N w1 l1 (links L m hV) (closed L m hV) a0 b0 w0 w11 E hq c ψ hψ ψ0 hs m (fun i => i)
    (Nat.le_succ m) (fun _ hi => Nat.lt_of_lt_of_le hi (Nat.le_add_left m _)) (TreeBox.lfb L m hV) d d0 hd hc hE hE' k Rr R0 h
end

end KerFix
#print axioms KerFix.jq_cg
#print axioms KerFix.jq_ga
#print axioms KerFix.jn_up
#print axioms KerFix.jn_u0
#print axioms KerFix.ax_2
#print axioms KerFix.ax_d
#print axioms KerFix.w_2
#print axioms KerFix.w_1
#print axioms KerFix.w_d
#print axioms KerFix.slice
#print axioms KerFix.box
