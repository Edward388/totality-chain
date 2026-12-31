/-
  ym/SliceLoss — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 36c): the loss of a lattice slice with the time links
  summed, with the hypotheses on the kernel proved.
  V = E_N(M + action) on n links of SU(2), W the kernel with the transformations of the v vertices summed, T = 2 k + 2 steps.
    sm_pd     W^T is symmetric and satisfies the inequality of Cauchy and Schwarz
    main      **(1 - D)² Z ≤ B Σ_p Σ_q W^T(p,q)², Z = Σ_ω β(ω) Σ_u W^T(ωu,ωu) W^T(u,u)**, for cell weights β which satisfy CellCube.OneCub
  Left as hypotheses: moves γ, η of the two paths with the one step inequality (ym/TrunStep gives it for commuting displacements), their mean
  cost D ≤ 1, and a bound B of the cell weight averaged over the gauge orbit.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.TrunStep
import ym.PowSym

namespace SliceLoss

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec GaussSum CellLoss PathShift PathMean TwoLoop CellPair GroupMv PairCube CubeMono PolyInv SliceGp LinkInv PolyMap PushPoly PolyLoss
open InvLoss (di)
open CellMean (nu)
open GaugeProj (W)
open GaugeAct GaugeMid TrunStep
open ConcLoss (chn_pn)

section
variable (n v : Nat) (s t : Nat → Nat) (a b : Q) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (hL : ∀ l, l ∈ L → l < n) (hP : ∀ p, p ∈ P → Cl n s t p)
  (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b) (N : Nat)

/-- the degree of the kernel -/
def dgr : Nat := (cof (Mx a b L P) N).length * 4

variable (w1 : Un ratR → Q) (l1 : List (Un ratR)) (w0 : ∀ u, ratO.le ratR.zero (w1 u)) (w11 : sm ratR w1 l1 = ratR.one)
  (E : Nat) (hq : ∀ f, Pd E f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f)

/-- the kernel with the time links summed -/
def Wt : Cf ratR n → Cf ratR n → Q := W ratR (wn w1 v) (ln l1 v) (Ve n a b L P N) (ga v n s t)

include hL hP a0 b0 w0 w11 hq in
/-- **symmetry and positivity** -/
theorem sm_pd (hE : 12 * dgr a b L P N ≤ E) (hE' : n * (dgr a b L P N * 2) ≤ E) (k : Nat) :
    (∀ x y, pow ratR (wn w1 n) (Wt n v s t a b L P N w1 l1) (ln l1 n) k x y = pow ratR (wn w1 n) (Wt n v s t a b L P N w1 l1) (ln l1 n) k y x) ∧
    (∀ x y, ratO.le (ratR.mul (pow ratR (wn w1 n) (Wt n v s t a b L P N w1 l1) (ln l1 n) (k + k + 1) x y) (pow ratR (wn w1 n) (Wt n v s t a b L P N w1 l1) (ln l1 n) (k + k + 1) x y))
      (ratR.mul (pow ratR (wn w1 n) (Wt n v s t a b L P N w1 l1) (ln l1 n) (k + k + 1) x x) (pow ratR (wn w1 n) (Wt n v s t a b L P N w1 l1) (ln l1 n) (k + k + 1) y y))) := by
  have hv := conf w1 l1 E hq v
  have U := wn_one w1 l1 w11 v
  have j : ∀ x, JointPoly.JN (dgr a b L P N) n (fun y => Ve n a b L P N x y) := fun x => JointPoly.jn_po 4 n _ (jn_ax n a b L P x) _
  have pg : ∀ x y, PN E v (fun h => Ve n a b L P N x (ga v n s t h y)) := fun x y =>
    pn_le _ E hE' v _ (JointPoly.jn_qm (dgr a b L P N) 2 n _ (j x) v _ (qm_ga v n s t y))
  have V1 : ∀ h x y, Ve n a b L P N (ga v n s t h x) (ga v n s t h y) = Ve n a b L P N x y := fun h x y => congrArg (JointPoly.po _) (ax_ga v n s t a b L P hL hP h x y)
  have sV : ∀ x y, Ve n a b L P N x y = Ve n a b L P N y x := fun x y => congrArg (JointPoly.po _) (ax_cm n a b L P x y)
  -- W is symmetric
  have sW : ∀ x y, Wt n v s t a b L P N w1 l1 x y = Wt n v s t a b L P N w1 l1 y x := fun x y => by
    have i := inv_iv (cfG ratR v) (asC v) (wn w1 v) (ln l1 v) U (fun h => Ve n a b L P N y (ga v n s t h x)) (fun h => (hv _ (pg y x)).2 ((cfG ratR v).iv h))
      (fun g => (hv (fun h => Ve n a b L P N y (ga v n s t ((cfG ratR v).mu ((cfG ratR v).iv h) g) x))
        (pn_le (E * 1) E (Nat.le_of_eq (Nat.mul_one E)) v _ (pn_cmp E 1 v _ (fun h => (cfG ratR v).mu ((cfG ratR v).iv h) g) (cm_mu 1 0 v _ _ (cm_iv 1 v _ (cm_id v)) (cm_c 0 v g)) (pg y x)))).2)
    refine Eq.trans (I_cg ratR (wn w1 v) (ln l1 v) _ _ (fun h => ?_)) i
    rw [sV x, ← V1 ((cfG ratR v).iv h) (ga v n s t h y) x, ga_mu, (asC v).il, ga_on]
  have W0 : ∀ x y, ratO.le ratR.zero (Wt n v s t a b L P N w1 l1 x y) := fun x y => I_nn ratR ratO _ _ (wn_nn w1 w0 v) _ (fun h => ve_nn n a b L P a0 b0 N _ _)
  exact ⟨PowSym.sy ratR (wn w1 n) (ln l1 n) _ sW k, PowSym.pd ratR ratO (wn w1 n) (ln l1 n) _ sW rtQ IntBox.one_nn' (wn_nn w1 w0 n) W0 k⟩

include hL hP a0 b0 w0 w11 hq in
/-- **the loss of the slice** -/
theorem main (β : Nat → Un ratR → Q) (c : Nat) (hE : c + c + 0 + 12 * dgr a b L P N ≤ E) (hE' : n * (dgr a b L P N * 2) ≤ E)
    (hβ : ∀ i, Pd c (β i)) (β0 : ∀ i x, ratO.le ratR.zero (β i x)) (cub : ∀ i, CellCube.OneCub w1 l1 β E i) (k : Nat)
    -- the moves and the cost
    (γ η : (Cf ratR n × Cf ratR n) × (Cf ratR v × Cf ratR v) → Nat → Cf ratR n) (γ0 : ∀ i, γ i 0 = (cfG ratR n).on) (η0 : ∀ i, η i 0 = (cfG ratR n).on)
    (γT : ∀ i, γ i (0 + (k + k + 1) + 1) = SliceTK.cj n v t i.2.1 ((cfG ratR n).mu ((cfG ratR n).iv i.1.1) i.1.2))
    (ηT : ∀ i, η i (0 + (k + k + 1) + 1) = SliceTK.cj n v t i.2.2 ((cfG ratR n).mu ((cfG ratR n).iv i.1.2) i.1.1))
    (δ : (Cf ratR n × Cf ratR n) × (Cf ratR v × Cf ratR v) → Nat → Cf ratR n × Cf ratR n → Cf ratR n × Cf ratR n → Q) (δ0 : ∀ i r x y, ratO.le ratR.zero (δ i r x y))
    (hs : ∀ i r x y, ratO.le (ratR.mul (g ratR (V2 ratR (Ve n a b L P N)) ex0 (δ i) r x y) (g ratR (V2 ratR (Ve n a b L P N)) ex0 (δ i) r x y))
      (ratR.mul (V2 ratR (Ve n a b L P N) ((cfG ratR n).mu x.1 (γ i r), (cfG ratR n).mu x.2 (η i r)) ((cfG ratR n).mu y.1 (γ i (r + 1)), (cfG ratR n).mu y.2 (η i (r + 1))))
        (V2 ratR (Ve n a b L P N) ((cfG ratR n).mu x.1 ((cfG ratR n).iv (γ i r)), (cfG ratR n).mu x.2 ((cfG ratR n).iv (η i r)))
          ((cfG ratR n).mu y.1 ((cfG ratR n).iv (γ i (r + 1))), (cfG ratR n).mu y.2 ((cfG ratR n).iv (η i (r + 1)))))))
    (D : Q) (D1 : ratO.le D ratR.one)
    (hD : ratO.le (sm ratR (fun i => ratR.mul (nx ratR (wn w1 v) (nu ratR (cfG ratR n) (wn w1 n) (chn β n 0)) i)
        (kp ratR (w2 ratR (wn w1 n)) (V2 ratR (Ve n a b L P N)) (prs (ln l1 n) (ln l1 n)) (δ i) 0 (k + k + 1) i.1 (ga v n s t i.2.1 i.1.1, ga v n s t i.2.2 i.1.2))) (lx (ln l1 v) (prs (ln l1 n) (ln l1 n))))
      (ratR.mul D (I ratR (wn w1 n) (ln l1 n) (fun g => ratR.mul (chn β n 0 g) (au ratR (cfG ratR n) (wn w1 n) (ln l1 n) (di ratR (wn w1 n) (ln l1 n) (Wt n v s t a b L P N w1 l1) (k + k + 1)) g)))))
    (B : Q) (hB : ∀ p q, ratO.le (I ratR (wn w1 v) (ln l1 v) (fun h => chn β n 0 ((cfG ratR n).mu p ((cfG ratR n).iv (ga v n s t h q))))) B) :
    ratO.le (ratR.mul (ratR.mul (ratR.add ratR.one (ratR.neg D)) (ratR.add ratR.one (ratR.neg D)))
        (I ratR (wn w1 n) (ln l1 n) (fun g => ratR.mul (chn β n 0 g) (au ratR (cfG ratR n) (wn w1 n) (ln l1 n) (di ratR (wn w1 n) (ln l1 n) (Wt n v s t a b L P N w1 l1) (k + k + 1)) g))))
      (ratR.mul B (I ratR (wn w1 n) (ln l1 n) (fun p => I ratR (wn w1 n) (ln l1 n) (fun q =>
        ratR.mul (pow ratR (wn w1 n) (Wt n v s t a b L P N w1 l1) (ln l1 n) (k + k + 1) p q) (pow ratR (wn w1 n) (Wt n v s t a b L P N w1 l1) (ln l1 n) (k + k + 1) p q))))) := by
  have H := conf w1 l1 E hq n
  have hv := conf w1 l1 E hq v
  have U := wn_one w1 l1 w11 v
  have S := SliceTK.sl n v s t a b L P hL hP (cof (Mx a b L P) N) (chn β n 0) c (chn_pn β c hβ n 0) (wn w1 n) (ln l1 n) E hE H (wn w1 v) (ln l1 v) E hE' U hv (k + k + 1)
  obtain ⟨pr, ri, hR, U1, c1, c2, iB⟩ := S
  have hE2 : 12 * dgr a b L P N ≤ E := Nat.le_trans (Nat.le_add_left _ _) hE
  have sn := (sm_pd n v s t a b L P hL hP a0 b0 N w1 l1 w0 w11 E hq hE2 hE' (k + k + 1)).1
  have pd := (sm_pd n v s t a b L P hL hP a0 b0 N w1 l1 w0 w11 E hq hE2 hE' k).2
  have d1 := to_sub ratR ratO _ _ D1
  have tW : TK (dgr a b L P N) n (Wt n v s t a b L P N w1 l1) := SliceTK.tk_W n v s t _ _ (SliceTK.tk_po n 4 _ (SliceTK.tk_ax n a b L P) _) _ _
  have hc := CellCube.comp w1 l1 (dgr a b L P N + dgr a b L P N) E (Nat.le_trans (by lib_nat_le) hE2) hq w0 β cub n 0 _ (pn_dia n (wn w1 n) (ln l1 n) _ _ tW (k + k + 1))
  have X := mid ratR ratO (cfG ratR n) (asC n) (wn w1 n) (ln l1 n) (Ve n a b L P N) (chn β n 0) ex0 (k + k + 1) (wn w1 v) (ln l1 v) (ga v n s t)
    (SliceTK.cj n v t) (SliceTK.tc n v s t) (SliceTK.ci n v t) rtQ IntBox.one_nn' (wn_nn w1 w0 n) (wn_nn w1 w0 v) (ve_nn n a b L P a0 b0 N) ex0_nn ex0_tan pr sn pd (chn_nn β β0 n 0) hR U1 c1 c2
    γ η γ0 η0 γT ηT δ δ0 hs D ratR.one ratR.one (ratR.add ratR.one (ratR.neg D)) (ratR.mul (ratR.add ratR.one (ratR.neg D)) (ratR.add ratR.one (ratR.neg D))) rfl d1
    (TripleE.le_of_eq' ratR ratO _ _ (by lib_ring)) (by
      rw [ratR.one_mul]
      exact hc) hD
  exact cell ratR ratO (cfG ratR n) (wn w1 n) (ln l1 n) (chn β n 0) (wn w1 v) (ln l1 v) (ga v n s t) (wn_nn w1 w0 n) U _ ri iB B hB _ X

end

end SliceLoss

#print axioms SliceLoss.sm_pd
#print axioms SliceLoss.main
