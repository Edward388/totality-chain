/-
  ym/RootAvg — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d4, part 4): the average over the gauge
  transformations is an average over a constant rotation and one over the transformations which are 1 at the root.
    fil       the transformation with the values k at the first m vertices and g at the last one
    I_fil     a sum over m + 1 vertices as a sum over k and g
    I_shr     an exact sum over k does not change when every k_i is multiplied by g
    root      **Σ_h F(h) = Σ_g Σ_k F((k g, g)) for polynomials F of the degree of exactness**
    kc_root   **for the slice kernel in the chart: Σ_h V(emb z, h emb z') = Σ_g Σ_k V(emb z, (k, 1) emb(g x' g*, g y' g*))**
  So the kernel is the average over the conjugations g of a kernel in which the gauge transformation is fixed at the root; by ym/TimeCut the k
  which are not near 1 have a small weight there too.  The average over g is not removed: it is the gauge symmetry of the three holonomies.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.ConstRot
import ym.SliceLoss
import ym.HaarSum

namespace RootAvg

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec GaussSum CellLoss PathShift PathMean TwoLoop CellPair GroupMv PairCube CubeMono PolyInv SliceGp LinkInv PolyMap PushPoly PolyLoss
open InvLoss (di)
open CellMean (nu)
open GaugeProj (W)
open GaugeAct GaugeMid TrunStep
open ConcLoss (chn_pn)
open TwistGap (qm qn qc)
open RectStokes (one_qm)
open PushProd (I_pr)
open SliceLoss (dgr)
open KerChart (emb)
open ConstRot (rt)

theorem cf_ext : ∀ (n : Nat) (x y : Cf ratR n), (∀ i, i < n → vl ratR n x i = vl ratR n y i) → x = y
  | 0, _, _, _ => rfl
  | n + 1, x, y, h => by
    have a : x.1 = y.1 := un_ext ratR _ _ (h 0 (Nat.succ_pos n))
    have b : x.2 = y.2 := cf_ext n x.2 y.2 (fun i hi => h (i + 1) (Nat.succ_lt_succ hi))
    cases x with | mk x1 x2 =>
    cases y with | mk y1 y2 =>
    cases a
    cases b
    rfl

/-- the last vertex has the value g -/
def fil : (m : Nat) → Cf ratR m → Un ratR → Cf ratR (m + 1)
  | 0, _, g => (g, ())
  | m + 1, k, g => (k.1, fil m k.2 g)
/-- every value multiplied by g -/
def shr : (m : Nat) → Cf ratR m → Un ratR → Cf ratR m
  | 0, _, _ => ()
  | m + 1, k, g => ((unG ratR).mu k.1 g, shr m k.2 g)

theorem fil_mu (g : Un ratR) : ∀ (m : Nat) (k : Cf ratR m) (i : Nat), i < m + 1 →
    vl ratR (m + 1) (fil m (shr m k g) g) i = qm ratR (vl ratR (m + 1) (fil m k (unG ratR).on) i) g.1
  | 0, _, 0, _ => (one_qm ratR g.1).symm
  | 0, _, i + 1, h => absurd (Nat.lt_of_succ_lt_succ h) (Nat.not_lt_zero i)
  | _ + 1, _, 0, _ => rfl
  | m + 1, k, i + 1, h => fil_mu g m k.2 i (Nat.lt_of_succ_lt_succ h)

section
variable (w : Un ratR → Q) (l : List (Un ratR))

theorem I_0 (f : Cf ratR 0 → Q) : I ratR (wn w 0) (ln l 0) f = f () := by
  show ratR.add (ratR.mul ratR.one (f ())) ratR.zero = f ()
  generalize f () = z
  lib_ring

/-- **the last vertex split off** -/
theorem I_fil : ∀ (m : Nat) (F : Cf ratR (m + 1) → Q),
    I ratR (wn w (m + 1)) (ln l (m + 1)) F = I ratR (wn w m) (ln l m) (fun k => I ratR w l (fun g => F (fil m k g)))
  | 0, F => by
    rw [I_0 w l (fun k => I ratR w l (fun g => F (fil 0 k g)))]
    exact (I_pr ratR w l (wn w 0) (ln l 0) F).trans (I_cg ratR w l _ _ (fun g => I_0 w l (fun y => F (g, y))))
  | m + 1, F =>
    (I_pr ratR w l (wn w (m + 1)) (ln l (m + 1)) F).trans
      ((I_cg ratR w l _ _ (fun x => I_fil m (fun y => F (x, y)))).trans (I_pr ratR w l (wn w m) (ln l m) (fun k => I ratR w l (fun g => F (fil (m + 1) k g)))).symm)

variable (D : Nat) (hq : ∀ f, Pd D f → Ri ratR (unG ratR) w l f ∧ Li ratR (unG ratR) w l f)

include hq in
/-- **a common factor on the right** -/
theorem I_shr (g : Un ratR) : ∀ (m : Nat) (G : Cf ratR m → Q), PN D m G → I ratR (wn w m) (ln l m) (fun k => G (shr m k g)) = I ratR (wn w m) (ln l m) G
  | 0, _, _ => rfl
  | m + 1, G, hG => by
    refine (I_pr ratR w l (wn w m) (ln l m) (fun k => G (shr (m + 1) k g))).trans (Eq.trans ?_ (I_pr ratR w l (wn w m) (ln l m) G).symm)
    refine (I_cg ratR w l _ _ (fun x => I_shr g m (fun y => G ((unG ratR).mu x g, y)) (hG.2 _))).trans ?_
    refine (HaarSum.I_sw2 (wn w m) (ln l m) w (fun y x => G ((unG ratR).mu x g, y)) l).trans ?_
    refine (I_cg ratR (wn w m) (ln l m) _ _ (fun y => (hq _ (hG.1 y)).1 g)).trans ?_
    exact (HaarSum.I_sw2 (wn w m) (ln l m) w (fun y x => G (x, y)) l).symm

theorem pn_fil (g : Un ratR) : ∀ (m : Nat) (F : Cf ratR (m + 1) → Q), PN D (m + 1) F → PN D m (fun k => F (fil m k g))
  | 0, _, _ => trivial
  | m + 1, F, h => ⟨fun y => h.1 (fil m y g), fun x => pn_fil g m (fun y => F (x, y)) (h.2 x)⟩

include hq in
/-- **a constant and a transformation which is 1 at the root** -/
theorem root (m : Nat) (F : Cf ratR (m + 1) → Q) (hF : PN D (m + 1) F) :
    I ratR (wn w (m + 1)) (ln l (m + 1)) F = I ratR w l (fun g => I ratR (wn w m) (ln l m) (fun k => F (fil m (shr m k g) g))) := by
  refine (I_fil w l m F).trans ?_
  refine (HaarSum.I_sw2 w l (wn w m) (fun g k => F (fil m k g)) (ln l m)).trans ?_
  exact I_cg ratR w l _ _ (fun g => (I_shr w l D hq g m (fun k => F (fil m k g)) (pn_fil D g m F hF)).symm)
end

/-- **the kernel of a slice in the chart** -/
theorem kc_root (q m : Nat) (hV : (BoxKer.cu (q + 1)).1 * (BoxKer.cu (q + 1)).2.1 * (BoxKer.cu (q + 1)).2.2 = m + 1) (s t : Nat → Nat)
    (hs : ∀ l, l < m + m + 3 + m → s l < m + 1) (ht : ∀ l, l < m + m + 3 + m → t l < m + 1) (a b : Q) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (N : Nat)
    (w1 : Un ratR → Q) (l1 : List (Un ratR)) (E : Nat) (hq : ∀ f, Pd E f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f)
    (hE' : (m + m + 3 + m) * (dgr a b L P N * 2) ≤ E) (z z' : Cf ratR 3 × Cf ratR (m + m)) :
    I ratR (wn w1 (m + 1)) (ln l1 (m + 1)) (fun h => Ve (m + m + 3 + m) a b L P N (emb q m z) (ga (m + 1) (m + m + 3 + m) s t h (emb q m z'))) =
      I ratR w1 l1 (fun g => I ratR (wn w1 m) (ln l1 m) (fun k => Ve (m + m + 3 + m) a b L P N (emb q m z)
        (ga (m + 1) (m + m + 3 + m) s t (fil m k (unG ratR).on) (emb q m (rt 3 g z'.1, rt (m + m) g z'.2))))) := by
  have pg : PN E (m + 1) (fun h => Ve (m + m + 3 + m) a b L P N (emb q m z) (ga (m + 1) (m + m + 3 + m) s t h (emb q m z'))) :=
    pn_le _ E hE' (m + 1) _ (JointPoly.jn_qm (dgr a b L P N) 2 (m + m + 3 + m) _ (JointPoly.jn_po 4 (m + m + 3 + m) _ (jn_ax (m + m + 3 + m) a b L P (emb q m z)) _) (m + 1) _
      (qm_ga (m + 1) (m + m + 3 + m) s t (emb q m z')))
  refine (root w1 l1 E hq m _ pg).trans (I_cg ratR w1 l1 _ _ (fun g => I_cg ratR (wn w1 m) (ln l1 m) _ _ (fun k => ?_)))
  refine congrArg (Ve (m + m + 3 + m) a b L P N (emb q m z)) (cf_ext _ _ _ (fun l hl => ?_))
  exact ConstRot.full q m hV (m + 1) s t _ (fil m k (unG ratR).on) g z' l hl (fil_mu g m k _ (hs l hl)) (fil_mu g m k _ (ht l hl))

end RootAvg
#print axioms RootAvg.cf_ext
#print axioms RootAvg.fil_mu
#print axioms RootAvg.I_0
#print axioms RootAvg.I_fil
#print axioms RootAvg.I_shr
#print axioms RootAvg.pn_fil
#print axioms RootAvg.root
#print axioms RootAvg.kc_root
