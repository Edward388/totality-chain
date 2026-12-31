/-
  ym/FlatChart — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route c2, part 2): one chart for all
  configurations of small energy of a slice in the tree gauge.
  x are the three closing links, y the other 2 m links, B_k(x) the base value of ym/FibFlat (1 or one of the x_μ).
    ch, hc    the maps y ↦ (y_k B_k(x)*) and its inverse; they are gauge transformations of the form of ym/GaugeAct with the parameters (1, x)
    ch_hc, hc_ch   they are inverse to each other
    inv       **an exact sum over y does not change under the chart**, so the coordinates carry the same weight
    ch_al     a configuration with b · energy < d + 1 has ch x y in the small set GridUn.Al η, for every x
    gs        **ch x y is in the small set or the polynomial cut-off g(pt3 x y) is at most ε, for every x and y**: the condition of ym/UnGrid
              on the cut-off, in the coordinates of the chart and without a condition on the holonomies
  The kernel in this chart is not compared with a product here.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.FibFlat
import ym.FibCut

namespace FlatChart

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open TwistGap (H4 qn qm qc)
open SheetSum (qo)
open CubeMono (I)
open SliceGp (Cf Un unG cfG vl vl_un)
open PolyInv (Ri Li)
open LinkInv (wn ln PN)
open SU2Char (cN)
open BoxKer (cu)
open SliceTree (Pb un dz)
open FlatLoss (join)
open GaugeAct (ga vl_ga ga_mu ga_on inv_ga)
open GridUn (Al)
open PolyLoss (asC)
open FibFlat (co bv bk Nf)

/-- the parameters (1, x) -/
def x1 (x : Cf ratR 3) : Cf ratR 4 := ((unG ratR).on, x)

section
variable (q m : Nat)

/-- the place of the base value of the link m + 3 + k among (1, x) -/
def bt (k : Nat) : Nat := match Nat.decEq (co (dz (cu (q + 1)) (un (cu (q + 1)) m (m + (3 + k))).1) (un (cu (q + 1)) m (m + (3 + k))).2) q with
  | isTrue _ => (un (cu (q + 1)) m (m + (3 + k))).2 + 1
  | isFalse _ => 0

theorem bt_v (x : Cf ratR 3) (k : Nat) : vl ratR 4 (x1 x) (bt q m k) = bk q m (vl ratR 3 x) (m + (3 + k)) := by
  unfold bt bk bv
  cases Nat.decEq (co (dz (cu (q + 1)) (un (cu (q + 1)) m (m + (3 + k))).1) (un (cu (q + 1)) m (m + (3 + k))).2) q with
  | isTrue _ => rfl
  | isFalse _ => rfl

/-- **the chart** -/
def ch (x : Cf ratR 3) (y : Cf ratR (m + m)) : Cf ratR (m + m) := ga 4 (m + m) (fun _ => 0) (bt q m) (x1 x) y
def hc (x : Cf ratR 3) (y : Cf ratR (m + m)) : Cf ratR (m + m) := ga 4 (m + m) (fun _ => 0) (bt q m) ((cfG ratR 4).iv (x1 x)) y

theorem ch_hc (x : Cf ratR 3) (y : Cf ratR (m + m)) : ch q m x (hc q m x y) = y := by
  refine (ga_mu 4 (m + m) _ _ (x1 x) ((cfG ratR 4).iv (x1 x)) y).trans ?_
  rw [(asC 4).ir, ga_on]
theorem hc_ch (x : Cf ratR 3) (y : Cf ratR (m + m)) : hc q m x (ch q m x y) = y := by
  refine (ga_mu 4 (m + m) _ _ ((cfG ratR 4).iv (x1 x)) (x1 x) y).trans ?_
  rw [(asC 4).il, ga_on]

/-- **the chart preserves the exact sums** -/
theorem inv (E : Nat) (w : Cf ratR (m + m) → Q) (l : List (Cf ratR (m + m))) (hq : ∀ F, PN E (m + m) F → Ri ratR (cfG ratR (m + m)) w l F ∧ Li ratR (cfG ratR (m + m)) w l F)
    (x : Cf ratR 3) (F : Cf ratR (m + m) → Q) (hF : PN E (m + m) F) :
    I ratR w l (fun y => F (hc q m x y)) = I ratR w l F ∧ I ratR w l (fun y => F (ch q m x y)) = I ratR w l F :=
  ⟨inv_ga 4 (m + m) E w l hq _ _ _ F hF, inv_ga 4 (m + m) E w l hq _ _ _ F hF⟩

theorem ch_v (x : Cf ratR 3) (y : Cf ratR (m + m)) (k : Nat) (hk : k < m + m) :
    vl ratR (m + m) (ch q m x y) k = qm ratR (vl ratR (m + m) y k) (qc ratR (bk q m (vl ratR 3 x) (m + (3 + k)))) := by
  refine (vl_ga 4 (m + m) (fun _ => 0) (bt q m) (x1 x) y k hk).trans ?_
  rw [bt_v]
  exact congrArg (fun z => qm ratR z (qc ratR (bk q m (vl ratR 3 x) (m + (3 + k))))) (RectStokes.one_qm ratR _)
end

section
variable (q m : Nat) (hV : (cu (q + 1)).1 * (cu (q + 1)).2.1 * (cu (q + 1)).2.2 = m + 1) (b s : Q) (b0 : ratO.le ratR.zero b) (bn : b ≠ ratR.zero) (s0 : ratO.le ratR.zero s) (d : Nat)
  (hs : ratO.le (ratR.add (cN ratR (d + 1)) (cN ratR (d + 1))) (ratR.mul b s))
  (η : Q) (η0 : ratO.le ratR.zero η) (η1 : ratO.le η ratR.one) (hη : ratO.le (ratR.mul (cN ratR (Nf q * Nf q)) s) (ratR.mul η η))

include hV b0 bn s0 hs η0 η1 hη in
/-- **small energy: the coordinates are small, for every x** -/
theorem ch_al (x : Cf ratR 3) (y : Cf ratR (m + m)) (hx : SliceCut.big (m + m + 3 + m) b (Pb (cu (q + 1)) m) d (SliceCut.pt3 (m + m) 3 m x y) = false) :
    Al η (m + m) (ch q m x y) := by
  refine FibCut.al_of η η0 η1 (m + m) _ (fun k hk => ?_)
  have e1 : ∀ i, i < m → vl ratR (m + m + 3 + m) (SliceCut.pt3 (m + m) 3 m x y) i = qo ratR := fun i hi =>
    (TreeHol.vl_jl (m + m + 3) m (cfG ratR m).on (join (m + m) 3 x y) i hi).trans (BlockMove.vl_on m i)
  have e2 : ∀ μ, μ < 3 → vl ratR (m + m + 3 + m) (SliceCut.pt3 (m + m) 3 m x y) (m + μ) = vl ratR 3 x μ := fun μ hμ =>
    (TreeHol.vl_jr (m + m + 3) m (cfG ratR m).on (join (m + m) 3 x y) μ).trans (TreeHol.vl_jl (m + m) 3 x y μ hμ)
  have e3 : vl ratR (m + m + 3 + m) (SliceCut.pt3 (m + m) 3 m x y) (m + (3 + k)) = vl ratR (m + m) y k :=
    (TreeHol.vl_jr (m + m + 3) m (cfG ratR m).on (join (m + m) 3 x y) (3 + k)).trans (TreeHol.vl_jr (m + m) 3 x y k)
  have lt : m + (3 + k) < m + m + 3 + m := Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.add_lt_add_left hk 3) m) (Nat.le_of_eq (by lib_nat))
  have r := FibFlat.flat_df q m (vl ratR (m + m + 3 + m) (SliceCut.pt3 (m + m) 3 m x y)) (vl_un ratR _ _) hV e1 s
    (SliceTorus.small (q + 1) m hV b s b0 bn s0 d hs (SliceCut.pt3 (m + m) 3 m x y) hx) s0 (m + (3 + k)) lt
  have eb : bk q m (fun μ => vl ratR (m + m + 3 + m) (SliceCut.pt3 (m + m) 3 m x y) (m + μ)) (m + (3 + k)) = bk q m (vl ratR 3 x) (m + (3 + k)) := by
    have h3 := (NuCode.nu_un (cu (q + 1)) m hV (m + (3 + k)) lt).2.1
    unfold bk bv
    cases Nat.decEq (co (dz (cu (q + 1)) (un (cu (q + 1)) m (m + (3 + k))).1) (un (cu (q + 1)) m (m + (3 + k))).2) q with
    | isTrue _ => exact e2 _ h3
    | isFalse _ => rfl
  rw [e3, eb, ← ch_v q m x y k hk] at r
  exact ratO.le_trans _ _ _ r hη

variable (ρ : Q) (ρ0 : ratO.le ratR.zero ρ) (hρ : ratO.le (ratR.mul ρ (ratR.add (cN ratR (Pb (cu (q + 1)) m).length) (cN ratR (Pb (cu (q + 1)) m).length))) ratR.one)
  (M M' : Nat) (e2 ε : Q) (he : ratO.le (ratR.mul b e2) (cN ratR (d + 1)))
  (hε : ratO.le (ratR.mul (cN ratR M') (PolyCut.pw ratR (ratR.add ratR.one (ratR.neg (ratR.mul ρ e2))) M)) ε)

include hV b0 bn s0 hs η0 η1 hη ρ0 hρ he hε in
/-- **the cut-off of the plaquettes is a cut-off around one point of the chart, for every value of the holonomies** -/
theorem gs (x : Cf ratR 3) (y : Cf ratR (m + m)) :
    Al η (m + m) (ch q m x y) ∨ ratO.le (PolySg.gq (m + m + 3 + m) (Pb (cu (q + 1)) m) ρ M M' (SliceCut.pt3 (m + m) 3 m x y)) ε := by
  cases hx : SliceCut.big (m + m + 3 + m) b (Pb (cu (q + 1)) m) d (SliceCut.pt3 (m + m) 3 m x y) with
  | false => exact Or.inl (ch_al q m hV b s b0 bn s0 d hs η η0 η1 hη x y hx)
  | true =>
    have t := of_cert ratR ratO (cN ratR (d + 1)) (ratR.mul b (SliceCut.df (m + m + 3 + m) (Pb (cu (q + 1)) m) (SliceCut.pt3 (m + m) 3 m x y))) _ (TrunStep.of_nn _ (LibIVTRoot.sgnQ_t _ hx)) rfl
    have t2 := ratO.le_trans _ _ _ he t
    rw [ratR.mul_comm b e2, ratR.mul_comm b (SliceCut.df _ _ _)] at t2
    exact Or.inr (FibCut.gq_sm (m + m + 3 + m) (Pb (cu (q + 1)) m) ρ ρ0 hρ M M' e2 ε hε _ (ratO.pos_cancel _ _ b b0 bn t2))
end

end FlatChart
#print axioms FlatChart.bt_v
#print axioms FlatChart.ch_hc
#print axioms FlatChart.hc_ch
#print axioms FlatChart.inv
#print axioms FlatChart.ch_v
#print axioms FlatChart.ch_al
#print axioms FlatChart.gs
