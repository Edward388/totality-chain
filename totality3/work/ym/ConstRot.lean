/-
  ym/ConstRot — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d4, part 2): a constant gauge rotation in the
  chart.
    rt        the rotation of a configuration by a constant g: every link u becomes g u g*
    bk_rt     the base links follow the holonomies
    rot       **the chart is equivariant: g emb(x, y) g* = emb(g x g*, g y g*), link by link**
    full      **a gauge transformation h_i = k_i g acts on a point of the chart as the transformation k on the rotated point**
  With ym/GaugeNear (k near 1) the average over the gauge transformations is one average over a constant g, which acts on x and y by
  conjugation, and one over transformations near 1.  The two averages are not separated here.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.ChartQuad

namespace ConstRot

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open TwistGap (H4 qn qm qc)
open SheetSum (qo)
open RectStokes (qm_assoc inv_l inv_r one_qm qm_one qc_qm)
open SliceGp (Cf Un vl vl_un)
open FibFlat (bk bv)
open KerChart (emb)
open ChartQuad (hc_v em_1 em_2 em_3)

/-- conjugation -/
def cg (g u : H4 Q) : H4 Q := qm ratR (qm ratR g u) (qc ratR g)

theorem cg_o (g : H4 Q) (ug : qn ratR g = ratR.one) : cg g (qo ratR) = qo ratR := by
  unfold cg
  rw [qm_one, inv_r ratR g ug]
theorem cg_mu (g u w : H4 Q) (ug : qn ratR g = ratR.one) : cg g (qm ratR u w) = qm ratR (cg g u) (cg g w) := by
  unfold cg
  have e : qm ratR (qm ratR (qm ratR g u) (qc ratR g)) (qm ratR (qm ratR g w) (qc ratR g)) = qm ratR (qm ratR g u) (qm ratR (qm ratR (qm ratR (qc ratR g) g) w) (qc ratR g)) := by
    repeat rw [qm_assoc]
  rw [e, inv_l ratR g ug, one_qm]
  repeat rw [qm_assoc]

/-- the rotated configuration -/
def rt (n : Nat) (g : Un ratR) (x : Cf ratR n) : Cf ratR n := GaugeAct.ga 1 n (fun _ => 0) (fun _ => 0) (g, ()) x

theorem rt_v (n : Nat) (g : Un ratR) (x : Cf ratR n) (i : Nat) (hi : i < n) : vl ratR n (rt n g x) i = cg g.1 (vl ratR n x i) :=
  GaugeAct.vl_ga 1 n (fun _ => 0) (fun _ => 0) (g, ()) x i hi

section
variable (q m : Nat)

theorem bk_rt (hV : (BoxKer.cu (q + 1)).1 * (BoxKer.cu (q + 1)).2.1 * (BoxKer.cu (q + 1)).2.2 = m + 1) (g : Un ratR) (x : Cf ratR 3) (i : Nat) (hi : i < m + m + 3 + m) :
    bk q m (vl ratR 3 (rt 3 g x)) i = cg g.1 (bk q m (vl ratR 3 x) i) := by
  have h3 := (NuCode.nu_un (BoxKer.cu (q + 1)) m hV i hi).2.1
  unfold FibFlat.bk FibFlat.bv
  cases Nat.decEq (FibFlat.co (SliceTree.dz (BoxKer.cu (q + 1)) (SliceTree.un (BoxKer.cu (q + 1)) m i).1) (SliceTree.un (BoxKer.cu (q + 1)) m i).2) q with
  | isTrue _ => exact rt_v 3 g x _ h3
  | isFalse _ => exact (cg_o g.1 g.2).symm

/-- **the chart is equivariant under constant rotations** -/
theorem rot (hV : (BoxKer.cu (q + 1)).1 * (BoxKer.cu (q + 1)).2.1 * (BoxKer.cu (q + 1)).2.2 = m + 1) (g : Un ratR) (z : Cf ratR 3 × Cf ratR (m + m)) (l : Nat)
    (hl : l < m + m + 3 + m) : cg g.1 (vl ratR (m + m + 3 + m) (emb q m z) l) = vl ratR (m + m + 3 + m) (emb q m (rt 3 g z.1, rt (m + m) g z.2)) l := by
  cases Nat.lt_or_ge l m with
  | inl h => rw [em_1 q m z l h, em_1 q m _ l h, cg_o g.1 g.2]
  | inr h =>
    obtain ⟨i, e⟩ := ConcHalf.le_ex m l h
    subst e
    cases Nat.lt_or_ge i 3 with
    | inl h3 => rw [em_2 q m z i h3, em_2 q m _ i h3, rt_v 3 g z.1 i h3]
    | inr h3 =>
      obtain ⟨k, e⟩ := ConcHalf.le_ex 3 i h3
      subst e
      have hk : k < m + m := by
        cases Nat.lt_or_ge k (m + m) with
        | inl hk => exact hk
        | inr hk => exact absurd hl (Nat.not_lt_of_le (Nat.le_trans (Nat.le_of_eq (by lib_nat)) (Nat.add_le_add_left (Nat.add_le_add_left hk 3) m)))
      rw [em_3 q m z k, em_3 q m _ k, hc_v q m z.1 z.2 k hk, hc_v q m (rt 3 g z.1) (rt (m + m) g z.2) k hk, bk_rt q m hV g z.1 _ hl, rt_v (m + m) g z.2 k hk, cg_mu _ _ _ g.2]

/-- **a small transformation after a constant rotation** -/
theorem full (hV : (BoxKer.cu (q + 1)).1 * (BoxKer.cu (q + 1)).2.1 * (BoxKer.cu (q + 1)).2.2 = m + 1) (v : Nat) (s t : Nat → Nat) (h k : Cf ratR v) (g : Un ratR)
    (z : Cf ratR 3 × Cf ratR (m + m)) (l : Nat) (hl : l < m + m + 3 + m) (hs : vl ratR v h (s l) = qm ratR (vl ratR v k (s l)) g.1) (ht : vl ratR v h (t l) = qm ratR (vl ratR v k (t l)) g.1) :
    vl ratR (m + m + 3 + m) (GaugeAct.ga v (m + m + 3 + m) s t h (emb q m z)) l =
      vl ratR (m + m + 3 + m) (GaugeAct.ga v (m + m + 3 + m) s t k (emb q m (rt 3 g z.1, rt (m + m) g z.2))) l := by
  rw [GaugeAct.vl_ga v (m + m + 3 + m) s t h (emb q m z) l hl, GaugeAct.vl_ga v (m + m + 3 + m) s t k _ l hl, ← rot q m hV g z l hl, hs, ht, qc_qm]
  unfold cg
  repeat rw [qm_assoc]
end

end ConstRot
#print axioms ConstRot.cg_o
#print axioms ConstRot.cg_mu
#print axioms ConstRot.rt_v
#print axioms ConstRot.bk_rt
#print axioms ConstRot.rot
#print axioms ConstRot.full
