/-
  ym/CutNo — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, part 34): the limit of the cut-off around one point.
  ym/SmallCo asks (1 − g(z)) V(x, z) ≤ η K₀ for a cut-off g, and ym/UnGrid asks g ≤ ε outside the configurations with all links near 1.
    m1c        the configuration with all links − 1
    ve_m1      the kernel has its largest value K₀ there
    not_al     it is not in the small set
    no_cut     **so both conditions together give 1 ≤ η + ε**: they do not hold with small η and ε, for any slice with at least one link
  The same happens at every flat configuration.  The configurations have to be taken up to the gauge group, or near all flat configurations.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.KerCont

namespace CutNo

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open YMChain (Pos)
open TwistGap (H4 qm qc qn)
open SliceGp (Un Cf vl vl_un ax)
open GaussSum (sm)
open TrunStep (Mx Ve)
open SU2Char (cN)
open GridUn KerCont

/-- − 1 -/
def mi : H4 Q := ⟨ratR.neg ratR.one, ⟨ratR.zero, ratR.zero, ratR.zero⟩⟩
theorem mi_un : qn ratR mi = ratR.one := by
  dsimp only [mi, TwistGap.qn, TwistGap.nr, TwistGap.dot]
  lib_ring

def m1c : (n : Nat) → Cf ratR n
  | 0 => ()
  | n + 1 => (⟨mi, mi_un⟩, m1c n)

theorem vl_m1 : ∀ n j, j < n → vl ratR n (m1c n) j = mi
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _ => rfl
  | n + 1, j + 1, h => vl_m1 n j (Nat.lt_of_succ_lt_succ h)

theorem s_self (x : H4 Q) (h : qn ratR x = ratR.one) : StepCost.S ratR x x = ratR.one := by
  refine Eq.trans ?_ h
  obtain ⟨y0, ⟨y1, y2, y3⟩⟩ := x
  dsimp only [StepCost.S, TwistGap.qn, TwistGap.nr, TwistGap.dot, TwistGap.qm, TwistGap.qc, TwistGap.ng]
  lib_ring

theorem pl_m1 : (qm ratR (qm ratR (qm ratR mi mi) (qc ratR mi)) (qc ratR mi)).w = ratR.one := by
  dsimp only [mi, TwistGap.dot, TwistGap.qm, TwistGap.qc, TwistGap.ng, TwistGap.ad, TwistGap.sc, TwistGap.cr]
  lib_ring

section
variable (n : Nat) (a b : Q) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (hP : ∀ p, p ∈ P → p.1 < n ∧ p.2.1 < n ∧ p.2.2.1 < n ∧ p.2.2.2 < n)

include hP in
theorem ax_m1 : ax ratR a b L P n (m1c n) (m1c n) = Mx a b L P := by
  have t : FlatStep.tp ratR L (vl ratR n (m1c n)) (vl ratR n (m1c n)) = ratR.mul (cN ratR L.length) ratR.one :=
    (CellLoss.sm_cg ratR _ (fun _ => ratR.one) (fun l => s_self _ (vl_un ratR n (m1c n) l)) L).trans (FlatStep.sm_ct ratR ratR.one L)
  have u : FlatStep.up ratR P (vl ratR n (m1c n)) = ratR.mul (cN ratR P.length) ratR.one :=
    (GaugeAct.sm_cgm _ (fun _ => ratR.one) P (fun p hp => by
      obtain ⟨h1, h2, h3, h4⟩ := hP p hp
      unfold FlatStep.pl
      rw [vl_m1 n _ h1, vl_m1 n _ h2, vl_m1 n _ h3, vl_m1 n _ h4]
      exact pl_m1)).trans (FlatStep.sm_ct ratR ratR.one P)
  show ratR.add (ratR.mul a (FlatStep.tp ratR L _ _)) (ratR.mul b (ratR.add (FlatStep.up ratR P _) (FlatStep.up ratR P _))) = _
  rw [t, u]
  unfold TrunStep.Mx
  lib_ring

include hP in
/-- **the largest value** -/
theorem ve_m1 (N : Nat) : Ve n a b L P N (m1c n) (m1c n) = K0 a b L P N := by
  rw [TruncGo.ve_e, ax_m1 n a b L P hP]
  rfl

theorem not_al (η : Q) (n : Nat) : ¬ Al η (n + 1) (m1c (n + 1)) := fun h => by
  obtain ⟨_, j, hj, _⟩ := h.1
  have e : ratR.mul j (ratR.add ratR.one (ratR.neg ratR.one)) = ratR.one := hj
  have z : ratR.mul j (ratR.add ratR.one (ratR.neg ratR.one)) = ratR.zero := by lib_ring
  exact LimLe.one_pos.2 (e.symm.trans z)
end

/-- **no cut-off around one point** -/
theorem no_cut (n : Nat) (a b : Q) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (hP : ∀ p, p ∈ P → p.1 < n + 1 ∧ p.2.1 < n + 1 ∧ p.2.2.1 < n + 1 ∧ p.2.2.2 < n + 1)
    (N : Nat) (kp : Pos ratR ratO (K0 a b L P N)) (g : Cf ratR (n + 1) → Q) (s η ε : Q) (gs : ∀ x, Al s (n + 1) x ∨ ratO.le (g x) ε)
    (hl : ∀ x z, ratO.le (ratR.mul (ratR.add ratR.one (ratR.neg (g z))) (Ve (n + 1) a b L P N x z)) (ratR.mul η (K0 a b L P N))) : ratO.le ratR.one (ratR.add η ε) := by
  have h := hl (m1c (n + 1)) (m1c (n + 1))
  rw [ve_m1 (n + 1) a b L P hP N, ratR.mul_comm _ (K0 a b L P N), ratR.mul_comm η] at h
  have h1 := to_sub ratR ratO _ _ (B3Box.cancelN ratR ratO _ _ _ kp h)
  cases gs (m1c (n + 1)) with
  | inl k => exact absurd k (not_al s n)
  | inr k => exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ h1 (to_sub ratR ratO _ _ k)) (by lib_ring)

end CutNo
#print axioms CutNo.mi_un
#print axioms CutNo.vl_m1
#print axioms CutNo.s_self
#print axioms CutNo.pl_m1
#print axioms CutNo.ax_m1
#print axioms CutNo.ve_m1
#print axioms CutNo.not_al
#print axioms CutNo.no_cut
