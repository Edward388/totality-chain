/-
  ym/KerCont — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, part 33): the kernel of a slice and its polynomial
  cut-off satisfy the conditions of continuity in ym/UnGrid.
    uc_ax      the action, as a function of one configuration, uniformly in the other
    uc_ve      the truncated kernel
    uc_gq      the polynomial weight of ym/PolySg
    ker        **for the kernel divided by its bound K₀: 1/K₀ ≤ V ≤ 1, and for every ε > 0 there is t < 1 such that V changes by at most ε in each
               variable under Dn t; the same for the weight**
  The weight of ym/PolySg is small where some plaquette is far from 1, not where some link is: the condition g ≤ ε outside the small set of
  ym/UnGrid does not hold for it, and is not treated here.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.LinkCont
import ym.PolySg
import ym.SlicePath

namespace KerCont

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open YMChain (Pos)
open TwistGap (H4 qm qc qn)
open SliceGp (Un Cf vl vl_un ax)
open GaussSum (sm)
open TrunStep (Mx Ve)
open SU2Char (cN)
open GridUn LinkCont
open PowMod (Mo)
open LinkIntegral (pwR)
open ExpProdE (sumR)
open ExpRat (cfQ)

section
variable {ι : Type} (n : Nat) (a b : Q) (L : List Nat) (P : List (Nat × Nat × Nat × Nat))

/-- the plaquettes -/
theorem uc_up : Uc (ι := ι) (fun _ (x : Cf ratR n) => FlatStep.up ratR P (vl ratR n x)) :=
  uc_sm (fun p _ x => FlatStep.pl ratR (vl ratR n x) p) (fun p => (uh_qm _ _ (uh_qm _ _ (uh_qm _ _ (uc_vl p.1) (uc_vl p.2.1)) (uh_qc _ (uc_vl p.2.2.1))) (uh_qc _ (uc_vl p.2.2.2))).w) P

theorem bd_up : ∃ B, ratO.le ratR.zero B ∧ ∀ y : Cf ratR n, RadMom.ab ratR ratO (FlatStep.up ratR P (vl ratR n y)) B := by
  obtain ⟨B, B0, h⟩ := (uc_up (ι := Unit) n P).bd
  exact ⟨B, B0, h ()⟩

/-- **the action** -/
theorem uc_ax : Uc (fun (y : Cf ratR n) x => ax ratR a b L P n x y) := by
  obtain ⟨B, B0, hB⟩ := bd_up n P
  exact uc_ad _ _ (uc_mu _ _ (uc_c a) (uc_sm (fun l y x => StepCost.S ratR (vl ratR n x l) (vl ratR n y l)) (fun l => (uh_qm _ _ (uc_vl l) (uh_qc _ (uh_i (fun y => vl ratR n y l) (fun y => vl_un ratR n y l)))).w) L))
    (uc_mu _ _ (uc_c b) (uc_ad _ _ (uc_up n P) (uc_i (fun y => FlatStep.up ratR P (vl ratR n y)) B B0 hB)))

theorem uc_ex (F : ι → Cf ratR n → Q) (h : Uc F) (N : Nat) : Uc (fun i x => ExpGain.ex N (F i x)) := by
  have k : ∀ m, Uc (fun i x => sumR ratR (fun k => ratR.mul (cfQ k) (pwR ratR (F i x) k)) m) := fun m => by
    induction m with
    | zero => exact uc_c ratR.zero
    | succ m ih => exact uc_ad _ _ ih (uc_mu _ _ (uc_c (cfQ m)) (uc_pr F h m))
  exact k (N + 1)

/-- **the kernel** -/
theorem uc_ve (N : Nat) : Uc (fun (y : Cf ratR n) x => Ve n a b L P N x y) :=
  uc_cg _ _ (fun y x => TruncGo.ve_e n a b L P N x y) (uc_ex n _ (uc_ad _ _ (uc_ax n a b L P) (uc_c (Mx a b L P))) N)

/-- **the weight** -/
theorem uc_gq (ρ : Q) (M M' : Nat) : Uc (ι := ι) (fun _ (x : Cf ratR n) => PolySg.gq n P ρ M M' x) := by
  have d : Uc (ι := ι) (fun _ (x : Cf ratR n) => SliceCut.df n P x) := uc_ad _ _ (uc_c (cN ratR P.length)) (uc_ng _ (uc_up n P))
  have u : Uc (ι := ι) (fun _ (x : Cf ratR n) => PolySg.uq n P ρ x) := uc_ad _ _ (uc_c ratR.one) (uc_ng _ (uc_mu _ _ (uc_c ρ) d))
  exact uc_ad _ _ (uc_c ratR.one) (uc_ng _ (uc_pw _ (uc_ad _ _ (uc_c ratR.one) (uc_ng _ (uc_pw _ u M))) M'))

theorem um_mo (F : ι → Cf ratR n → Q) (t ε : Q) (h : ∀ i x y, Dn t n x y → RadMom.ab ratR ratO (ratR.add (F i y) (ratR.neg (F i x))) ε) (i : ι) : Mo (Dn t n) ε (F i) :=
  fun x y d => of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ (h i x y d).1) (by lib_ring)

variable (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b)

/-- the bound of the kernel -/
def K0 (N : Nat) : Q := ExpGain.ex N (ratR.add (Mx a b L P) (Mx a b L P))
/-- the kernel divided by its bound -/
def Vn (N : Nat) (x y : Cf ratR n) : Q := ratR.mul (invQ (K0 a b L P N)) (Ve n a b L P N x y)

include a0 b0 in
/-- **the conditions on the kernel and the weight** -/
theorem ker (N : Nat) (ρ : Q) (M M' : Nat) : Pos ratR ratO (invQ (K0 a b L P N)) ∧ ratO.le (invQ (K0 a b L P N)) ratR.one ∧
    (∀ x y, ratO.le (invQ (K0 a b L P N)) (Vn n a b L P N x y) ∧ ratO.le (Vn n a b L P N x y) ratR.one) ∧
    ∀ ε, Pos ratR ratO ε → ∃ t, ratO.le ratR.zero t ∧ Pos ratR ratO (ratR.add ratR.one (ratR.neg t)) ∧ Mo (Dn t n) ε (PolySg.gq n P ρ M M') ∧
      (∀ y, Mo (Dn t n) ε (fun x => Vn n a b L P N x y)) ∧ (∀ x, Mo (Dn t n) ε (Vn n a b L P N x)) := by
  have bd := SlicePath.ve_bd n a b L P a0 b0 N
  have k1 : ratO.le ratR.one (K0 a b L P N) := ActLim.ex_one_le _ (by
    have m : ratO.le ratR.zero (Mx a b L P) := nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ a0 (CellPick.cn_nn _)) (ratO.mul_nonneg _ _ b0 (nn_add ratR ratO _ _ (CellPick.cn_nn _) (CellPick.cn_nn _)))
    exact nn_add ratR ratO _ _ m m) N
  have kp : Pos ratR ratO (K0 a b L P N) := BallMass.pos_up _ _ LimLe.one_pos k1
  have ip := SphPos.inv_pos _ kp
  have i1 : ratR.mul (K0 a b L P N) (invQ (K0 a b L P N)) = ratR.one := LibRat.mul_invQ _ kp.2
  have sy : ∀ x y : Cf ratR n, Ve n a b L P N x y = Ve n a b L P N y x := fun x y => by rw [TruncGo.ve_e, TruncGo.ve_e, GaugeAct.ax_cm]
  refine ⟨ip, ?_, fun x y => ⟨?_, ?_⟩, fun ε e0 => ?_⟩
  · have h := ratO.mul_nonneg _ _ ip.1 (to_sub ratR ratO _ _ k1)
    refine B3Box.cancelN ratR ratO _ _ _ kp ?_
    rw [i1]
    exact ratO.le_trans _ _ _ k1 (R2aAbs.leq ratR ratO _ _ (by lib_ring))
  · exact ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (by lib_ring)) (MeasLoss.ml _ ratR.one _ ip.1 (bd x y).1)
  · refine ratO.le_trans _ _ _ (MeasLoss.ml _ _ _ ip.1 (bd x y).2) (R2aAbs.leq ratR ratO _ _ ?_)
    exact (ratR.mul_comm _ _).trans i1
  · have v := uc_mu _ _ (uc_c (ι := Cf ratR n) (n := n) (invQ (K0 a b L P N))) (uc_ve n a b L P N)
    obtain ⟨t, t0, t1, h⟩ := two _ _ ε ε ((uc_gq (ι := Cf ratR n) n P ρ M M').mo ε e0) (v.mo ε e0)
    refine ⟨t, t0, t1, fun x y d => um_mo n _ t ε (fun i x y d => (h i x y d).1) x x y d, fun y => um_mo n _ t ε (fun i x y d => (h i x y d).2) y, fun x y z d => ?_⟩
    have q := um_mo n _ t ε (fun i x y d => (h i x y d).2) x y z d
    show ratO.le (ratR.mul _ (Ve n a b L P N x z)) (ratR.add (ratR.mul _ (Ve n a b L P N x y)) ε)
    rw [sy x z, sy x y]
    exact q
end

end KerCont
#print axioms KerCont.uc_up
#print axioms KerCont.bd_up
#print axioms KerCont.uc_ax
#print axioms KerCont.uc_ex
#print axioms KerCont.uc_ve
#print axioms KerCont.uc_gq
#print axioms KerCont.um_mo
#print axioms KerCont.ker
