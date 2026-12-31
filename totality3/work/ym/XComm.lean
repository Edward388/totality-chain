/-
  ym/XComm — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-3): the closing links of a slice with small plaquettes
  nearly commute.
  With the tree links 1 and all plaquettes of defect at most s (side q + 1, M = 4 (6 q (q+1) + 35 (q+1)²) + 8 (q+1)²):
    com_fu   the commutator of two holonomies of the comb gauge is a product of at most 8 L² factors of defect at most s
    x_com    **4 |x_μ × x_ν|² ≤ M² s for the vector parts of the closing links x_μ, x_ν**
    blk      the same for the coordinates x of a block pt3 x y which ym/SliceCut does not cut off, 2 (d + 1) ≤ b s
  The conjugation of ym/TreeHol drops out, since the defect of a commutator is invariant.  Lean 4 core only, no axioms.
-/
import ym.TreeHol

namespace XComm

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open YMChain UVRec TwistGap SheetSum RectStokes CombGauge TorusComb TorusNear NearComm
open SliceGp (Cf vl vl_un cfG)
open SU2Char (cN)
open BoxKer (cu)
open SliceTree (Pb)
open SliceTorus (Us us_un)
open FlatLoss (join)

section
variable {R : Type} (K : DetChain.CRing R)

theorem cmb5 (a b hm hn : H4 R) (um : qn K hm = K.one) (un : qn K hn = K.one) :
    qm K (qm K (qm K (qm K (qm K a (qc K hm)) (cj K hm (qm K b (qc K hn)))) (qm K (qm K hm hn) (qc K (qm K hn hm)))) (cj K hn (qc K (qm K a (qc K hm))))) (qc K (qm K b (qc K hn))) =
      qm K (qm K a b) (qc K (qm K b a)) := by
  unfold cj
  repeat rw [qc_qm]
  repeat rw [qcc K]
  repeat rw [qm_assoc]
  repeat (first | rw [can K hm _ um] | rw [can K hn _ un])

theorem cmb_g (g x y : H4 R) (ug : qn K g = K.one) :
    qm K (qm K (qm K (qm K g x) (qc K g)) (qm K (qm K g y) (qc K g))) (qc K (qm K (qm K (qm K g y) (qc K g)) (qm K (qm K g x) (qc K g)))) =
      qm K (qm K g (qm K (qm K x y) (qc K (qm K y x)))) (qc K g) := by
  repeat rw [qc_qm]
  repeat rw [qcc K]
  repeat rw [qm_assoc]
  repeat rw [can K g _ ug]
end

section
variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (s : R) (U : Nat → Nat → Nat → Nat → Nat → H4 R) (hU : ∀ i j k l μ, qn K (U i j k l μ) = K.one)
include hU

/-- **the commutator of two holonomies as a product of small factors** -/
theorem com_fu (hs : Sm K O s U) (L : Nat) (per : ∀ z ρ μ, Uc U (sft L z ρ) μ = Uc U z μ) (μ ν : Nat) :
    Fu K O (qm K (qm K (Hol K U L μ (0, 0, 0, 0)) (Hol K U L ν (0, 0, 0, 0))) (qc K (qm K (Hol K U L ν (0, 0, 0, 0)) (Hol K U L μ (0, 0, 0, 0))))) (8 * (L * L)) s := by
  have b : ∀ ρ τ i, i < L → Fu K O (V K (Pc K U) (Uc U) (fun z μ => sft 1 z μ) (it (fun z μ => sft 1 z μ) ρ (0, 0, 0, 0) i) ρ) (L + L) s ∧
      Fu K O (V K (Pc K U) (Uc U) (fun z μ => sft 1 z μ) (sft L (it (fun z μ => sft 1 z μ) ρ (0, 0, 0, 0) i) τ) ρ) (L + L) s := fun ρ τ i hi => by
    rw [it_sft]
    have a1 : ht (sft i (0, 0, 0, 0) ρ) ≤ L := Nat.le_trans (ht_sft i (0, 0, 0, 0) ρ) (Nat.le_trans (Nat.le_of_eq (Nat.zero_add i)) (Nat.le_of_lt hi))
    exact ⟨fu_mono K O s _ _ _ (vlk K O s U hU hs _ ρ) (Nat.le_trans a1 (Nat.le_add_right _ _)),
      fu_mono K O s _ _ _ (vlk K O s U hU hs _ ρ) (Nat.le_trans (ht_sft L _ τ) (Nat.add_le_add_right a1 L))⟩
  have c := hol_com K O s (Pc K U) (Uc U) (fun z μ => sft 1 z μ) (fun ρ z => sft L z ρ) (fun z => u3 K U hU _ _ _ _) (fun z μ => hU _ _ _ _ _) L μ ν (0, 0, 0, 0)
    (fun ρ z => (it_sft z ρ L).symm) (sft_com L L _ μ ν) (fun z => per z μ ν) (fun z => per z ν μ) (fun z => sft_com L 1 z μ ν) (fun z => sft_com L 1 z ν μ) (L + L) (b ν μ) (b μ ν)
  rw [show L * (L + L + (L + L)) + L * (L + L + (L + L)) = 8 * (L * L) by lib_nat] at c
  exact c
end

section
variable (q m : Nat) (u : Nat → H4 Q) (hu : ∀ i, qn ratR (u i) = ratR.one) (hV : (cu (q + 1)).1 * (cu (q + 1)).2.1 * (cu (q + 1)).2.2 = m + 1)
  (hT : ∀ i, i < m → u i = qo ratR)

include hu hV hT in
/-- **the closing links nearly commute** -/
theorem x_com (s : Q) (s0 : ratO.le ratR.zero s) (hs : Sm ratR ratO s (Us (q + 1) m u)) (μ ν : Nat) (hμ : μ < 3) (hν : ν < 3) :
    ratO.le (ratR.mul (cN ratR 4) (nr ratR (cr ratR (u (m + μ)).v (u (m + ν)).v))) (ratR.mul (cN ratR (((q * (3 * (q + 1)) + ((q + 1) * (3 * (q + 1)) + 32 * ((q + 1) * (q + 1))) + q * (3 * (q + 1))) + (q * (3 * (q + 1)) + ((q + 1) * (3 * (q + 1)) + 32 * ((q + 1) * (q + 1))) + q * (3 * (q + 1))) + 8 * ((q + 1) * (q + 1)) + (q * (3 * (q + 1)) + ((q + 1) * (3 * (q + 1)) + 32 * ((q + 1) * (q + 1))) + q * (3 * (q + 1))) + (q * (3 * (q + 1)) + ((q + 1) * (3 * (q + 1)) + 32 * ((q + 1) * (q + 1))) + q * (3 * (q + 1)))) * ((q * (3 * (q + 1)) + ((q + 1) * (3 * (q + 1)) + 32 * ((q + 1) * (q + 1))) + q * (3 * (q + 1))) + (q * (3 * (q + 1)) + ((q + 1) * (3 * (q + 1)) + 32 * ((q + 1) * (q + 1))) + q * (3 * (q + 1))) + 8 * ((q + 1) * (q + 1)) + (q * (3 * (q + 1)) + ((q + 1) * (3 * (q + 1)) + 32 * ((q + 1) * (q + 1))) + q * (3 * (q + 1))) + (q * (3 * (q + 1)) + ((q + 1) * (3 * (q + 1)) + 32 * ((q + 1) * (q + 1))) + q * (3 * (q + 1)))))) s) := by
  have U1 := us_un (q + 1) m u hu
  have uP : ∀ z, qn ratR (Pc ratR (Us (q + 1) m u) z) = ratR.one := fun z => u3 ratR _ U1 _ _ _ _
  have uH : ∀ ρ, qn ratR (Hol ratR (Us (q + 1) m u) (q + 1) ρ (0, 0, 0, 0)) = ratR.one := fun ρ => hol_un ratR (Pc ratR (Us (q + 1) m u)) (fun ρ z => sft (q + 1) z ρ) uP ρ _
  have Fm := TreeHol.closing q m u hu hV hT s hs μ hμ
  have Fn := TreeHol.closing q m u hu hV hT s hs ν hν
  have C := com_fu ratR ratO s (Us (q + 1) m u) U1 hs (q + 1) (fun z ρ μ => SliceTorus.per (q + 1) m u hV z μ ρ) μ ν
  have f := fu_mul ratR ratO s _ _ _ _ (fu_mul ratR ratO s _ _ _ _ (fu_mul ratR ratO s _ _ _ _ (fu_mul ratR ratO s _ _ _ _ Fm (fu_cj ratR ratO s (Hol ratR (Us (q + 1) m u) (q + 1) μ (0, 0, 0, 0)) _ _ (uH μ) Fn)) C)
    (fu_cj ratR ratO s (Hol ratR (Us (q + 1) m u) (q + 1) ν (0, 0, 0, 0)) _ _ (uH ν) (fu_inv ratR ratO s _ _ Fm))) (fu_inv ratR ratO s _ _ Fn)
  rw [cmb5 ratR (qm ratR (qm ratR (Pc ratR (Us (q + 1) m u) (q, q, q, 0)) (u (m + μ))) (qc ratR (Pc ratR (Us (q + 1) m u) (q, q, q, 0)))) (qm ratR (qm ratR (Pc ratR (Us (q + 1) m u) (q, q, q, 0)) (u (m + ν))) (qc ratR (Pc ratR (Us (q + 1) m u) (q, q, q, 0)))) (Hol ratR (Us (q + 1) m u) (q + 1) μ (0, 0, 0, 0)) (Hol ratR (Us (q + 1) m u) (q + 1) ν (0, 0, 0, 0)) (uH μ) (uH ν),
    cmb_g ratR (Pc ratR (Us (q + 1) m u) (q, q, q, 0)) (u (m + μ)) (u (m + ν)) (uP _)] at f
  have d := fu_df ratR ratO s one_nn s0 _ _ f
  rw [df_conj ratR _ _ (uP _), com_df ratR _ _ (hu _) (hu _)] at d
  exact d
end

section
variable (q m : Nat) (hV : (cu (q + 1)).1 * (cu (q + 1)).2.1 * (cu (q + 1)).2.2 = m + 1) (b s : Q) (b0 : ratO.le ratR.zero b) (bn : b ≠ ratR.zero) (s0 : ratO.le ratR.zero s) (d : Nat)
  (hs : ratO.le (ratR.add (cN ratR (d + 1)) (cN ratR (d + 1))) (ratR.mul b s))
  (x : Cf ratR 3) (y : Cf ratR (m + m)) (hx : SliceCut.big (m + m + 3 + m) b (Pb (cu (q + 1)) m) d (SliceCut.pt3 (m + m) 3 m x y) = false)

include hV b0 bn s0 hs hx in
/-- **the coordinates x of a block which is not cut off nearly commute** -/
theorem blk (μ ν : Nat) (hμ : μ < 3) (hν : ν < 3) :
    ratO.le (ratR.mul (cN ratR 4) (nr ratR (cr ratR (vl ratR 3 x μ).v (vl ratR 3 x ν).v))) (ratR.mul (cN ratR (((q * (3 * (q + 1)) + ((q + 1) * (3 * (q + 1)) + 32 * ((q + 1) * (q + 1))) + q * (3 * (q + 1))) + (q * (3 * (q + 1)) + ((q + 1) * (3 * (q + 1)) + 32 * ((q + 1) * (q + 1))) + q * (3 * (q + 1))) + 8 * ((q + 1) * (q + 1)) + (q * (3 * (q + 1)) + ((q + 1) * (3 * (q + 1)) + 32 * ((q + 1) * (q + 1))) + q * (3 * (q + 1))) + (q * (3 * (q + 1)) + ((q + 1) * (3 * (q + 1)) + 32 * ((q + 1) * (q + 1))) + q * (3 * (q + 1)))) * ((q * (3 * (q + 1)) + ((q + 1) * (3 * (q + 1)) + 32 * ((q + 1) * (q + 1))) + q * (3 * (q + 1))) + (q * (3 * (q + 1)) + ((q + 1) * (3 * (q + 1)) + 32 * ((q + 1) * (q + 1))) + q * (3 * (q + 1))) + 8 * ((q + 1) * (q + 1)) + (q * (3 * (q + 1)) + ((q + 1) * (3 * (q + 1)) + 32 * ((q + 1) * (q + 1))) + q * (3 * (q + 1))) + (q * (3 * (q + 1)) + ((q + 1) * (3 * (q + 1)) + 32 * ((q + 1) * (q + 1))) + q * (3 * (q + 1)))))) s) := by
  have e1 : ∀ i, i < m → vl ratR (m + m + 3 + m) (SliceCut.pt3 (m + m) 3 m x y) i = qo ratR := fun i hi =>
    (TreeHol.vl_jl (m + m + 3) m (cfG ratR m).on (join (m + m) 3 x y) i hi).trans (BlockMove.vl_on m i)
  have e2 : ∀ ρ, ρ < 3 → vl ratR (m + m + 3 + m) (SliceCut.pt3 (m + m) 3 m x y) (m + ρ) = vl ratR 3 x ρ := fun ρ hρ =>
    (TreeHol.vl_jr (m + m + 3) m (cfG ratR m).on (join (m + m) 3 x y) ρ).trans (TreeHol.vl_jl (m + m) 3 x y ρ hρ)
  have c := x_com q m (vl ratR (m + m + 3 + m) (SliceCut.pt3 (m + m) 3 m x y)) (vl_un ratR _ _) hV e1 s s0
    (SliceTorus.small (q + 1) m hV b s b0 bn s0 d hs (SliceCut.pt3 (m + m) 3 m x y) hx) μ ν hμ hν
  rw [e2 μ hμ, e2 ν hν] at c
  exact c
end

end XComm

#print axioms XComm.com_fu
#print axioms XComm.x_com
#print axioms XComm.blk
