/-
  ym/DofSplit — T45, CL1-b3 (Band0, the change of the loss in β, step 47m-17l3): what is needed of the means of the action when they are written as a count plus a remainder.
  In ym/BetaTan the weight is exp(β L) with the insertion L of the action, so for a quadratic action β ⟨L⟩ = β (volume) − (degrees of freedom)/2.  Let
    b mh ≤ p Zh + rh        for the half box,        q Zf' + rf ≤ b mf'        for the full box at the old coupling,
  p, q such counts, and let 2 p ≤ q + c.
    split    then b (2 Zh mh) ≤ b (u mf') + (c K + e) Zf, if the remainders satisfy 2 Zh rh ≤ u rf + e Zf, and Zh² ≤ u Zf', Zh² ≤ K Zf
    div      the factor b taken out
    md       **so BetaTan.Md with D = (c K + e)/b**
  The part of the counts which grows with the volume cancels: only c is left.  The theorem does not say what the remainders are.  With rh = b mh it would say nothing; it is of use only
  with remainders from an identity such as ym/LinkPart for a gauge covariant field, and then the inequality of the remainders is what is OPEN.  BandDer.MeanB, BandPlaq.PlaqB, Band0 and
  T45 stay open.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.BandDer

namespace DofSplit

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing SphPos LimLe GSeq GBox BoxDbl SideLim FluxSwap ClosedStep ClosedCyc ClosedOne
open YMChain (Pos)
open LossFall (Ls fq fq_big)
open LossSplit (hq hq_big)
open BetaTan (Mh Mf Md)

section
variable (zh zf w mh mf rh rf : Sq) (b p q c u K e : Q)

/-- **the counts and the remainders** -/
theorem split (hz : Nb zh) (q0 : ratO.le ratR.zero q) (c0 : ratO.le ratR.zero c) (u0 : ratO.le ratR.zero u)
    (A : Le (fun m => ratR.mul b (mh m)) (fun m => ratR.add (ratR.mul p (zh m)) (rh m)))
    (B : Le (fun m => ratR.add (ratR.mul q (w m)) (rf m)) (fun m => ratR.mul b (mf m)))
    (C : Le (fun m => ratR.mul (ratR.add (zh m) (zh m)) (rh m)) (fun m => ratR.add (ratR.mul u (rf m)) (ratR.mul e (zf m))))
    (L : Le (fun m => ratR.mul (zh m) (zh m)) (fun m => ratR.mul u (w m)))
    (L' : Le (fun m => ratR.mul (zh m) (zh m)) (fun m => ratR.mul K (zf m)))
    (n : ratO.le (ratR.add p p) (ratR.add q c)) :
    Le (fun m => ratR.mul b (ratR.mul (ratR.add (zh m) (zh m)) (mh m))) (fun m => ratR.add (ratR.mul b (ratR.mul u (mf m))) (ratR.mul (ratR.add (ratR.mul c K) e) (zf m))) := by
  have a1 := cm_le (ratR.add ratR.one ratR.one) two_pos.1 _ _ (le_mul _ _ zh hz.bd hz.nn A)
  have a2 : Le (fun m => ratR.mul (ratR.add p p) (ratR.mul (zh m) (zh m))) (fun m => ratR.mul (ratR.add q c) (ratR.mul (zh m) (zh m))) := le_of _ _ (fun m => by
    have h := ratO.mul_nonneg _ _ (UVRec.to_sub ratR ratO _ _ n) (ratO.mul_nonneg _ _ (hz.nn m) (hz.nn m))
    refine UVRec.of_cert ratR ratO _ _ _ h ?_
    generalize ratR.mul (zh m) (zh m) = x
    lib_ring)
  have a3 := le_add _ _ _ _ (le_add _ _ _ _ (cm_le q q0 _ _ L) (cm_le c c0 _ _ L')) C
  have a4 := le_add _ _ _ _ (cm_le u u0 _ _ B) (le_ref (fun m => ratR.mul (ratR.add (ratR.mul c K) e) (zf m)))
  have a5 := le_add _ _ _ _ a2 (le_ref (fun m => ratR.mul (ratR.add (zh m) (zh m)) (rh m)))
  refine le_tran _ _ _ (le_cg _ (fun m => ratR.mul b (ratR.mul (ratR.add (zh m) (zh m)) (mh m))) _ (fun m => ratR.add (ratR.mul (ratR.add p p) (ratR.mul (zh m) (zh m))) (ratR.mul (ratR.add (zh m) (zh m)) (rh m))) (fun m => ?_) (fun m => ?_) a1) ?_
  · show ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (zh m) (ratR.mul b (mh m))) = _
    generalize zh m = x
    generalize mh m = y
    lib_ring
  · show ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (zh m) (ratR.add (ratR.mul p (zh m)) (rh m))) = _
    generalize zh m = x
    generalize rh m = y
    lib_ring
  refine le_tran _ _ _ a5 (le_tran _ _ _ (le_cg _ (fun m => ratR.add (ratR.mul (ratR.add q c) (ratR.mul (zh m) (zh m))) (ratR.mul (ratR.add (zh m) (zh m)) (rh m))) _
    (fun m => ratR.add (ratR.mul u (ratR.add (ratR.mul q (w m)) (rf m))) (ratR.mul (ratR.add (ratR.mul c K) e) (zf m))) (fun m => ?_) (fun m => ?_) a3) (le_cg _ _ _ _ (fun m => ?_) (fun m => ?_) a4))
  · show ratR.add (ratR.add (ratR.mul q (ratR.mul (zh m) (zh m))) (ratR.mul c (ratR.mul (zh m) (zh m)))) _ = _
    generalize ratR.mul (zh m) (zh m) = x
    generalize ratR.mul (ratR.add (zh m) (zh m)) (rh m) = y
    lib_ring
  · show ratR.add (ratR.add (ratR.mul q (ratR.mul u (w m))) (ratR.mul c (ratR.mul K (zf m)))) (ratR.add (ratR.mul u (rf m)) (ratR.mul e (zf m))) = _
    generalize w m = x
    generalize zf m = y
    generalize rf m = z
    lib_ring
  · rfl
  · show ratR.add (ratR.mul u (ratR.mul b (mf m))) _ = _
    generalize mf m = x
    generalize ratR.mul (ratR.add (ratR.mul c K) e) (zf m) = y
    lib_ring
end

/-- **the factor b taken out** -/
theorem div (x y z : Sq) (b D : Q) (hb : Pos ratR ratO b) (h : Le (fun m => ratR.mul b (x m)) (fun m => ratR.add (ratR.mul b (y m)) (ratR.mul D (z m)))) :
    Le x (fun m => ratR.add (y m) (ratR.mul (ratR.mul D (invQ b)) (z m))) := by
  have i : ratR.mul b (invQ b) = ratR.one := mul_invQ b hb.2
  refine le_cancel x _ (fun _ => b) b hb (fun _ => ratO.le_refl _) (le_cg _ _ _ _ (fun _ => rfl) (fun m => ?_) h)
  have a : ratR.mul b (ratR.add (y m) (ratR.mul (ratR.mul D (invQ b)) (z m))) = ratR.add (ratR.mul b (y m)) (ratR.mul (ratR.mul b (invQ b)) (ratR.mul D (z m))) := by
    generalize y m = s
    generalize z m = t
    generalize invQ b = j
    lib_ring
  rw [a, i, ratR.one_mul]

/-- **the means of the action from the counts and the remainders** -/
theorem md (k : Nat) (g g' u p q c K e : Q) (rh rf : Sq) (hg : ratO.le ratR.zero g) (hb : Pos ratR ratO (b2 g))
    (q0 : ratO.le ratR.zero q) (c0 : ratO.le ratR.zero c) (u0 : ratO.le ratR.zero u)
    (A : Le (fun m => ratR.mul (b2 g) (Mh k g m)) (fun m => ratR.add (ratR.mul p (PF (hq k) F0 (b2 g) m)) (rh m)))
    (B : Le (fun m => ratR.add (ratR.mul q (PF (fq k) F0 (b2 g') m)) (rf m)) (fun m => ratR.mul (b2 g) (Mf k g' m)))
    (C : Le (fun m => ratR.mul (ratR.add (PF (hq k) F0 (b2 g) m) (PF (hq k) F0 (b2 g) m)) (rh m)) (fun m => ratR.add (ratR.mul u (rf m)) (ratR.mul e (PF (fq k) F0 (b2 g) m))))
    (L : Le (fun m => ratR.mul (PF (hq k) F0 (b2 g) m) (PF (hq k) F0 (b2 g) m)) (fun m => ratR.mul u (PF (fq k) F0 (b2 g') m)))
    (L' : Ls g k K) (n : ratO.le (ratR.add p p) (ratR.add q c)) :
    Md k g g' u (ratR.mul (ratR.add (ratR.mul c K) e) (invQ (b2 g))) :=
  div (fun m => ratR.mul (ratR.add (PF (hq k) F0 (b2 g) m) (PF (hq k) F0 (b2 g) m)) (Mh k g m)) (fun m => ratR.mul u (Mf k g' m)) (PF (fq k) F0 (b2 g)) (b2 g) (ratR.add (ratR.mul c K) e) hb
    (split (PF (hq k) F0 (b2 g)) (PF (fq k) F0 (b2 g)) (PF (fq k) F0 (b2 g')) (Mh k g) (Mf k g') rh rf (b2 g) p q c u K e (pf_nb _ (hq_big k) F0 (b2 g) (b2_nn g hg)) q0 c0 u0 A B C L L' n)

end DofSplit
#print axioms DofSplit.split
#print axioms DofSplit.div
#print axioms DofSplit.md
