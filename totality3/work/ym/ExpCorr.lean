/-
  ym/ExpCorr — T45, CL1-b3 step 4b and CL3: the connected correlation of a lattice box at half the period is exponentially small in the side.
  The box has all sides sd r; w is a polynomial in the links of one time slice with |w| ≤ c on the group.  Nq (two insertions of w at half the
  period), Tq (one insertion) and tB (none) are those of ym/SliceCorr.
    kc_le       the constant: 64.83 · 4 c² (1 + ep j) ep j ≤ 5 c² 0.6483^(2^j)
    box_corr    a box with the losses 1 + e has |Nq Z − Tq²| ≤ 4 c² (1 + e) e Z², in the limit of the truncation
    corr_start  **after j doublings of all sides of a closed box: |Nq Z − Tq²| ≤ ec c j Z², ec c j = 4 c² (1 + ep j) ep j**
    corr_ls     the same from the condition of ym/ClosedOne on one box;  corr_small: for small β with no further hypothesis
  The number c is the bound of w, so the statement does not depend on the volume in any other way.  That some box closes is OneCell, which is
  proved for small β only.  Lean 4 core only, no axioms.
-/
import ym.ExpLoss

namespace ExpCorr

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing SliceKer LatKer BoxKer StepAct LimLe GSeq BoxIter BoxDbl
open HaarGenI (evC)
open IntPos (UC)
open RadMom (ab)
open YMChain (Pos)
open ClosedStep (cm sq le_cg sd hd)
open SideLim (dd)
open FluxSwap (PF s0 s0_ab pn_0)
open ClosedCyc (l le_dec Start)
open LossFall (Ls)
open SliceCorr (Nq Tq tB)
open TimeDecay (kc pw corr_hi corr_lo an_nn)
open ExpLoss (Lz ep ep_nn ep_le ep_eq o1)

/-- the space slice of the symmetric box -/
abbrev sl (r : Nat) : Tr := (sd r, sd r, sd r)

/-- the loss in the time direction, for the kernels -/
theorem time_of (g : Q) (r : Nat) (e : Q) (h : Lz g (r, r, r, r) e e e e) :
    Le (sq (An (sl r) g s0 (dd r))) (cm (ratR.add ratR.one e) (An (sl r) g s0 (dd (dd r)))) :=
  le_cg _ _ _ _ (fun m => congrArg (fun t => ratR.mul t t) (pn_0 m (sl r) (dd r) g).symm)
    (fun m => congrArg (ratR.mul (o1 e)) (pn_0 m (sl r) (dd (dd r)) g).symm) h.l3

/-- **the correlation bound of one box with the constant k** -/
def Cb (g : Q) (r : Nat) (w : MP) (k : Q) : Prop :=
  Le (fun m => ratR.mul (Nq (sl r) g s0 r w m) (tB (sl r) g s0 r m)) (fun m => ratR.add (sq (Tq (sl r) g s0 r w) m) (cm k (sq (An (sl r) g s0 (dd (dd r)))) m)) ∧
  Le (sq (Tq (sl r) g s0 r w)) (fun m => ratR.add (ratR.mul (Nq (sl r) g s0 r w m) (tB (sl r) g s0 r m)) (cm k (sq (An (sl r) g s0 (dd (dd r)))) m))

/-- w is bounded by c on the group -/
def Bw (r : Nat) (w : MP) (c : Q) : Prop := ∀ x : Cf, x.length = Sl (sl r) → UC x → ab ratR ratO (evC SU2.N w (cat [x, x])) c

/-- the constant after j doublings -/
def ec (c : Q) (j : Nat) : Q := kc c (ep j)

/-- **the constant is exponentially small** -/
theorem kc_le (c : Q) (j : Nat) : ratO.le (ratR.mul (l 648300) (ec c j)) (ratR.mul (ratR.mul (l 50000) (ratR.mul c c)) (pw (l 6483) j)) := by
  rw [← ep_eq j]
  unfold ec kc
  have e0 := ep_nn j
  have e1 := UVRec.to_sub ratR ratO _ _ (ep_le j)
  generalize ep j = e at *
  have u := le_dec .z (.l 648300) (by decide +kernel)
  have v := UVRec.to_sub ratR ratO _ _ (le_dec (.mul (.mul (.add .o .o) (.add .o .o)) (.add .o (.l 100))) (.l 50000) (by decide +kernel))
  have f := LimLe.add_nn _ _ (ratO.mul_nonneg _ _ (SphPos.sq0 (ratR.add ratR.one ratR.one)) e1) v
  have a := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ u (ratO.mul_nonneg _ _ (SphPos.sq0 c) e0)) f
  apply UVRec.of_sub ratR ratO
  refine ratO.le_trans _ _ _ a (R2aAbs.leq ratR ratO _ _ ?_)
  show ratR.mul (ratR.mul (l 648300) (ratR.mul (ratR.mul c c) e)) (ratR.add (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) (ratR.add (l 100) (ratR.neg e)))
    (ratR.add (l 50000) (ratR.neg (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) (ratR.add ratR.one (l 100)))))) = _
  generalize l 648300 = x
  generalize l 50000 = y
  generalize l 100 = z
  lib_ring

section
variable (g : Q) (hg : ratO.le ratR.zero g)
include hg

/-- **one box** -/
theorem box_corr (r : Nat) (e c : Q) (w : MP) (he : ratO.le ratR.zero e) (hc : ratO.le ratR.zero c) (hw : Bw r w c) (h : Lz g (r, r, r, r) e e e e) :
    Cb g r w (kc c e) :=
  ⟨corr_hi (sl r) g s0 hg s0_ab r e c w he hc (an_nn g hg r (dd r)) hw (time_of g r e h),
   corr_lo (sl r) g s0 hg s0_ab r e c w he hc (an_nn g hg r (dd r)) hw (time_of g r e h)⟩

/-- **all doublings of a closed box** -/
theorem corr_start (n : Nat) (h : Start g (n, n, n, n)) (j : Nat) (c : Q) (w : MP) (hc : ratO.le ratR.zero c) (hw : Bw (ClosedCyc.dn n j) w c) :
    Cb g (ClosedCyc.dn n j) w (ec c j) :=
  box_corr g hg _ _ c w (ep_nn j) hc hw (ExpLoss.exp_loss g hg n h j)

/-- **from the condition on one box** -/
theorem corr_ls (k : Nat) (h : Ls g k (l 10170)) : ∃ r, sd r = 2 ^ (k + 2 + 5) ∧ ∀ j, sd (ClosedCyc.dn r j) = 2 ^ (k + 2 + 5 + j) ∧
    ∀ (c : Q) (w : MP), ratO.le ratR.zero c → Bw (ClosedCyc.dn r j) w c → Cb g (ClosedCyc.dn r j) w (ec c j) := by
  obtain ⟨n0, e0, o⟩ := BandReach.one_of_ls g k h
  have s := FallIff.one_sym g hg n0 o
  have e5 := ClosedCyc.sd_pow n0 (k + 2) e0 5
  exact ⟨_, e5, fun j => ⟨ClosedCyc.sd_pow _ _ e5 j, fun c w hc hw => corr_start g hg _ s j c w hc hw⟩⟩

end

/-- **small β, no further hypothesis** -/
theorem corr_small : ∃ G0, Pos ratR ratO G0 ∧ ∃ k, ∀ g, ratO.le ratR.zero g → ratO.le (b2 g) G0 → ∃ r, sd r = 2 ^ (k + 2 + 5) ∧
    ∀ j, sd (ClosedCyc.dn r j) = 2 ^ (k + 2 + 5 + j) ∧ ∀ (c : Q) (w : MP), ratO.le ratR.zero c → Bw (ClosedCyc.dn r j) w c → Cb g (ClosedCyc.dn r j) w (ec c j) := by
  obtain ⟨G0, p0, k, h⟩ := RateLoc.one_small'
  exact ⟨G0, p0, k, fun g hg hl => corr_ls g hg k (h g hg hl)⟩

end ExpCorr

#print axioms ExpCorr.time_of
#print axioms ExpCorr.kc_le
#print axioms ExpCorr.box_corr
#print axioms ExpCorr.corr_start
#print axioms ExpCorr.corr_ls
#print axioms ExpCorr.corr_small
