/-
  ym/SliceCorr — T45, CL1-b3 step 4b, route (2): correlations and losses in the time direction of the lattice box.
  An L g σ n is the partition function of the box with slice L and n + 1 time steps (ym/BoxDbl); ta' is the same as a trace of a product of
  truncated kernels, and the two have the same limit (BoxDbl.ta_cl).
    slice_corr  for a polynomial w in the links of one time slice with |w| ≤ c, and A = ta' at t = 2(n+1) steps, B = ta' at 2 t steps:
                **|Nq B − Tq²| ≤ 4 c² A² (A² − B)** at every truncation; Nq / B is the correlation of w at distance t in the period 2 t
                and Tq / B its mean
    slice_loss  B² + 2 A² B ≤ A⁴ + 2 C, C = ta' at 4 t steps
    an_loss     **the same for the partition functions, in the limit of the truncation**
    an_sq       **if A² ≤ (1 + ε) B then (2 − ε²) B² ≤ 2 C**: doubling the time takes the loss 1 + ε to at most 1 / (1 − ε²/2)
  No constant depends on the sides of the box, and there are no eigenvalues.  Lean 4 core only, no axioms.
-/
import ym.WedgeLoss
import ym.ClosedOne

namespace SliceCorr

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing SliceKer LatKer BoxKer StepAct LimLe GSeq BoxIter BoxDbl
open HaarGenI (evC)
open IntPos (UC)
open TwistBox (St)
open RadMom (ab)
open ExpRat (cfQ)
open TimeLay (pr)
open ClosedStep (cm sq le_cg)
open GramCorr (Nc Tc Gp Zz)

section
variable (L : Tr) (g : Q) (σ : Tr → Nat × Nat → Q)

/-- the kernel of 2(n+1) steps, and its constant -/
abbrev Kn (n m : Nat) : MP := kp (Sl L) (Vm L g σ m) (n + n + 1)
abbrev pn (n m : Nat) : Q := pr (fun _ => cfQ (od m)) (n + n + 1 + 1)

theorem pn_nn (n m : Nat) : ratO.le ratR.zero (pn n m) := (pr_pos _ (cf_pos (od m)) _).1

theorem pn_dbl (n m : Nat) : pr (fun _ => cfQ (od m)) (n + n + 1 + (n + n + 1) + 1 + 1) = ratR.mul (pn n m) (pn n m) := by
  rw [show n + n + 1 + (n + n + 1) + 1 + 1 = n + n + 1 + 1 + (n + n + 1 + 1) by lib_nat, pr_add]

/-- the traces at t, 2t and 4t steps -/
abbrev tA (n : Nat) : Sq := ta' L g σ (n + n + 1)
abbrev tB (n : Nat) : Sq := tA L g σ (n + n + 1)
abbrev tC (n : Nat) : Sq := tB L g σ (n + n + 1)

/-- the two insertions of w, and one insertion -/
def Nq (n : Nat) (w : MP) : Sq := fun m => ratR.mul (ratR.mul (pn n m) (pn n m)) (Nc (Sl L) (Kn L g σ n m) w)
def Tq (n : Nat) (w : MP) : Sq := fun m => ratR.mul (ratR.mul (pn n m) (pn n m)) (Tc (Sl L) (Kn L g σ n m) w)

theorem b_eq (n m : Nat) : tB L g σ n m = ratR.mul (ratR.mul (pn n m) (pn n m)) (Zz (Sl L) (Kn L g σ n m)) := by
  rw [GramCorr.zz_tr (Sl L) (Vm L g σ m) (vsy L g σ m) n, ← pn_dbl]
  rfl

theorem a_eq (n m : Nat) : tA L g σ n m = ratR.mul (pn n m) (tr (Sl L) (Kn L g σ n m)) := rfl

/-- **the connected correlation at half the period** -/
theorem slice_corr (n m : Nat) (w : MP) (c : Q) (hc : ratO.le ratR.zero c)
    (hw : ∀ x : Cf, x.length = Sl L → UC x → ab ratR ratO (evC SU2.N w (cat [x, x])) c) :
    ab ratR ratO (ratR.add (ratR.mul (Nq L g σ n w m) (tB L g σ n m)) (ratR.neg (ratR.mul (Tq L g σ n w m) (Tq L g σ n w m))))
      (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one))
        (ratR.mul (ratR.mul (ratR.mul c c) (ratR.mul (tA L g σ n m) (tA L g σ n m))) (ratR.add (ratR.mul (tA L g σ n m) (tA L g σ n m)) (ratR.neg (tB L g σ n m))))) := by
  have q := GramCorr.corr_kp (Sl L) (Vm L g σ m) (vsy L g σ m) n w c hc hw
  have p0 := ratO.mul_nonneg _ _ (pn_nn n m) (pn_nn n m)
  have r := RadMom.ab_mul ratR ratO _ _ _ (ratO.mul_nonneg _ _ p0 p0) q
  rw [b_eq, a_eq]
  unfold Nq Tq
  unfold Gp at r
  generalize Nc (Sl L) (Kn L g σ n m) w = N at *
  generalize Tc (Sl L) (Kn L g σ n m) w = T at *
  generalize Zz (Sl L) (Kn L g σ n m) = Z at *
  generalize tr (Sl L) (Kn L g σ n m) = z at *
  generalize pn n m = p at *
  have x1 : ∀ x x' b b' : Q, x = x' → b = b' → ab ratR ratO x b → ab ratR ratO x' b' := fun x x' b b' p q h => by
    rw [← p, ← q]
    exact h
  refine x1 _ _ _ _ ?_ ?_ r
  · lib_ring
  · lib_ring

/-- **the traces at t, 2t and 4t steps** -/
theorem slice_loss (n m : Nat) :
    ratO.le (ratR.add (ratR.mul (tB L g σ n m) (tB L g σ n m)) (ratR.add (ratR.mul (ratR.mul (tA L g σ n m) (tA L g σ n m)) (tB L g σ n m)) (ratR.mul (ratR.mul (tA L g σ n m) (tA L g σ n m)) (tB L g σ n m))))
      (ratR.add (ratR.mul (ratR.mul (tA L g σ n m) (tA L g σ n m)) (ratR.mul (tA L g σ n m) (tA L g σ n m))) (ratR.add (tC L g σ n m) (tC L g σ n m))) := by
  have q := UVRec.to_sub ratR ratO _ _ (WedgeLoss.gap_sq (Sl L) (Vm L g σ m) (vsy L g σ m) n)
  have p0 := ratO.mul_nonneg _ _ (pn_nn n m) (pn_nn n m)
  have r := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ p0 p0) q
  have eC : tC L g σ n m = ratR.mul (ratR.mul (pn (n + n + 1) m) (pn (n + n + 1) m)) (Zz (Sl L) (Kn L g σ (n + n + 1) m)) := b_eq L g σ (n + n + 1) m
  have eB : tB L g σ n m = ratR.mul (ratR.mul (pn n m) (pn n m)) (tr (Sl L) (Kn L g σ (n + n + 1) m)) := by
    rw [← pn_dbl]
    rfl
  have e2 : pn (n + n + 1) m = ratR.mul (pn n m) (pn n m) := pn_dbl n m
  have eZ : Zz (Sl L) (Kn L g σ n m) = tr (Sl L) (Kn L g σ (n + n + 1) m) := GramCorr.zz_tr (Sl L) (Vm L g σ m) (vsy L g σ m) n
  apply UVRec.of_sub ratR ratO
  rw [eC, eB, a_eq, e2]
  unfold Gp at r
  rw [eZ] at r
  refine ratO.le_trans _ _ _ r (R2aAbs.leq ratR ratO _ _ ?_)
  generalize tr (Sl L) (Kn L g σ (n + n + 1) m) = Y
  generalize Zz (Sl L) (Kn L g σ (n + n + 1) m) = Z
  generalize tr (Sl L) (Kn L g σ n m) = z
  generalize pn n m = p
  lib_ring

end

section
variable (L : Tr) (g : Q) (σ : Tr → Nat × Nat → Q) (hg : ratO.le ratR.zero g) (hσ : ∀ z p, ab ratR ratO (σ z p) ratR.one) (n : Nat)
include hg hσ

/-- **the partition functions at t, 2t and 4t steps** -/
theorem an_loss :
    Le (fun m => ratR.add (sq (An L g σ (n + n + 1 + (n + n + 1) + 1)) m)
        (ratR.add (ratR.mul (sq (An L g σ (n + n + 1)) m) (An L g σ (n + n + 1 + (n + n + 1) + 1) m)) (ratR.mul (sq (An L g σ (n + n + 1)) m) (An L g σ (n + n + 1 + (n + n + 1) + 1) m))))
      (fun m => ratR.add (sq (sq (An L g σ (n + n + 1))) m)
        (ratR.add (An L g σ (n + n + 1 + (n + n + 1) + 1 + (n + n + 1 + (n + n + 1) + 1) + 1) m) (An L g σ (n + n + 1 + (n + n + 1) + 1 + (n + n + 1 + (n + n + 1) + 1) + 1) m))) := by
  have a := ta_cl L g σ hg hσ (n + n + 1)
  have b := ta_cl L g σ hg hσ (n + n + 1 + (n + n + 1) + 1)
  have c := ta_cl L g σ hg hσ (n + n + 1 + (n + n + 1) + 1 + (n + n + 1 + (n + n + 1) + 1) + 1)
  have ba := an_bd L g σ hg hσ (n + n + 1)
  have bb := an_bd L g σ hg hσ (n + n + 1 + (n + n + 1) + 1)
  have a2 := mul_cl _ _ _ _ a a ba ba
  have ba2 := bd_mul _ _ ba ba
  have x := mul_cl _ _ _ _ a2 b ba2 bb
  exact le_tr _ _ _ _ (slice_loss L g σ n) (add_cl _ _ _ _ (mul_cl _ _ _ _ b b bb bb) (add_cl _ _ _ _ x x)) (add_cl _ _ _ _ (mul_cl _ _ _ _ a2 a2 ba2 ba2) (add_cl _ _ _ _ c c))

/-- **the loss is squared when the time is doubled** -/
theorem an_sq (ε : Q) (h : Le (sq (An L g σ (n + n + 1))) (cm (ratR.add ratR.one ε) (An L g σ (n + n + 1 + (n + n + 1) + 1)))) :
    Le (cm (ratR.add (ratR.add ratR.one ratR.one) (ratR.neg (ratR.mul ε ε))) (sq (An L g σ (n + n + 1 + (n + n + 1) + 1))))
      (cm (ratR.add ratR.one ratR.one) (An L g σ (n + n + 1 + (n + n + 1) + 1 + (n + n + 1 + (n + n + 1) + 1) + 1))) := by
  have k := an_loss L g σ hg hσ n
  have d := an_dbl L g σ hg hσ n
  have ba := an_bd L g σ hg hσ (n + n + 1)
  have bb := an_bd L g σ hg hσ (n + n + 1 + (n + n + 1) + 1)
  generalize An L g σ (n + n + 1) = A at *
  generalize An L g σ (n + n + 1 + (n + n + 1) + 1) = B at *
  generalize An L g σ (n + n + 1 + (n + n + 1) + 1 + (n + n + 1 + (n + n + 1) + 1) + 1) = C at *
  have bD : Bd (fun m => ratR.add (sq A m) (ratR.mul (ratR.neg ratR.one) (B m))) := bd_add _ _ (bd_mul _ _ ba ba) (bd_mul _ _ (bd_const _) bb)
  have l0 : Le (fun _ => ratR.zero) (fun m => ratR.add (sq A m) (ratR.mul (ratR.neg ratR.one) (B m))) :=
    le_cg _ _ _ _ (fun m => by
      show ratR.add (B m) (ratR.mul (ratR.neg ratR.one) (B m)) = ratR.zero
      lib_ring) (fun _ => rfl) (le_add B (sq A) _ _ d (le_ref (fun m => ratR.mul (ratR.neg ratR.one) (B m))))
  have l1 : Le (fun m => ratR.add (sq A m) (ratR.mul (ratR.neg ratR.one) (B m))) (cm ε B) :=
    le_cg _ _ _ _ (fun _ => rfl) (fun m => by
      show ratR.add (ratR.mul (ratR.add ratR.one ε) (B m)) (ratR.mul (ratR.neg ratR.one) (B m)) = ratR.mul ε (B m)
      lib_ring) (le_add _ _ _ _ h (le_ref (fun m => ratR.mul (ratR.neg ratR.one) (B m))))
  have s := LossLim.sq_mono _ _ bD (bd_mul _ _ (bd_const ε) bb) l0 l1
  have t := le_add _ _ _ _ (le_add _ _ _ _ k s) (le_ref (fun m => ratR.add (ratR.neg (sq (sq A) m)) (ratR.neg (ratR.mul (ratR.mul ε ε) (sq B m)))))
  refine le_cg _ _ _ _ (fun m => ?_) (fun m => ?_) t
  · unfold cm sq
    lib_ring
  · unfold cm sq
    lib_ring

end

end SliceCorr

#print axioms SliceCorr.b_eq
#print axioms SliceCorr.slice_corr
#print axioms SliceCorr.slice_loss
#print axioms SliceCorr.an_loss
#print axioms SliceCorr.an_sq
