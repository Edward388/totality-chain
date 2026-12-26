/-
  ym/BetaTan — T45, CL1-b3 step 4b, route (4): the change of the partition functions and of the loss in β, by the mean of the action.
    mn         the insertion of the action: mn s σ β is the sequence of ∫ W E'(β W), W the action at β = 1, E' the derivative of the
               truncated exponential E; mn / zn is the mean of W
    tanQ       the tangent inequality of the truncated exponential for numbers
    tan        **zn β + (β' − β) mn β ≤ zn β' for all β, β'**, at every truncation; with β and β' exchanged it bounds zn β' from above
    loss_tan   A² ≤ u B at β' gives A² ≤ (u + a D) B at β = β' + a, if 2 A MA (at β) ≤ u MB (at β') + D B (at β): no term of order a²
    MeanGap    this condition with D = C log(side) for closed boxes: the difference of twice the mean of the action in the half box and
               its mean in the full box is at most C log(side), for some a > 0 which may depend on the box (open)
    gap_mean   **MeanGap gives PlaqGap of ym/PlaqGap**;  one_mean: hence OneCell
  Status: MeanGap is not proved here.  Lean 4 core only, no axioms.
-/
import ym.PlaqGap
import ym.StartMean

namespace BetaTan

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP HaarGenI SphPos IntPos LinkOut LatKer TrunProd LimLe GSeq GBox BoxDbl SideLim FluxSwap ClosedStep ClosedCyc ClosedOne
open TwistBox (St YL)
open PlaqW (wM)
open RadMom (ab)
open ExpRat (cfQ)
open SU2Char (cN)
open YMChain (Pos)
open LossFall (Ls fq fq_big)
open LossSplit (hq hq_big)
open PlaqGap (Gr PlaqGap)

/-! ## numbers and the action -/

/-- the action is linear in β -/
theorem yl_lin (β : Q) (ρ : Nat → Q) : ∀ L : List (Q × Nat × Nat × Nat × Nat), evP ρ (YL 2 β L) = ratR.mul β (evP ρ (YL 2 ratR.one L))
  | [] => by
    show evP ρ (mpC ratR.zero) = ratR.mul β (evP ρ (mpC ratR.zero))
    rw [evP_C]
    lib_ring
  | e :: L => by
    have em : ∀ F H : MP, evP ρ (mpMul F H) = ratR.mul (evP ρ F) (evP ρ H) := fun F H => evP_mul ρ F H
    have ea : ∀ F H : MP, evP ρ (mpAdd F H) = ratR.add (evP ρ F) (evP ρ H) := fun F H => evP_add ρ F H
    show evP ρ (mpAdd (mpMul (mpC (ratR.mul β e.1)) (wM 2 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2)) (YL 2 β L)) =
      ratR.mul β (evP ρ (mpAdd (mpMul (mpC (ratR.mul ratR.one e.1)) (wM 2 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2)) (YL 2 ratR.one L)))
    rw [ea, ea, em, em, evP_C, evP_C, yl_lin β ρ L]
    generalize evP ρ (wM 2 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2) = x
    generalize evP ρ (YL 2 ratR.one L) = y
    generalize e.1 = z
    lib_ring

/-- **the tangent inequality for numbers** -/
theorem tanQ (x y : Q) (m : Nat) : ratO.le ratR.zero (ratR.add (PolyJensen.E ratR x (2 * m + 2)) (ratR.neg (ratR.add (PolyJensen.E ratR y (2 * m + 2))
    (ratR.mul (cN ratR (2 * m + 2)) (ratR.mul (ratR.add x (ratR.neg y)) (PolyJensen.E ratR y (2 * m + 1))))))) :=
  PolyJensen.tangent_E ratR (fun _ : Unit → Q => True) (fun f => ∀ t, ratO.le ratR.zero (f t))
    (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial) (fun _ => trivial)
    (fun _ _ h p t => by
      rw [← h t]
      exact p t)
    (fun _ _ p q t => LimLe.add_nn _ _ (p t) (q t)) (fun f _ t => SphPos.sq0 (f t)) (fun _ => x) (fun _ => y) trivial trivial m ()

/-! ## the partition functions -/

/-- the integrand with the action inserted -/
def mP (s : St) (σ : St → Nat × Nat → Q) (β : Q) (m : Nat) : MP :=
  mpMul (mpC (ratR.mul (cfQ (od m)) (cN ratR (od m)))) (mpMul (YL 2 ratR.one (Lg s σ)) (Eh (YL 2 β (Lg s σ)) (2 * m + 1)))

/-- **the insertion of the action** -/
def mn (s : St) (σ : St → Nat × Nat → Q) (β : Q) : Sq := fun m => integN SU2 haarSU2 (nG s) (mP s σ β m)

/-- **the tangent inequality of the partition function in β** -/
theorem tan (s : St) (σ : St → Nat × Nat → Q) (β β' : Q) (m : Nat) :
    ratO.le (ratR.add (zn s σ β m) (ratR.mul (ratR.add β' (ratR.neg β)) (mn s σ β m))) (zn s σ β' m) := by
  let H := HaarGenE.haarGen SU2 haarSU2 HaarOKSU2.haar_ok (nG s)
  have i : integN SU2 haarSU2 (nG s) (mpAdd (mpMul (mpC (cfQ (od m))) (Eh (YL 2 β (Lg s σ)) (od m))) (mpMul (mpC (ratR.add β' (ratR.neg β))) (mP s σ β m))) =
      ratR.add (zn s σ β m) (ratR.mul (ratR.add β' (ratR.neg β)) (mn s σ β m)) := by
    refine Eq.trans (H.I_add _ _) ?_
    refine Eq.trans (congrArg (fun t => ratR.add t _) (zn_int s σ β m).symm) ?_
    exact congrArg (ratR.add (zn s σ β m)) (HaarGenE.integN_smul SU2 haarSU2 _ _ _)
  rw [← i, zn_int]
  refine int_mono (nG s) _ _ (fun c _ _ => ?_)
  have em : ∀ F G : MP, evC SU2.N (mpMul F G) c = ratR.mul (evC SU2.N F c) (evC SU2.N G c) := fun F G => evC_mul SU2 F G c
  have ec : ∀ t : Q, evC SU2.N (mpC t) c = t := fun t => evP_C _ t
  have ey : evC SU2.N (YL 2 ratR.one (Lg s σ)) c = evP (valOf 8 c) (YL 2 ratR.one (Lg s σ)) := rfl
  unfold mP
  rw [HaarGenE.evC_add SU2, em, em, em, em, em, ec, ec, ec, eh_val, eh_val, eh_val, ey, yl_lin β, yl_lin β']
  have q := ratO.mul_nonneg _ _ (ExpRat.cfQ_nn (od m)) (tanQ (ratR.mul β' (evP (valOf 8 c) (YL 2 ratR.one (Lg s σ)))) (ratR.mul β (evP (valOf 8 c) (YL 2 ratR.one (Lg s σ)))) m)
  apply UVRec.of_sub ratR ratO
  refine ratO.le_trans _ _ _ q (R2aAbs.leq ratR ratO _ _ ?_)
  show ratR.mul (cfQ (od m)) (ratR.add (PolyJensen.E ratR _ (od m)) (ratR.neg (ratR.add (PolyJensen.E ratR _ (od m)) (ratR.mul (cN ratR (od m)) _)))) = _
  generalize evP (valOf 8 c) (YL 2 ratR.one (Lg s σ)) = w
  generalize PolyJensen.E ratR (ratR.mul β' w) (od m) = e1
  generalize PolyJensen.E ratR (ratR.mul β w) (od m) = e2
  generalize PolyJensen.E ratR (ratR.mul β w) (2 * m + 1) = e3
  generalize cfQ (od m) = k
  generalize cN ratR (od m) = n
  lib_ring

/-! ## the loss -/

/-- **the change of the loss, without a term of second order** -/
theorem loss_tan (A A' B B' M' N : Sq) (a u D : Q) (ha : ratO.le ratR.zero a) (hu : ratO.le ratR.zero u) (nn : ∀ m, ratO.le ratR.zero (A' m))
    (h1 : ∀ m, ratO.le (ratR.add (A' m) (ratR.mul (ratR.neg a) (M' m))) (A m)) (h2 : ∀ m, ratO.le (ratR.add (B m) (ratR.mul a (N m))) (B' m))
    (h : Le (sq A) (cm u B)) (hD : Le (fun m => ratR.mul (ratR.add (A' m) (A' m)) (M' m)) (fun m => ratR.add (ratR.mul u (N m)) (ratR.mul D (B' m)))) :
    Le (sq A') (cm (ratR.add u (ratR.mul D a)) B') := by
  have p1 : Le (sq A') (fun m => ratR.add (sq A m) (cm a (fun m => ratR.mul (ratR.add (A' m) (A' m)) (M' m)) m)) := le_of _ _ (fun m => by
    have q := LimLe.add_nn _ _ (SphPos.sq0 (ratR.add (A m) (ratR.neg (A' m)))) (ratO.mul_nonneg _ _ (LimLe.add_nn _ _ (nn m) (nn m)) (UVRec.to_sub ratR ratO _ _ (h1 m)))
    refine UVRec.of_cert ratR ratO _ _ _ q ?_
    show ratR.add (ratR.add (ratR.mul (A m) (A m)) (ratR.mul a (ratR.mul (ratR.add (A' m) (A' m)) (M' m)))) (ratR.neg (ratR.mul (A' m) (A' m))) = _
    generalize A m = x
    generalize A' m = y
    generalize M' m = z
    lib_ring)
  have p2 := le_add _ _ _ _ h (cm_le a ha _ _ hD)
  refine le_tran _ _ _ p1 (le_tran _ _ _ p2 (le_of _ _ (fun m => ?_)))
  have q := ratO.mul_nonneg _ _ hu (UVRec.to_sub ratR ratO _ _ (h2 m))
  refine UVRec.of_cert ratR ratO _ _ _ q ?_
  show ratR.add (ratR.mul (ratR.add u (ratR.mul D a)) (B' m)) (ratR.neg (ratR.add (ratR.mul u (B m)) (ratR.mul a (ratR.add (ratR.mul u (N m)) (ratR.mul D (B' m)))))) = _
  generalize B m = x
  generalize B' m = y
  generalize N m = z
  lib_ring

/-- the partition functions and the insertions of the half and the full box -/
abbrev Mh (k : Nat) (g : Q) : Sq := mn (hq k) (TwistBox.sg F0) (b2 g)
abbrev Mf (k : Nat) (g : Q) : Sq := mn (fq k) (TwistBox.sg F0) (b2 g)

/-- **the means at β and β' of the half and the full box** -/
def Md (k : Nat) (g g' u D : Q) : Prop :=
  Le (fun m => ratR.mul (ratR.add (PF (hq k) F0 (b2 g) m) (PF (hq k) F0 (b2 g) m)) (Mh k g m)) (fun m => ratR.add (ratR.mul u (Mf k g' m)) (ratR.mul D (PF (fq k) F0 (b2 g) m)))

theorem ls_tan (k : Nat) (g g' u D : Q) (hg : ratO.le ratR.zero g) (hu : ratO.le ratR.zero u) (hl : ratO.le (b2 g') (b2 g)) (h : Ls g' k u) (d : Md k g g' u D) :
    Ls g k (ratR.add u (ratR.mul D (ratR.add (b2 g) (ratR.neg (b2 g'))))) := by
  refine loss_tan (PF (hq k) F0 (b2 g')) (PF (hq k) F0 (b2 g)) (PF (fq k) F0 (b2 g')) (PF (fq k) F0 (b2 g)) (Mh k g) (Mf k g') _ u D
    (UVRec.to_sub ratR ratO _ _ hl) hu (pf_nb _ (hq_big k) F0 (b2 g) (b2_nn g hg)).nn (fun m => ?_) (fun m => tan (fq k) _ (b2 g') (b2 g) m) h d
  refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) (tan (hq k) (TwistBox.sg F0) (b2 g) (b2 g') m)
  show ratR.add (PF (hq k) F0 (b2 g) m) (ratR.mul (ratR.neg (ratR.add (b2 g) (ratR.neg (b2 g')))) (Mh k g m)) =
    ratR.add (PF (hq k) F0 (b2 g) m) (ratR.mul (ratR.add (b2 g') (ratR.neg (b2 g))) (Mh k g m))
  generalize PF (hq k) F0 (b2 g) m = p
  generalize Mh k g m = q
  generalize b2 g = x
  generalize b2 g' = y
  lib_ring

/-- **the condition on the mean of the action (open)** -/
def MeanGap : Prop := ∀ G : Q, ratO.le ratR.zero G → ∃ (C : Q) (K : Nat), ratO.le ratR.zero C ∧ ∀ k, K ≤ k → ∃ a, Pos ratR ratO a ∧
  ∀ g g' : Q, ratO.le ratR.zero g → ratO.le ratR.zero g' → ratO.le (b2 g') G → ratO.le (b2 g') (b2 g) → ratO.le (b2 g) (ratR.add (b2 g') a) →
    ∀ u, ratO.le (l 10100) u → ratO.le u (l 10170) → Ls g' k u → Md k g g' u (ratR.mul C (cN ratR (k + 1)))

/-- **MeanGap gives PlaqGap** -/
theorem gap_mean (P : MeanGap) : PlaqGap := fun G hG => by
  obtain ⟨C, K, C0, S⟩ := P G hG
  refine ⟨C, K, C0, fun k hk => ?_⟩
  obtain ⟨a, ha, s⟩ := S k hk
  exact ⟨a, ha, fun g g' hg hg' hl h1 h2 u v1 v2 f =>
    ls_tan k g g' u _ hg (ratO.le_trans _ _ _ (le_dec .z (.l 10100) (by decide +kernel)) v1) h1 f (s g g' hg hg' hl h1 h2 u v1 v2 f)⟩

theorem one_mean (P : MeanGap) : OneCell := PlaqGap.one_gap (gap_mean P)

end BetaTan

#print axioms BetaTan.yl_lin
#print axioms BetaTan.tanQ
#print axioms BetaTan.tan
#print axioms BetaTan.loss_tan
#print axioms BetaTan.ls_tan
#print axioms BetaTan.gap_mean
#print axioms BetaTan.one_mean
