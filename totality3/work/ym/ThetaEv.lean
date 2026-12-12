/-
  ym/ThetaEv — T45C-g7d step 2e: the values of the lattice reflection on a link matrix.  With B = 2N², ρθ v =
  evP ρ (sθ v) and the link d sent to π d = tauL ps d: if π d is conjugated exactly once in bs, the matrix of the
  link d at ρθ is the conjugate of the matrix of π d at ρ; if π d is not conjugated it is the matrix of π d.
    sL_app       sL (l₁ ++ l₂) w ≡ (sL l₂ w)[sL l₁]
    stD_re, stD_im   the conjugation of block d at its own coordinates: ρ(d·B + 2(jN+i)), −ρ(d·B + 2(jN+i) + 1)
    sL_ev_out    π d not conjugated: the coordinate is ρ itself
    sL_ev_star   π d conjugated once: the coordinate of the conjugate
    ev_link_out, ev_link_star   the link matrix at ρθ
  Lean 4 core only, no axioms.
-/
import ym.ThetaDep
import ym.ThetaPlane
import ym.MatEval

namespace ThetaEv

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem HaarGenP HaarGenJ RevBlock StarB0 StarBlk
  SwapBlk SwapTheta ThetaVal SwapVal SwapPair ThetaDep PlaqAlg

theorem sL_app (N : Nat) (w : Nat) : ∀ l₁ l₂ : List Nat, PEq (sL N (l₁ ++ l₂) w) (subst (sL N l₁) (sL N l₂ w))
  | [], l₂ => fun ρ => by
    show evP ρ (sL N l₂ w) = evP ρ (subst (sL N []) (sL N l₂ w))
    rw [evP_subst]
    exact BlkDep.evP_on _ _ _ (fun _ _ v _ => (evP_V ρ v).symm)
  | b :: l₁, l₂ => by
    show PEq (subst (stD N b) (sL N (l₁ ++ l₂) w)) (subst (sL N (b :: l₁)) (sL N l₂ w))
    refine peq_trans (subst_peq _ _ _ (sL_app N w l₁ l₂)) ?_
    exact subst_comp _ _ _

/-- the conjugation of block d at the real coordinate (i, j) -/
theorem stD_re (N d i j : Nat) (hi : i < N) (hj : j < N) (ρ : Nat → Q) :
    evP ρ (stD N d (d * (2 * N * N) + 2 * (i * N + j))) = ρ (d * (2 * N * N) + 2 * (j * N + i)) := by
  unfold stD
  rw [inB_dec (2 * N * N) d d _ (MatEval.coord_lt0 N i j hi hj), beq_rfl]
  show evP ρ (shiftUp (d * (2 * N * N)) (sMat N (cmStar (cmVar N 0)) (d * (2 * N * N) + 2 * (i * N + j) - d * (2 * N * N)))) = _
  rw [LibNatSub.add_sub_l, evP_up, SMatLook.look_re N _ i j hi hj]
  show evP (fun v => ρ (v + d * (2 * N * N))) (mpV (0 + 2 * (j * N + i))) = _
  rw [evP_V]
  show ρ ((0 + 2 * (j * N + i)) + d * (2 * N * N)) = ρ (d * (2 * N * N) + 2 * (j * N + i))
  rw [Nat.zero_add, Nat.add_comm (2 * (j * N + i))]

/-- the conjugation of block d at the imaginary coordinate (i, j) -/
theorem stD_im (N d i j : Nat) (hi : i < N) (hj : j < N) (ρ : Nat → Q) :
    evP ρ (stD N d (d * (2 * N * N) + (2 * (i * N + j) + 1))) = negQ (ρ (d * (2 * N * N) + (2 * (j * N + i) + 1))) := by
  unfold stD
  rw [inB_dec (2 * N * N) d d _ (MatEval.coord_lt1 N i j hi hj), beq_rfl]
  show evP ρ (shiftUp (d * (2 * N * N))
    (sMat N (cmStar (cmVar N 0)) (d * (2 * N * N) + (2 * (i * N + j) + 1) - d * (2 * N * N)))) = _
  rw [LibNatSub.add_sub_l, evP_up, SMatLook.look_im N _ i j hi hj]
  show evP (fun v => ρ (v + d * (2 * N * N))) (mpNeg (mpV (0 + 2 * (j * N + i) + 1))) = _
  rw [evP_neg, evP_V]
  show negQ (ρ ((0 + 2 * (j * N + i) + 1) + d * (2 * N * N))) = negQ (ρ (d * (2 * N * N) + (2 * (j * N + i) + 1)))
  rw [Nat.zero_add, Nat.add_comm (2 * (j * N + i) + 1)]

/-- **the link π d is not conjugated** -/
theorem sL_ev_out (N d r : Nat) (hr : r < 2 * N * N) (bs : List Nat) (hb : ∀ b, b ∈ bs → b ≠ d) (ρ : Nat → Q) :
    evP ρ (sL N bs (d * (2 * N * N) + r)) = ρ (d * (2 * N * N) + r) := by
  rw [sL_fix N d r hr bs hb ρ, evP_V]

/-- the outer conjugations fix the variables of block d -/
theorem sL_outer (N d : Nat) (l₁ : List Nat) (h₁ : ∀ b, b ∈ l₁ → b ≠ d) (P : MP)
    (hP : VarsIn (InBlk (2 * N * N) d) P) : PEq (subst (sL N l₁) P) P :=
  ThetaPlane.subst_fix _ P (fun t ht v hv => by
    obtain ⟨r, hr, e⟩ := hP t ht v hv
    rw [e]
    exact sL_fix N d r hr l₁ h₁)

/-- the conjugation list l₁ ++ d :: l₂ (d nowhere else) acts on block d as the conjugation of d -/
theorem sL_star (N d r : Nat) (hr : r < 2 * N * N) (l₁ l₂ : List Nat) (h₁ : ∀ b, b ∈ l₁ → b ≠ d)
    (h₂ : ∀ b, b ∈ l₂ → b ≠ d) : PEq (sL N (l₁ ++ d :: l₂) (d * (2 * N * N) + r)) (stD N d (d * (2 * N * N) + r)) := by
  refine peq_trans (sL_app N _ l₁ (d :: l₂)) ?_
  have e2 : PEq (sL N (d :: l₂) (d * (2 * N * N) + r)) (stD N d (d * (2 * N * N) + r)) := by
    show PEq (subst (stD N d) (sL N l₂ (d * (2 * N * N) + r))) _
    exact peq_trans (subst_peq _ _ _ (sL_fix N d r hr l₂ h₂)) (subst_V _ _)
  refine peq_trans (subst_peq _ _ _ e2) ?_
  exact sL_outer N d l₁ h₁ _ (stD_vars N d d r hr)

/-- the value of the reflected evaluation -/
def ρθ (N : Nat) (ps : List (Nat × Nat)) (bs : List Nat) (ρ : Nat → Q) : Nat → Q := fun v => evP ρ (sθ N ps bs v)

theorem ρθ_eq (N : Nat) (ps : List (Nat × Nat)) (bs : List Nat) (hps : ∀ p, p ∈ ps → p.1 ≠ p.2) (ρ : Nat → Q)
    (d r : Nat) (hr : r < 2 * N * N) :
    ρθ N ps bs ρ (d * (2 * N * N) + r) = evP ρ (sL N bs (tauL ps d * (2 * N * N) + r)) := by
  show evP ρ (subst (sL N bs) (mpV (swV (2 * N * N) ps (d * (2 * N * N) + r)))) = _
  rw [swV_dec (2 * N * N) r hr ps hps d]
  exact subst_V _ _ ρ

/-- **the link matrix at ρθ: mirror link not conjugated** -/
theorem ev_link_out (N : Nat) (ps : List (Nat × Nat)) (bs : List Nat) (hps : ∀ p, p ∈ ps → p.1 ≠ p.2) (ρ : Nat → Q)
    (d : Nat) (hb : ∀ b, b ∈ bs → b ≠ tauL ps d) (i j : Nat) (hi : i < N) (hj : j < N) :
    evCM (ρθ N ps bs ρ) (cmVar N (d * (2 * N * N))) i j = evCM ρ (cmVar N (tauL ps d * (2 * N * N))) i j := by
  rw [MatEval.ev_cmVar, MatEval.ev_cmVar, Nat.add_assoc (d * (2 * N * N)) _ 1,
    Nat.add_assoc (tauL ps d * (2 * N * N)) _ 1, ρθ_eq N ps bs hps ρ d _ (MatEval.coord_lt0 N i j hi hj),
    ρθ_eq N ps bs hps ρ d _ (MatEval.coord_lt1 N i j hi hj),
    sL_ev_out N _ _ (MatEval.coord_lt0 N i j hi hj) bs hb ρ, sL_ev_out N _ _ (MatEval.coord_lt1 N i j hi hj) bs hb ρ]
  all_goals rfl

/-- **the link matrix at ρθ: mirror link conjugated once** -/
theorem ev_link_star (N : Nat) (ps : List (Nat × Nat)) (l₁ l₂ : List Nat) (hps : ∀ p, p ∈ ps → p.1 ≠ p.2) (ρ : Nat → Q)
    (d : Nat) (h₁ : ∀ b, b ∈ l₁ → b ≠ tauL ps d) (h₂ : ∀ b, b ∈ l₂ → b ≠ tauL ps d) (i j : Nat) (hi : i < N) (hj : j < N) :
    evCM (ρθ N ps (l₁ ++ tauL ps d :: l₂) ρ) (cmVar N (d * (2 * N * N))) i j =
      qStar (evCM ρ (cmVar N (tauL ps d * (2 * N * N)))) i j := by
  rw [MatEval.ev_cmVar, Nat.add_assoc (d * (2 * N * N)) _ 1, ρθ_eq N ps _ hps ρ d _ (MatEval.coord_lt0 N i j hi hj),
    ρθ_eq N ps _ hps ρ d _ (MatEval.coord_lt1 N i j hi hj),
    sL_star N _ _ (MatEval.coord_lt0 N i j hi hj) l₁ l₂ h₁ h₂ ρ,
    sL_star N _ _ (MatEval.coord_lt1 N i j hi hj) l₁ l₂ h₁ h₂ ρ, stD_re N _ i j hi hj, stD_im N _ i j hi hj]
  show _ = ((evCM ρ (cmVar N (tauL ps d * (2 * N * N))) j i).1, ratR.neg (evCM ρ (cmVar N (tauL ps d * (2 * N * N))) j i).2)
  rw [MatEval.ev_cmVar, Nat.add_assoc (tauL ps d * (2 * N * N)) _ 1]
  all_goals rfl

end ThetaEv

#print axioms ThetaEv.sL_app
#print axioms ThetaEv.stD_re
#print axioms ThetaEv.stD_im
#print axioms ThetaEv.sL_ev_out
#print axioms ThetaEv.sL_outer
#print axioms ThetaEv.sL_star
#print axioms ThetaEv.ρθ_eq
#print axioms ThetaEv.ev_link_out
#print axioms ThetaEv.ev_link_star
