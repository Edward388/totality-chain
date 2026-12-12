/-
  ym/ThetaDep — T45C-g7d step 2d: the lattice reflection θ = thetaS ps bs as one substitution sθ, and where the
  variables of sθ v live.  With B = 2N² and v = d·B + r (r < B): every variable of sθ v lies in the block
  tauL ps d (the mirror link), and if no pair touches d and d is not conjugated then sθ v ≡ v.
    VarsIn, vars_app, vars_scale, vars_mul, vars_substMono, vars_subst, vars_shiftUp   variables of polynomials
    dec_ex       v = d·B + r with r < B
    stD_vars     the conjugation of a block keeps every variable in its block
    sL, starL_val   the conjugations of a list of blocks as one substitution
    sθ, thetaS_val  thetaS ps bs F ≡ F[sθ]
    sθ_vars      the variables of sθ (d·B + r) lie in the block tauL ps d
    sθ_fix       d untouched and not conjugated ⇒ sθ (d·B + r) ≡ d·B + r
    integN_sθ    F ↦ F[sθ] preserves the Haar integral
  Lean 4 core only, no axioms.
-/
import ym.SwapPair
import ym.TorusRefl
import ym.TorusIdx

namespace ThetaDep

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem HaarGenP HaarGenJ RevBlock StarB0 StarBlk
  SwapBlk SwapTheta ThetaVal SwapVal SwapPair

/-! ## variables of polynomials -/

def VarsIn (P : Nat → Prop) (F : MP) : Prop := ∀ t, t ∈ F → ∀ u, u ∈ t.2 → P u

theorem vars_app (P : Nat → Prop) : ∀ F G : MP, VarsIn P F → VarsIn P G → VarsIn P (F ++ G)
  | [], _, _, hG => hG
  | t :: F, G, hF, hG => fun t' ht' => by
    change t' ∈ t :: (F ++ G) at ht'
    cases ht' with
    | head => exact hF t (List.Mem.head _)
    | tail _ h => exact vars_app P F G (fun t2 h2 => hF t2 (List.Mem.tail _ h2)) hG t' h

theorem vars_scale (P : Nat → Prop) (c : Q) (m : List Nat) (hm : ∀ u, u ∈ m → P u) :
    ∀ F : MP, VarsIn P F → VarsIn P (mpScale c m F)
  | [], _ => fun _ h => nomatch h
  | (d, n) :: r, hF => fun t ht => by
    change t ∈ (mulQ c d, m ++ n) :: mpScale c m r at ht
    cases ht with
    | head =>
      intro u hu
      cases TorusRefl.mem_app_or u m n hu with
      | inl h => exact hm u h
      | inr h => exact hF (d, n) (List.Mem.head _) u h
    | tail _ h => exact vars_scale P c m hm r (fun t2 h2 => hF t2 (List.Mem.tail _ h2)) t h

theorem vars_mul (P : Nat → Prop) : ∀ F G : MP, VarsIn P F → VarsIn P G → VarsIn P (mpMul F G)
  | [], _, _, _ => fun _ h => nomatch h
  | (c, m) :: r, G, hF, hG =>
    vars_app P _ _ (vars_scale P c m (hF (c, m) (List.Mem.head _)) G hG)
      (vars_mul P r G (fun t h => hF t (List.Mem.tail _ h)) hG)

theorem vars_mpV (P : Nat → Prop) (w : Nat) (hw : P w) : VarsIn P (mpV w) := fun t ht u hu => by
  change t ∈ [(oneQ, [w])] at ht
  cases ht with
  | head =>
    cases hu with
    | head => exact hw
    | tail _ h => exact nomatch h
  | tail _ h => exact nomatch h

theorem vars_substMono (P : Nat → Prop) (s : Nat → MP) : ∀ m : List Nat, (∀ v, v ∈ m → VarsIn P (s v)) →
    VarsIn P (substMono s m)
  | [], _ => fun t ht u hu => by
    change t ∈ [(oneQ, ([] : List Nat))] at ht
    cases ht with
    | head => exact nomatch hu
    | tail _ h => exact nomatch h
  | v :: m, h => vars_mul P _ _ (h v (List.Mem.head _)) (vars_substMono P s m (fun w hw => h w (List.Mem.tail _ hw)))

theorem vars_subst (P : Nat → Prop) (s : Nat → MP) : ∀ F : MP, (∀ t, t ∈ F → ∀ v, v ∈ t.2 → VarsIn P (s v)) →
    VarsIn P (subst s F)
  | [], _ => fun _ h => nomatch h
  | (c, m) :: r, h =>
    vars_app P _ _ (vars_scale P c [] (fun _ hu => nomatch hu) _ (vars_substMono P s m (h (c, m) (List.Mem.head _))))
      (vars_subst P s r (fun t ht => h t (List.Mem.tail _ ht)))

theorem vars_shiftUp (P : Nat → Prop) (k : Nat) : ∀ F : MP, VarsIn (fun u => P (u + k)) F → VarsIn P (shiftUp k F)
  | [], _ => fun _ h => nomatch h
  | t :: F, h => fun t' ht' => by
    change t' ∈ (t.1, t.2.map (fun v => v + k)) :: shiftUp k F at ht'
    cases ht' with
    | head =>
      intro u hu
      obtain ⟨u0, hu0, e⟩ := TorusRefl.mem_map_inv (fun v => v + k) u t.2 hu
      rw [e]
      exact h t (List.Mem.head _) u0 hu0
    | tail _ h' => exact vars_shiftUp P k F (fun t2 h2 => h t2 (List.Mem.tail _ h2)) t' h'

/-! ## blocks -/

/-- u is a variable of the block d -/
def InBlk (B d u : Nat) : Prop := ∃ r, r < B ∧ u = d * B + r

theorem dec_ex (B : Nat) (hB : 0 < B) : ∀ v : Nat, ∃ d r, r < B ∧ v = d * B + r
  | 0 => ⟨0, 0, hB, by rw [Nat.zero_mul]⟩
  | v + 1 => by
    obtain ⟨d, r, hr, e⟩ := dec_ex B hB v
    cases Nat.lt_or_ge (r + 1) B with
    | inl h => exact ⟨d, r + 1, h, by rw [e, Nat.add_assoc]⟩
    | inr h =>
      have hrB : r + 1 = B := Nat.le_antisymm hr h
      have e2 : v + 1 = d * B + B := by rw [e, Nat.add_assoc, hrB]
      exact ⟨d + 1, 0, hB, e2.trans (by rw [TorusIdx.succ_mul' d B]; rfl)⟩

/-- **the conjugation of a block keeps every variable in its block** -/
theorem stD_vars (N b d r : Nat) (hr : r < 2 * N * N) : VarsIn (InBlk (2 * N * N) d) (stD N b (d * (2 * N * N) + r)) := by
  unfold stD
  rw [inB_dec (2 * N * N) b d r hr]
  cases e : Nat.beq b d with
  | true =>
    have hbd : b = d := SMatLook.beq_t e
    rw [hbd]
    show VarsIn (InBlk (2 * N * N) d)
      (shiftUp (d * (2 * N * N)) (sMat N (cmStar (cmVar N 0)) (d * (2 * N * N) + r - d * (2 * N * N))))
    exact vars_shiftUp _ _ _ (fun t ht u hu => ⟨u, only_lt N _ (only_sm N _) t ht u hu, Nat.add_comm u _⟩)
  | false =>
    show VarsIn (InBlk (2 * N * N) d) (mpV (d * (2 * N * N) + r))
    exact vars_mpV _ _ ⟨r, hr, rfl⟩

/-! ## the conjugations of a list of blocks -/

def sL (N : Nat) : List Nat → Nat → MP
  | [], v => mpV v
  | b :: bs, v => subst (stD N b) (sL N bs v)

theorem starL_val (N : Nat) : ∀ (bs : List Nat) (F : MP), PEq (starL N bs F) (subst (sL N bs) F)
  | [], F => fun ρ => by
    show evP ρ F = evP ρ (subst (sL N []) F)
    rw [evP_subst]
    exact BlkDep.evP_on _ _ F (fun _ _ v _ => (evP_V ρ v).symm)
  | b :: bs, F => by
    show PEq (starB N b (starL N bs F)) _
    refine peq_trans (starB_val N b _) ?_
    refine peq_trans (subst_peq _ _ _ (starL_val N bs F)) ?_
    exact subst_comp _ _ F

theorem sL_vars (N d r : Nat) (hr : r < 2 * N * N) : ∀ bs : List Nat,
    VarsIn (InBlk (2 * N * N) d) (sL N bs (d * (2 * N * N) + r))
  | [] => vars_mpV _ _ ⟨r, hr, rfl⟩
  | b :: bs => vars_subst _ _ _ (fun t ht v hv => by
      obtain ⟨r', hr', e⟩ := sL_vars N d r hr bs t ht v hv
      rw [e]
      exact stD_vars N b d r' hr')

theorem sL_fix (N d r : Nat) (hr : r < 2 * N * N) : ∀ bs : List Nat, (∀ b, b ∈ bs → b ≠ d) →
    PEq (sL N bs (d * (2 * N * N) + r)) (mpV (d * (2 * N * N) + r))
  | [], _ => fun _ => rfl
  | b :: bs, h => by
    refine peq_trans (subst_peq _ _ _ (sL_fix N d r hr bs (fun c hc => h c (List.Mem.tail _ hc)))) ?_
    refine peq_trans (subst_V _ _) ?_
    have e : stD N b (d * (2 * N * N) + r) = mpV (d * (2 * N * N) + r) := by
      unfold stD
      rw [inB_dec (2 * N * N) b d r hr, SMatLook.beq_f (h b (List.Mem.head _))]
      rfl
    rw [e]
    exact fun _ => rfl

/-! ## the reflection as one substitution -/

/-- θ = (exchanges, then conjugations) as a substitution -/
def sθ (N : Nat) (ps : List (Nat × Nat)) (bs : List Nat) (v : Nat) : MP :=
  subst (sL N bs) (mpV (swV (2 * N * N) ps v))

/-- **thetaS is the substitution sθ** -/
theorem thetaS_val (N : Nat) (ps : List (Nat × Nat)) (bs : List Nat) (F : MP) :
    PEq (thetaS N ps bs F) (subst (sθ N ps bs) F) := by
  show PEq (starL N bs (swapL (2 * N * N) ps F)) _
  refine peq_trans (starL_val N bs _) ?_
  refine peq_trans (subst_peq _ _ _ (swapL_val (2 * N * N) ps F)) ?_
  exact subst_comp _ _ F

/-- **the variables of sθ (d·B + r) lie in the mirror block** -/
theorem sθ_vars (N : Nat) (ps : List (Nat × Nat)) (bs : List Nat) (hps : ∀ p, p ∈ ps → p.1 ≠ p.2)
    (d r : Nat) (hr : r < 2 * N * N) :
    VarsIn (InBlk (2 * N * N) (tauL ps d)) (sθ N ps bs (d * (2 * N * N) + r)) := by
  unfold sθ
  rw [swV_dec (2 * N * N) r hr ps hps d]
  refine vars_subst _ _ _ (fun t ht v hv => ?_)
  change t ∈ [(oneQ, [tauL ps d * (2 * N * N) + r])] at ht
  cases ht with
  | head =>
    cases hv with
    | head => exact sL_vars N (tauL ps d) r hr bs
    | tail _ h => exact nomatch h
  | tail _ h => exact nomatch h

/-- **an untouched, unconjugated link is fixed** -/
theorem sθ_fix (N : Nat) (ps : List (Nat × Nat)) (bs : List Nat) (hps : ∀ p, p ∈ ps → p.1 ≠ p.2)
    (d r : Nat) (hr : r < 2 * N * N) (ht : tauL ps d = d) (hb : ∀ b, b ∈ bs → b ≠ d) :
    PEq (sθ N ps bs (d * (2 * N * N) + r)) (mpV (d * (2 * N * N) + r)) := by
  unfold sθ
  rw [swV_dec (2 * N * N) r hr ps hps d, ht]
  exact peq_trans (subst_V _ _) (sL_fix N d r hr bs hb)

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
/-- **the substitution sθ preserves the product Haar integral** -/
theorem integN_sθ (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (n : Nat) (ps : List (Nat × Nat))
    (hps : ∀ p, p ∈ ps → p.1 < p.2 ∧ p.2 < n) (bs : List Nat) (hbs : ∀ b, b ∈ bs → b < n) (F : MP) :
    integN G h n (subst (sθ G.N ps bs) F) = integN G h n F := by
  rw [← integN_peq G h hh n _ _ (thetaS_val G.N ps bs F)]
  exact integN_thetaS G h hh hgrp hOX n ps hps bs hbs F

end

end ThetaDep

#print axioms ThetaDep.vars_app
#print axioms ThetaDep.vars_scale
#print axioms ThetaDep.vars_mul
#print axioms ThetaDep.vars_mpV
#print axioms ThetaDep.vars_substMono
#print axioms ThetaDep.vars_subst
#print axioms ThetaDep.vars_shiftUp
#print axioms ThetaDep.dec_ex
#print axioms ThetaDep.stD_vars
#print axioms ThetaDep.starL_val
#print axioms ThetaDep.sL_vars
#print axioms ThetaDep.sL_fix
#print axioms ThetaDep.thetaS_val
#print axioms ThetaDep.sθ_vars
#print axioms ThetaDep.sθ_fix
#print axioms ThetaDep.integN_sθ
