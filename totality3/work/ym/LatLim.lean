/-
  ym/LatLim — T45C-g7d step 6b: reflection positivity of the Wilson sums of stmt/clay/WilsonG for every gauge group
  G with a Haar integral h, in the limit of the truncation.  With θ the time reflection of the periodic box
  (substitution sθ of ym/ThetaDep), F a polynomial in the variables of the plane and lower links (LatVars.PL) and
  |F · θF| ≤ C certified, for β ≥ 0 and every δ > 0 there is N0 with
      Z_N(F · θF) ≥ −C δ     for all N ≥ N0,
  where Z_N = ZNG G h H β is the Taylor-truncated Wilson sum.  Proof: W = A + θA (WSplit.W_split), so Z_N(F θF) is
  the integral of F θF against E_N(βA + βθA) (WilsonMatch.I_exp with two codes); against the product
  E_N(βA) E_N(βθA) the integral is ∫ (F E)·θ(F E) ≥ 0 (LatVars.rp_polyA); the two weights differ by at most
  C (E_N(b)² − E_N(2b)), b = β bA (ExpProdE.I_prod_sum, LatBd), which is below C δ for large N (TruncErr.T_small).
    Xc, ev_X0, ev_X1, hX_split   the two codes βA₂, βB₂ and their sum βW
    zng_rep                      Z_N(F') = I(F' · E_N(X₀ + X₁))
    ev_pow, ev_polyA             values of A^k and of E = Σ c_k β^k A^k
    prod_pos                     I(F θF · E_N(X₀) E_N(X₁)) ≥ 0
    rp_wilson                    the statement above
  Lean 4 core only, no axioms.
-/
import ym.LatBd
import ym.TruncErr

namespace LatLim

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem HaarGenP HaarGenI PlaqEv LatEv WSplit SiteSum
  LatBd LatVars Open.YangMillsC.RatORing LinkIntegral ThetaDep

theorem pos2 (N : Nat) (hN : 0 < N) : 0 < 2 * N * N := by
  cases N with
  | zero => exact absurd hN (Nat.lt_irrefl 0)
  | succ n =>
    rw [show 2 * (n + 1) * (n + 1) = (2 * n * n + 4 * n + 1) + 1 by lib_nat]
    exact Nat.succ_pos _

/-- the reflection θ as a substitution -/
def sθL (N H : Nat) : Nat → MP := ThetaDep.sθ N (TorusRefl.mirrorPairs H) (MirrorBs.bsT H)

theorem ev_θ (N H : Nat) (ρ : Nat → Q) (P : MP) : evP ρ (subst (sθL N H) P) = evP (ρL N H ρ) P := by
  rw [evP_subst]; rfl

/-- the two codes β A₂ and β B₂ -/
def Xc (N H : Nat) (β : Q) (p : Nat) : MP :=
  cond (Nat.beq p 0) (mpMul (mpC β) (A2 N H)) (mpMul (mpC β) (B2 N H))

theorem ev_X0 (N H : Nat) (β : Q) (ρ : Nat → Q) : evP ρ (Xc N H β 0) = ratR.mul β (evP ρ (Apoly N H)) := by
  show evP ρ (mpMul (mpC β) (A2 N H)) = _
  rw [evP_mul, evP_C, ev_A2]; rfl

theorem ev_X1 (N H : Nat) (β : Q) (ρ : Nat → Q) : evP ρ (Xc N H β 1) = ratR.mul β (evP (ρL N H ρ) (Apoly N H)) := by
  show evP ρ (mpMul (mpC β) (B2 N H)) = _
  rw [evP_mul, evP_C, ev_B2]; rfl

theorem pw_ev (ρ : Nat → Q) (p : MP) : ∀ k, evP ρ (mpPow p k) = pwR ratR (evP ρ p) k
  | 0 => by show evP ρ (mpC oneQ) = ratR.one; rw [evP_C]; rfl
  | k + 1 => by
    show evP ρ (mpMul (mpPow p k) p) = ratR.mul (pwR ratR (evP ρ p) k) (evP ρ p)
    rw [evP_mul, pw_ev ρ p k]; rfl

/-- the coefficients c_k β^k -/
def csβ (β : Q) (k : Nat) : Q := ratR.mul (ExpRat.cfQ k) (pwR ratR β k)

/-- **E has the value E_N(β A)** -/
theorem ev_polyA (N H M : Nat) (β : Q) (ρ : Nat → Q) :
    evP ρ (polyA N H M (csβ β)) = ExpProdE.expR ratR ExpRat.cfQ M (ratR.mul β (evP ρ (Apoly N H))) := by
  unfold polyA ExpProdE.expR
  rw [ev_range]
  refine ExpProdE.sumR_ext ratR _ _ (fun k => ?_) _
  rw [ev_scale, pw_ev, WilsonMatch.pwR_mul]
  unfold csβ
  generalize ExpRat.cfQ k = c
  generalize pwR ratR β k = u
  generalize pwR ratR (evP ρ (Apoly N H)) k = v
  lib_ring

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

/-- the values of the codes add up to β W -/
theorem hX_split (H : Nat) (β : Q) (y : List (Nat → Q)) :
    ExpProdE.sumR ratR (fun p => (HaarGenE.haarGen G h hh (nLinks H)).ev (Xc G.N H β p) y) 2 =
      ratR.mul β ((HaarGenE.haarGen G h hh (nLinks H)).ev (wilsonSumG G H) y) := by
  show ratR.add (ratR.add ratR.zero (evP (valOf (2 * G.N * G.N) y) (Xc G.N H β 0)))
      (evP (valOf (2 * G.N * G.N) y) (Xc G.N H β 1)) = ratR.mul β (evP (valOf (2 * G.N * G.N) y) (wilsonSumG G H))
  rw [ev_X0, ev_X1, W_split]
  generalize evP (valOf (2 * G.N * G.N) y) (Apoly G.N H) = a
  generalize evP (ρL G.N H (valOf (2 * G.N * G.N) y)) (Apoly G.N H) = b
  lib_ring

include hh in
/-- **Z_N as the integral against E_N(X₀ + X₁)** -/
theorem zng_rep (H : Nat) (β : Q) (F : MP) (N : Nat) :
    ZNG G h H β F N = (HaarGenE.haarGen G h hh (nLinks H)).I (mpMul F
      (ExpProdE.evA ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) (Xc G.N H β)
        (ExpProdE.expE ratR ExpRat.cfQ N (ExpProdE.sumV ratR 2)))) := by
  have e := WilsonMatch.I_exp ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) ExpRat.cfQ F (wilsonSumG G H) β
    (Xc G.N H β) 2 (hX_split G h hh H β) (N + 1)
  show _ = (HaarGenE.haarGen G h hh (nLinks H)).I ((HaarGenE.haarGen G h hh (nLinks H)).mul F
    (ExpProdE.evA ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) (Xc G.N H β)
    (ExpProdE.sumE ratR (fun k => .mul (.c (ExpRat.cfQ k)) (ExpProdE.powE ratR (ExpProdE.sumV ratR 2) k)) (N + 1))))
  rw [e]
  unfold ZNG
  rw [WilsonMatch.sumTo_sumR]
  refine ExpProdE.sumR_ext ratR _ _ (fun j => ?_) (N + 1)
  show mulQ _ (integG G h H _) = _
  rw [ExpRat.coef_eq, HaarGenP.integG_eq, WilsonMatch.mpPow_powC G h hh (nLinks H)]
  rfl

include hh in
/-- **the product weight gives a nonnegative integral** -/
theorem prod_pos (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (hN : 0 < G.N) (H : Nat) (β : Q) (F : MP)
    (hF : VarsIn (PL G.N H) F) (N : Nat) :
    ratO.le ratR.zero ((HaarGenE.haarGen G h hh (nLinks H)).I (mpMul (mpMul F (subst (sθL G.N H) F))
      (ExpProdE.evA ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) (Xc G.N H β) (ExpProdE.prodE ratR ExpRat.cfQ N 2)))) := by
  have hp := rp_polyA G h hh hgrp hOX H (pos2 G.N hN) F hF N (csβ β)
  have e : (HaarGenE.haarGen G h hh (nLinks H)).I (mpMul (mpMul F (subst (sθL G.N H) F))
      (ExpProdE.evA ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) (Xc G.N H β) (ExpProdE.prodE ratR ExpRat.cfQ N 2))) =
      (HaarGenE.haarGen G h hh (nLinks H)).I (mpMul (mpMul F (polyA G.N H N (csβ β)))
        (subst (sθL G.N H) (mpMul F (polyA G.N H N (csβ β))))) :=
    (HaarGenE.haarGen G h hh (nLinks H)).I_ext _ _ (fun y => by
      show evP (valOf (2 * G.N * G.N) y) (mpMul (mpMul F (subst (sθL G.N H) F))
          (ExpProdE.evA ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) (Xc G.N H β) (ExpProdE.prodE ratR ExpRat.cfQ N 2))) =
        evP (valOf (2 * G.N * G.N) y) (mpMul (mpMul F (polyA G.N H N (csβ β)))
          (subst (sθL G.N H) (mpMul F (polyA G.N H N (csβ β)))))
      have ev2 := ExpProdE.ev_evA ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) (Xc G.N H β) y
        (ExpProdE.prodE ratR ExpRat.cfQ N 2)
      rw [ExpProdE.prodE_ev] at ev2
      change evP (valOf (2 * G.N * G.N) y) (ExpProdE.evA ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) (Xc G.N H β)
        (ExpProdE.prodE ratR ExpRat.cfQ N 2)) = ratR.mul (ratR.mul ratR.one
          (ExpProdE.expR ratR ExpRat.cfQ N (evP (valOf (2 * G.N * G.N) y) (Xc G.N H β 0))))
          (ExpProdE.expR ratR ExpRat.cfQ N (evP (valOf (2 * G.N * G.N) y) (Xc G.N H β 1))) at ev2
      rw [evP_mul (valOf (2 * G.N * G.N) y) (mpMul F (subst (sθL G.N H) F))
        (ExpProdE.evA ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) (Xc G.N H β) (ExpProdE.prodE ratR ExpRat.cfQ N 2)),
        evP_mul, evP_mul, evP_mul, ev2, ev_θ, ev_θ, evP_mul, ev_X0, ev_X1, ev_polyA, ev_polyA]
      generalize evP (valOf (2 * G.N * G.N) y) F = f
      generalize evP (ρL G.N H (valOf (2 * G.N * G.N) y)) F = g
      generalize ExpProdE.expR ratR ExpRat.cfQ N (ratR.mul β (evP (valOf (2 * G.N * G.N) y) (Apoly G.N H))) = a
      generalize ExpProdE.expR ratR ExpRat.cfQ N (ratR.mul β (evP (ρL G.N H (valOf (2 * G.N * G.N) y)) (Apoly G.N H))) = b
      q_ring)
  rw [e]
  exact hp

include hh in
/-- **reflection positivity of the Wilson sums in the truncation limit** -/
theorem rp_wilson (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (hN : 0 < G.N) (H : Nat) (β : Q)
    (hβ : ratPos.nn β) (F : MP) (hF : VarsIn (PL G.N H) F) (C : Q) (hC0 : ratO.le ratR.zero C)
    (hC : BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) C (mpMul F (subst (sθL G.N H) F)))
    (δ : Q) (hδ : ratPos.nn δ) (hδ0 : δ ≠ ratR.zero) :
    ∃ N0, ∀ j, ratO.le (ratR.neg (ratR.mul C δ)) (ZNG G h H β (mpMul F (subst (sθL G.N H) F)) (N0 + j)) := by
  have hβ' : ratO.le ratR.zero β := nn_of_eq (by unfold sub; lib_ring) hβ
  have hb : ratO.le ratR.zero (ratR.mul β (bA H)) := by
    have s := ExpProdTail.mul_le_l ratR ratO β hβ' (bA_nn H)
    rw [show ratR.mul β ratR.zero = ratR.zero by generalize β = x; lib_ring] at s
    exact s
  have hbP : ratPos.nn (ratR.mul β (bA H)) := nn_of_eq (by unfold sub; lib_ring) hb
  obtain ⟨N0, hN0⟩ := TruncErr.T_small (ratR.mul β (bA H)) δ hbP hδ hδ0 1
  refine ⟨N0, fun j => ?_⟩
  have hXb : ∀ p, BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) (ratR.mul β (bA H)) (Xc G.N H β p) := fun p => by
    cases p with
    | zero => exact BoundE.bd_scale ratR ratO _ β (bA H) _ hβ' (bd_A2 G h hh H hN)
    | succ q => exact BoundE.bd_scale ratR ratO _ β (bA H) _ hβ' (bd_B2 G h hh H hN)
  have hI := ExpProdE.I_prod_sum ratR ratO ExpRat.cfQ (HaarGenE.haarGen G h hh (nLinks H)) one_nn ExpRat.cfQ_nn rfl
    ExpRat.lawQ (fun _ => ratR.mul β (bA H)) (Xc G.N H β) hXb (N0 + j) 2 C (mpMul F (subst (sθL G.N H) F)) hC
  have hP := prod_pos G h hh hgrp hOX hN H β F hF (N0 + j)
  have hT := hN0 j
  rw [zng_rep G h hh H β _ (N0 + j)]
  have hD := hI.2
  have eZ : (HaarGenE.haarGen G h hh (nLinks H)).I ((HaarGenE.haarGen G h hh (nLinks H)).mul
      (mpMul F (subst (sθL G.N H) F)) (ExpProdE.evA ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) (Xc G.N H β)
        (ExpProdE.expE ratR ExpRat.cfQ (N0 + j) (ExpProdE.sumV ratR 2)))) =
      (HaarGenE.haarGen G h hh (nLinks H)).I (mpMul (mpMul F (subst (sθL G.N H) F))
        (ExpProdE.evA ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) (Xc G.N H β)
          (ExpProdE.expE ratR ExpRat.cfQ (N0 + j) (ExpProdE.sumV ratR 2)))) := rfl
  have eP : (HaarGenE.haarGen G h hh (nLinks H)).I ((HaarGenE.haarGen G h hh (nLinks H)).mul
      (mpMul F (subst (sθL G.N H) F)) (ExpProdE.evA ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) (Xc G.N H β)
        (ExpProdE.prodE ratR ExpRat.cfQ (N0 + j) 2))) =
      (HaarGenE.haarGen G h hh (nLinks H)).I (mpMul (mpMul F (subst (sθL G.N H) F))
        (ExpProdE.evA ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) (Xc G.N H β)
          (ExpProdE.prodE ratR ExpRat.cfQ (N0 + j) 2))) := rfl
  rw [eZ, eP] at hD
  generalize ExpProdE.prodR ratR ExpRat.cfQ (N0 + j) (fun _ => ratR.mul β (bA H)) 2 = pr at hD hT
  generalize ExpProdE.expR ratR ExpRat.cfQ (N0 + j) (ExpProdE.sumR ratR (fun _ => ratR.mul β (bA H)) 2) = ex at hD hT
  generalize (HaarGenE.haarGen G h hh (nLinks H)).I (mpMul
    (mpMul F (subst (sθL G.N H) F)) (ExpProdE.evA ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) (Xc G.N H β)
      (ExpProdE.prodE ratR ExpRat.cfQ (N0 + j) 2))) = P at hD hP
  generalize (HaarGenE.haarGen G h hh (nLinks H)).I (mpMul (mpMul F (subst (sθL G.N H) F))
    (ExpProdE.evA ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) (Xc G.N H β)
      (ExpProdE.expE ratR ExpRat.cfQ (N0 + j) (ExpProdE.sumV ratR 2)))) = Z at hD ⊢
  have hCT : ratPos.nn (sub ratR (ratR.mul C δ) (ratR.mul C (ratR.add pr (ratR.neg ex)))) :=
    nn_of_eq (by unfold sub; generalize ratR.add pr (ratR.neg ex) = x; lib_ring)
      (ratPos.nn_mul C _ (nn_of_eq (x := sub ratR C ratR.zero) (by unfold sub; lib_ring) hC0) hT)
  exact nn_of_eq (by unfold sub; lib_ring) (ratPos.nn_add _ _ (ratPos.nn_add _ _ hP hD) hCT)

end

end LatLim

#print axioms LatLim.pos2
#print axioms LatLim.ev_θ
#print axioms LatLim.ev_X0
#print axioms LatLim.ev_X1
#print axioms LatLim.pw_ev
#print axioms LatLim.ev_polyA
#print axioms LatLim.hX_split
#print axioms LatLim.zng_rep
#print axioms LatLim.prod_pos
#print axioms LatLim.rp_wilson
