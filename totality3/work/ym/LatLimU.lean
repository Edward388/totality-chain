/-
  ym/LatLimU — T45C-g5 step c1: reflection positivity of the truncated Wilson sums with an explicit error, uniform in
  the observable.  For every truncation order N (not only for large N, as in LatLim.rp_wilson),
      Z_N(F · θF) ≥ −C · T_N,    T_N = E_N(b)² − E_N(2b),  b = β · bA H,
  whenever |F · θF| ≤ C is certified and F lives on the plane and lower links.  T_N does not depend on F, so the
  bound can be used for observables whose coefficients depend on N (the Cauchy–Schwarz step of the transfer-matrix
  gap, ym/CSGap).
    TN            the error term
    rp_wilsonU    the statement above
  Lean 4 core only, no axioms.
-/
import ym.LatLim

namespace LatLimU

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem HaarGenP HaarGenI PlaqEv LatEv WSplit SiteSum
  LatBd LatVars LatLim Open.YangMillsC.RatORing ThetaDep

/-- the truncation error T_N = E_N(b)² − E_N(2b) -/
def TN (H : Nat) (β : Q) (N : Nat) : Q :=
  ratR.add (ExpProdE.prodR ratR ExpRat.cfQ N (fun _ => ratR.mul β (bA H)) 2)
    (ratR.neg (ExpProdE.expR ratR ExpRat.cfQ N (ExpProdE.sumR ratR (fun _ => ratR.mul β (bA H)) 2)))

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
/-- **reflection positivity with an explicit, observable-independent error** -/
theorem rp_wilsonU (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (hN : 0 < G.N) (H : Nat) (β : Q)
    (hβ : ratPos.nn β) (F : MP) (hF : VarsIn (PL G.N H) F) (C : Q)
    (hC : BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) C (mpMul F (subst (sθL G.N H) F))) (N : Nat) :
    ratO.le (ratR.neg (ratR.mul C (TN H β N))) (ZNG G h H β (mpMul F (subst (sθL G.N H) F)) N) := by
  have hβ' : ratO.le ratR.zero β := nn_of_eq (by unfold sub; lib_ring) hβ
  have hXb : ∀ p, BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) (ratR.mul β (bA H)) (Xc G.N H β p) := fun p => by
    cases p with
    | zero => exact BoundE.bd_scale ratR ratO _ β (bA H) _ hβ' (bd_A2 G h hh H hN)
    | succ q => exact BoundE.bd_scale ratR ratO _ β (bA H) _ hβ' (bd_B2 G h hh H hN)
  have hI := ExpProdE.I_prod_sum ratR ratO ExpRat.cfQ (HaarGenE.haarGen G h hh (nLinks H)) one_nn ExpRat.cfQ_nn rfl
    ExpRat.lawQ (fun _ => ratR.mul β (bA H)) (Xc G.N H β) hXb N 2 C (mpMul F (subst (sθL G.N H) F)) hC
  have hP := prod_pos G h hh hgrp hOX hN H β F hF N
  rw [zng_rep G h hh H β _ N]
  have hD := hI.2
  have eP : (HaarGenE.haarGen G h hh (nLinks H)).I ((HaarGenE.haarGen G h hh (nLinks H)).mul
      (mpMul F (subst (sθL G.N H) F)) (ExpProdE.evA ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) (Xc G.N H β)
        (ExpProdE.prodE ratR ExpRat.cfQ N 2))) =
      (HaarGenE.haarGen G h hh (nLinks H)).I (mpMul (mpMul F (subst (sθL G.N H) F))
        (ExpProdE.evA ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) (Xc G.N H β)
          (ExpProdE.prodE ratR ExpRat.cfQ N 2))) := rfl
  have eZ : (HaarGenE.haarGen G h hh (nLinks H)).I ((HaarGenE.haarGen G h hh (nLinks H)).mul
      (mpMul F (subst (sθL G.N H) F)) (ExpProdE.evA ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) (Xc G.N H β)
        (ExpProdE.expE ratR ExpRat.cfQ N (ExpProdE.sumV ratR 2)))) =
      (HaarGenE.haarGen G h hh (nLinks H)).I (mpMul (mpMul F (subst (sθL G.N H) F))
        (ExpProdE.evA ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) (Xc G.N H β)
          (ExpProdE.expE ratR ExpRat.cfQ N (ExpProdE.sumV ratR 2)))) := rfl
  rw [eZ, eP] at hD
  unfold TN
  generalize ExpProdE.prodR ratR ExpRat.cfQ N (fun _ => ratR.mul β (bA H)) 2 = pr at hD ⊢
  generalize ExpProdE.expR ratR ExpRat.cfQ N (ExpProdE.sumR ratR (fun _ => ratR.mul β (bA H)) 2) = ex at hD ⊢
  generalize (HaarGenE.haarGen G h hh (nLinks H)).I (mpMul
    (mpMul F (subst (sθL G.N H) F)) (ExpProdE.evA ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) (Xc G.N H β)
      (ExpProdE.prodE ratR ExpRat.cfQ N 2))) = P at hD hP
  generalize (HaarGenE.haarGen G h hh (nLinks H)).I (mpMul (mpMul F (subst (sθL G.N H) F))
    (ExpProdE.evA ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) (Xc G.N H β)
      (ExpProdE.expE ratR ExpRat.cfQ N (ExpProdE.sumV ratR 2)))) = Z at hD ⊢
  exact nn_of_eq (by unfold sub; lib_ring) (ratPos.nn_add _ _ hP hD)

end

end LatLimU

#print axioms LatLimU.rp_wilsonU
