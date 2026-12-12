/-
  ym/ThetaHeat3 — T45, G78m route (f), part 6b: the even heat Cauchy coefficient is the Gaussian form built from the
  odd sums, up to the ϑ₄ corrections.  With M = 2m+2, P = Q^{M²}, O₁ = O_m(G₁), O₂ = O_m(G₂):
      |C_{2m} − (M² P O₁ − P O₂)| ≤ M² P τ₁ + P τ₂   when |T_{2m+1}(G₁)| ≤ τ₁, |T_{2m+1}(G₂)| ≤ τ₂   (cauchy_even_err)
  and O_{m+1}(G) = O_m(G) + 2 G(2m+3) (AO_succ).  The odd coefficient C_{2m+1} = (M+1)² P′ O₁ − P′ O₂ exactly
  (ThetaHeat2.cauchy_odd), so neighbouring coefficients are Gaussian in M with the same O₁, O₂.
  Lean 4 core only, no axioms.
-/
import ym.ThetaHeat2

namespace ThetaHeat3

open YMChain LinkIntegral SU2Char HeatPair CgSplit ThetaHeat ThetaHeat2

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem AO_succ (G : Nat → R) (m : Nat) :
    AO K G (m + 1) = K.add (AO K G m) (K.mul (AltDiff.two K) (G (2 * m + 1 + 1 + 1))) := by
  show anti K (fun j k => G (dist j k)) (2 * (m + 1) + 1) = K.add (anti K (fun j k => G (dist j k)) (2 * m + 1)) _
  rw [anti_dist_od K G (m + 1), anti_dist_od K G m]
  rfl

/-- **even coefficient = Gaussian form of the odd sums + ϑ₄ corrections** -/
theorem cauchy_even_err (h1 : O.le K.zero K.one) (Q : R) (hQ : O.le K.zero Q) (m : Nat) (τ1 τ2 : R)
    (ht1 : O.le (K.neg τ1) (AltDiff.tS K (G1 K Q) (2 * m + 1)) ∧ O.le (AltDiff.tS K (G1 K Q) (2 * m + 1)) τ1)
    (ht2 : O.le (K.neg τ2) (AltDiff.tS K (G2 K Q) (2 * m + 1)) ∧ O.le (AltDiff.tS K (G2 K Q) (2 * m + 1)) τ2) :
    O.le (K.neg (K.add (K.mul (K.mul (cN K ((2 * m + 2) * (2 * m + 2))) (pwR K Q ((2 * m + 2) * (2 * m + 2)))) τ1)
          (K.mul (pwR K Q ((2 * m + 2) * (2 * m + 2))) τ2)))
      (K.add (CT K Q (2 * m)) (K.neg (K.add (K.mul (K.mul (cN K ((2 * m + 2) * (2 * m + 2))) (pwR K Q ((2 * m + 2) * (2 * m + 2))))
          (AO K (G1 K Q) m)) (K.neg (K.mul (pwR K Q ((2 * m + 2) * (2 * m + 2))) (AO K (G2 K Q) m))))))
    ∧ O.le (K.add (CT K Q (2 * m)) (K.neg (K.add (K.mul (K.mul (cN K ((2 * m + 2) * (2 * m + 2))) (pwR K Q ((2 * m + 2) * (2 * m + 2))))
          (AO K (G1 K Q) m)) (K.neg (K.mul (pwR K Q ((2 * m + 2) * (2 * m + 2))) (AO K (G2 K Q) m))))))
      (K.add (K.mul (K.mul (cN K ((2 * m + 2) * (2 * m + 2))) (pwR K Q ((2 * m + 2) * (2 * m + 2)))) τ1)
          (K.mul (pwR K Q ((2 * m + 2) * (2 * m + 2))) τ2)) := by
  have e := cauchy_even K Q m
  have hP : O.le K.zero (pwR K Q ((2 * m + 2) * (2 * m + 2))) := ThetaDup5.pw_nn K O Q hQ h1 _
  have hcP : O.le K.zero (K.mul (cN K ((2 * m + 2) * (2 * m + 2))) (pwR K Q ((2 * m + 2) * (2 * m + 2)))) :=
    O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) hP
  have b1 := ThetaDErr2.mul_bnd K O _ _ _ hcP ht1
  have b2 := ThetaDErr2.neg_bnd K O _ _ (ThetaDErr2.mul_bnd K O _ _ _ hP ht2)
  have b := ThetaDBound.add_bnd K O _ _ _ _ b1 b2
  generalize CT K Q (2 * m) = C at e ⊢
  generalize AO K (G1 K Q) m = O1 at e ⊢
  generalize AO K (G2 K Q) m = O2 at e ⊢
  generalize AltDiff.tS K (G1 K Q) (2 * m + 1) = t1 at e b ⊢
  generalize AltDiff.tS K (G2 K Q) (2 * m + 1) = t2 at e b ⊢
  generalize K.mul (cN K ((2 * m + 2) * (2 * m + 2))) (pwR K Q ((2 * m + 2) * (2 * m + 2))) = cP at e b ⊢
  generalize pwR K Q ((2 * m + 2) * (2 * m + 2)) = P at e b ⊢
  have key : K.add C (K.neg (K.add (K.mul cP O1) (K.neg (K.mul P O2))))
      = K.add (K.mul cP t1) (K.neg (K.mul P t2)) := by
    have e' : C = K.add (K.mul cP (K.add O1 t1)) (K.neg (K.mul P (K.add O2 t2))) := by
      rw [← e]; lib_ring
    rw [e']; lib_ring
  rw [key]
  exact b

end ThetaHeat3

#print axioms ThetaHeat3.AO_succ
#print axioms ThetaHeat3.cauchy_even_err
