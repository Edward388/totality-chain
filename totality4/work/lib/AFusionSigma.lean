/-
  lib/AFusionSigma.lean — T46 shared library (for agent1/agent2 (divisor sums σ(p^n) as Hecke eigenvalues of Eisenstein series)):
    v_geo         V_n(1 + p, p) = 1 + p + … + p^n                         (= σ(p^n) for a prime p)
    fusion_sigma  σ(p^a) σ(p^(a+r)) = Σ_c wt(p; a, r, c) σ(p^c)        (Hecke relation for σ, via v_fusion at t = 1 + p)
    cv_geo        Σ_{j ≤ e} p^j = geo p e   (convolution with the constant 1)
    sig_geo       LibDivFun.sig intR 1 (p^e) = geo p e   (p prime)
    sig_fusion    σ(p^a) σ(p^(a+r)) = Σ_c wt(p; a, r, c) σ(p^c) for the library σ = id ⋆ 1
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AFusionVar
import lib.ASym3Inert
import lib.DivFun

namespace LibAFusionSigma
open LibInt LibAVPoly LibASU2Exp LibAFusion LibAFusionCount

theorem v_geo_pair (p : Int) : ∀ n, V (1 + p) p n = geo p n ∧ V (1 + p) p (n + 1) = geo p (n + 1)
  | 0 => ⟨rfl, by show 1 + p = 1 + p * 1; generalize p = P; lib_int⟩
  | n + 1 => by
    obtain ⟨h0, h1⟩ := v_geo_pair p n
    refine ⟨h1, ?_⟩
    show (1 + p) * V (1 + p) p (n + 1) - p * V (1 + p) p n = 1 + p * (1 + p * geo p n)
    rw [h0, h1]
    show (1 + p) * (1 + p * geo p n) - p * geo p n = 1 + p * (1 + p * geo p n)
    generalize geo p n = G; generalize p = P; lib_int

theorem v_geo (p : Int) (n : Nat) : V (1 + p) p n = geo p n := (v_geo_pair p n).1

/-- **Hecke relation for the divisor sums σ(p^n).** -/
theorem fusion_sigma (p : Int) (a r : Nat) :
    geo p a * geo p (a + r) = sr (fun c => wt p a r c * geo p c) (r + 2 * a + 1) := by
  have h := v_fusion (1 + p) p a r
  rw [v_geo, v_geo, LibASU2Exp.sr_congr _ _ (fun c => by rw [v_geo]) _] at h
  exact h

theorem cv_geo (p : Nat) : ∀ e, LibNewton.cv intR (fun j => ((p ^ j : Nat) : Int)) (fun _ => 1) e = geo (p : Int) e
  | 0 => rfl
  | e + 1 => by
    show ((p ^ 0 : Nat) : Int) * 1 + LibNewton.cv intR (fun j => ((p ^ (j + 1) : Nat) : Int)) (fun _ => 1) e = _
    rw [LibNewton.cv_ext intR e (fun j => ((p ^ (j + 1) : Nat) : Int)) (fun j => (p : Int) * ((p ^ j : Nat) : Int))
      (fun _ => 1) (fun _ => 1) (fun j => by
        show ((p ^ j * p : Nat) : Int) = (p : Int) * ((p ^ j : Nat) : Int)
        show ((p ^ j : Nat) : Int) * (p : Int) = _
        generalize ((p ^ j : Nat) : Int) = X; generalize (p : Int) = P; lib_int) (fun _ => rfl),
      LibASym3Inert.cv_smul, cv_geo p e]
    show (1 : Int) * 1 + (p : Int) * geo (p : Int) e = 1 + (p : Int) * geo (p : Int) e
    generalize (p : Int) * geo (p : Int) e = Y; lib_int

theorem sig_geo {p : Nat} (hp : LibPrimePow.Prime p) (e : Nat) : LibDivFun.sig intR 1 (p ^ e) = geo (p : Int) e := by
  rw [LibDivFun.sig_pp intR hp 1 e]
  rw [LibNewton.cv_ext intR e _ (fun j => ((p ^ j : Nat) : Int)) (fun _ => intR.one) (fun _ => 1) (fun j => by
    show intR.mul intR.one (LibRing.castN intR (p ^ j)) = ((p ^ j : Nat) : Int)
    rw [LibCyclicFF.castN_int]; show 1 * Int.ofNat (p ^ j) = Int.ofNat (p ^ j); generalize Int.ofNat (p ^ j) = X; lib_int) (fun _ => rfl)]
  exact cv_geo p e

/-- **Hecke relation for the divisor function at prime powers.** -/
theorem sig_fusion {p : Nat} (hp : LibPrimePow.Prime p) (a r : Nat) :
    LibDivFun.sig intR 1 (p ^ a) * LibDivFun.sig intR 1 (p ^ (a + r)) =
      sr (fun c => wt (p : Int) a r c * LibDivFun.sig intR 1 (p ^ c)) (r + 2 * a + 1) := by
  rw [sig_geo hp, sig_geo hp, LibASU2Exp.sr_congr _ _ (fun c => by rw [sig_geo hp]) _]
  exact fusion_sigma (p : Int) a r

end LibAFusionSigma

#print axioms LibAFusionSigma.v_geo_pair
#print axioms LibAFusionSigma.v_geo
#print axioms LibAFusionSigma.fusion_sigma
#print axioms LibAFusionSigma.cv_geo
#print axioms LibAFusionSigma.sig_geo
#print axioms LibAFusionSigma.sig_fusion
