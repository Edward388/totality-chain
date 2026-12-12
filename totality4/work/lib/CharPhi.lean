/-
  lib/CharPhi.lean — T46 shared library (G1675, G1676): characters of 𝔽_p with values in ℤ[ζ_ℓ] (ℓ = n + 2 prime, n ≥ 1).

    neg_pow       ζ^a · σ_{−1}(ζ^a) = 1
    char_conj     χ(x) = ζ^(e x) for x ≠ 0 ⇒ χ(x)·σ_{−1}(χ(x)) = 1
    char_sum_phi  χ a character into ℤ[ζ_ℓ], χ(g) ≠ 1 for some g ≠ 0 ⇒ Σ_x χ(x) = 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PhiNoZD
import lib.CharSum
import lib.TrForm

namespace LibCharPhi
open DetChain LibRing LibSum LibSemi LibTPoly LibKumFrob LibMonicQuot LibPhiRed LibSigmaPhi LibMod LibLegSum

variable (n : Nat)

/-- **ζ^a σ_{−1}(ζ^a) = 1.** -/
theorem neg_pow (hn : 1 ≤ n) (a : Nat) :
    (phiR n).mul (pw (phiR n) (tt LibInt.intR n) a) (sig n (n + 1) (pw (phiR n) (tt LibInt.intR n) a)) = (phiR n).one := by
  have hs := sig_hom n hn (n + 1) (n + 1) n (LibTrForm.hab_m1 n)
  rw [LibFrobCyc.hom_pw (phiR n) (phiR n) _ hs, sig_t n hn (n + 1), ← LibLucasDbl.mul_pw' (phiR n)]
  have e : (phiR n).mul (tt LibInt.intR n) (pw (phiR n) (tt LibInt.intR n) (n + 1)) = (phiR n).one := by
    rw [← LibPhiProj.t_pow_phi n hn]
    show _ = (phiR n).mul (pw (phiR n) (tt LibInt.intR n) (n + 1)) (tt LibInt.intR n)
    generalize pw (phiR n) (tt LibInt.intR n) (n + 1) = u; lib_ring
  rw [e]; exact LibFermat.pw_one (phiR n) a

theorem char_conj (hn : 1 ≤ n) {A : Type} (χ : A → TP Int n) (e : A → Nat) (x : A)
    (hx : χ x = pw (phiR n) (tt LibInt.intR n) (e x)) : (phiR n).mul (χ x) (sig n (n + 1) (χ x)) = (phiR n).one := by
  rw [hx]; exact neg_pow n hn (e x)

/-- **Nontrivial ℤ[ζ_ℓ]-valued characters sum to 0.** -/
theorem char_sum_phi (hn : 1 ≤ n) (hl : LibPrimePow.Prime (n + 2)) (m : Nat) (hp : LibZp.Prime1 (LibEulerCrit.k m))
    (χ : ZN (LibEulerCrit.k m) → TP Int n) (hχ : LibChar.IsChar m (phiR n) χ)
    (g : ZN (LibEulerCrit.k m)) (hg0 : g ≠ (znR (LibEulerCrit.k m)).zero) (hg : χ g ≠ (phiR n).one) :
    sum (toSemi (phiR n)) χ (allZN m) = (phiR n).zero :=
  LibChar.char_sum_zero m hp (phiR n) (LibPhiNoZD.phi_nozd n hn hl) χ hχ g hg0 hg

end LibCharPhi

#print axioms LibCharPhi.neg_pow
#print axioms LibCharPhi.char_conj
#print axioms LibCharPhi.char_sum_phi
