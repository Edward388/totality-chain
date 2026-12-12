/-
  lib/PiCong.lean — T46 shared library (G1687, G1688): congruences modulo π and π² in ℤ[ζ_ℓ] (ℓ = n + 2 prime, n ≥ 1, π = 1 − ζ).

    sig_cong      σ_a(α) = α + π·Y   (Galois acts trivially modulo π)
    pi_sq_int     α = c + π²R, ℓ ∣ c ⇒ α = π²·S
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PiAdic
import lib.NormGal
import lib.EllFactor

namespace LibPiCong
open DetChain LibRing LibSum LibSemi LibTPoly LibKumFrob LibMonicQuot LibPhiRed LibSigmaPhi LibRootUnity

variable (n : Nat) (hn : 1 ≤ n) (hl : LibPrimePow.Prime (n + 2))

include hn hl in
/-- **σ_a(α) ≡ α (mod π).** -/
theorem sig_cong (a b q : Nat) (hab : a * b = 1 + q * (n + 2)) (α : TP Int n) :
    ∃ Y : TP Int n, sig n a α = (phiR n).add α ((phiR n).mul (LibNormOneMinus.oneSubT n) Y) := by
  have hh := sig_hom n hn a b q hab
  obtain ⟨β, hβ⟩ := LibPiAdic.pi_digit n hn hl α
  refine ⟨(phiR n).add ((phiR n).mul (geoS (phiR n) (tt LibInt.intR n) a) (sig n a β)) ((phiR n).neg β), ?_⟩
  rw [hβ, hh.2.2.1, hh.2.2.2, LibNormGal.sig_c' n, LibEllFactor.sig_pi n hn a b q hab]
  generalize mono LibInt.intR n 0 (sum (toSemi LibInt.intR) (coeff LibInt.intR n α) (rng (n + 1))) = C
  generalize geoS (phiR n) (tt LibInt.intR n) a = g; generalize sig n a β = s; lib_ring

include hn hl in
/-- **α ≡ c (mod π²), ℓ ∣ c ⇒ π² ∣ α.** -/
theorem pi_sq_int (α R : TP Int n) (c : Int) (hc : ∃ q : Int, c = LibInt.intR.mul q (Int.ofNat (n + 2)))
    (h : α = (phiR n).add (mono LibInt.intR n 0 c) ((phiR n).mul ((phiR n).mul (LibNormOneMinus.oneSubT n) (LibNormOneMinus.oneSubT n)) R)) :
    ∃ S : TP Int n, α = (phiR n).mul ((phiR n).mul (LibNormOneMinus.oneSubT n) (LibNormOneMinus.oneSubT n)) S := by
  obtain ⟨q, rfl⟩ := hc
  obtain ⟨E, hE⟩ := LibPiAdic.int_pi n hn hl q
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := match n, hn with
    | 0, h => absurd h (Nat.not_succ_le_zero 0)
    | n' + 1, _ => ⟨n', rfl⟩
  generalize LibNormOneMinus.oneSubT (n' + 1) = P at h hE ⊢
  rw [show pw (phiR (n' + 1)) P (n' + 1 + 1) = (phiR (n' + 1)).mul ((phiR (n' + 1)).mul (pw (phiR (n' + 1)) P n') P) P from rfl] at hE
  refine ⟨(phiR (n' + 1)).add ((phiR (n' + 1)).mul (pw (phiR (n' + 1)) P n') E) R, ?_⟩
  rw [h, hE]; generalize pw (phiR (n' + 1)) P n' = X; lib_ring

end LibPiCong

#print axioms LibPiCong.sig_cong
#print axioms LibPiCong.pi_sq_int
