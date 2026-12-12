/-
  lib/PiAdic.lean — T46 shared library (G1664, G1665, G1667, G1668): first (1 − ζ)-adic facts in ℤ[ζ_ℓ]
  (π = 1 − ζ, ℓ = n + 2 prime, n ≥ 1).

    norm_pi_pow   N(π^k) = ℓ^k
    norm_ell      N(ℓ) = ℓ^(ℓ−1)
    eps_const     ε(c) = c in characteristic ℓ
    pi_digit      A = (Σ a_i) + π·B
    pi_int        π ∣ c ⇒ ℓ ∣ c
    int_pi        ℓ ∣ c ⇒ π^(ℓ−1) ∣ c
    unit_eps      u a unit ⇒ ε(u) ≠ 0, and u = c + πB with ℓ ∤ c
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.GaussStar
import lib.EllFactor
import lib.PiPrime

namespace LibPiAdic
open DetChain LibRing LibSum LibSemi LibTPoly LibKumFrob LibMonicQuot LibPhiRed LibNormPhi LibHeckeHom LibVandEval

variable (n : Nat)

theorem norm_pi_pow (hn : 1 ≤ n) : ∀ k, nP n (pw (phiR n) (LibNormOneMinus.oneSubT n) k) = pw LibInt.intR (Int.ofNat (n + 2)) k
  | 0 => nP_one n hn
  | k + 1 => by
    show nP n ((phiR n).mul (pw (phiR n) (LibNormOneMinus.oneSubT n) k) (LibNormOneMinus.oneSubT n)) = _
    rw [nP_mul n hn, norm_pi_pow hn k, LibNormOneMinus.nP_one_sub_t n hn]; rfl

theorem norm_ell (hn : 1 ≤ n) (hl : LibPrimePow.Prime (n + 2)) :
    nP n (mono LibInt.intR n 0 (Int.ofNat (n + 2))) = pw LibInt.intR (Int.ofNat (n + 2)) (n + 1) :=
  LibGaussStar.norm_const n hn hl _

theorem eps_const {R : Type} (K : CRing R) (c : Int) : LibEpsHom.eps K n (mono LibInt.intR n 0 c) = castZ K c :=
  LibNormDivP.evq_mono LibInt.intR K n (castZ K) (castZ_hom K) _ c

/-- **A = (Σ a_i) + π·B.** -/
theorem pi_digit (hn : 1 ≤ n) (hl : LibPrimePow.Prime (n + 2)) (A : TP Int n) :
    ∃ B : TP Int n, A = (phiR n).add (mono LibInt.intR n 0 (sum (toSemi LibInt.intR) (coeff LibInt.intR n A) (rng (n + 1))))
      ((phiR n).mul (LibNormOneMinus.oneSubT n) B) := by
  obtain ⟨T, G, hpG⟩ := LibPhiDomain.ell_field n hn hl
  have hh := LibEpsHom.eps_hom G.K n (hpG ▸ G.hch)
  let c := sum (toSemi LibInt.intR) (coeff LibInt.intR n A) (rng (n + 1))
  obtain ⟨B, hB⟩ := LibEpsHom.eps_ker n hn G hpG ((phiR n).add A ((phiR n).neg (mono LibInt.intR n 0 c))) (by
    rw [hh.2.2.1, LibFrobCyc.hom_neg (phiR n) G.K _ hh, eps_const, LibEpsHom.eps_val]; lib_ring)
  refine ⟨B, ?_⟩
  rw [← hB]; generalize mono LibInt.intR n 0 c = m; lib_ring

/-- **π ∣ c ⇒ ℓ ∣ c.** -/
theorem pi_int (hn : 1 ≤ n) (hl : LibPrimePow.Prime (n + 2)) (c : Int)
    (h : LibPiPrime.Dvd n (LibNormOneMinus.oneSubT n) (mono LibInt.intR n 0 c)) :
    ∃ q : Int, c = LibInt.intR.mul q (Int.ofNat (n + 2)) := by
  obtain ⟨T, G, hpG⟩ := LibPhiDomain.ell_field n hn hl
  have e := LibPiPrime.pi_dvd_eps n hn G hpG _ h
  rw [eps_const] at e
  obtain ⟨q, hq⟩ := LibIntDvdCast.castZ_zero_dvd G.K G.p1 G.hp G.hch G.one_ne c e
  rw [hpG] at hq; exact ⟨q, hq⟩

/-- **ℓ ∣ c ⇒ π^(ℓ−1) ∣ c.** -/
theorem int_pi (hn : 1 ≤ n) (hl : LibPrimePow.Prime (n + 2)) (q : Int) :
    LibPiPrime.Dvd n (pw (phiR n) (LibNormOneMinus.oneSubT n) (n + 1)) (mono LibInt.intR n 0 (LibInt.intR.mul q (Int.ofNat (n + 2)))) := by
  obtain ⟨u, v, _, hu⟩ := LibEllFactor.ell_factor n hn hl
  refine ⟨(phiR n).mul u (mono LibInt.intR n 0 q), ?_⟩
  rw [show mono LibInt.intR n 0 (LibInt.intR.mul q (Int.ofNat (n + 2)))
      = (phiR n).mul (mono LibInt.intR n 0 q) (mono LibInt.intR n 0 (Int.ofNat (n + 2))) from
    (LibNormAdj.mono_mul LibInt.intR n (phig n) (phig_supp n) _ _).symm, hu]
  generalize mono LibInt.intR n 0 q = m; generalize pw (phiR n) (LibNormOneMinus.oneSubT n) (n + 1) = p; lib_ring

/-- **Units are units mod π.** -/
theorem unit_eps (hn : 1 ≤ n) (hl : LibPrimePow.Prime (n + 2)) (u v : TP Int n) (huv : (phiR n).mul u v = (phiR n).one) :
    ∀ q : Int, sum (toSemi LibInt.intR) (coeff LibInt.intR n u) (rng (n + 1)) ≠ LibInt.intR.mul q (Int.ofNat (n + 2)) := fun q hq => by
  obtain ⟨T, G, hpG⟩ := LibPhiDomain.ell_field n hn hl
  have hh := LibEpsHom.eps_hom G.K n (hpG ▸ G.hch)
  have e := congrArg (LibEpsHom.eps G.K n) huv
  rw [hh.2.2.2, hh.2.1, LibEpsHom.eps_val G.K n u, hq, (castZ_hom G.K).2.2.2] at e
  have hl0 : castZ G.K (Int.ofNat (n + 2)) = G.K.zero := by
    show castN G.K (n + 2) = G.K.zero; rw [← hpG]; exact G.hch
  rw [hl0] at e
  apply G.one_ne; rw [← e]; lib_ring

end LibPiAdic

#print axioms LibPiAdic.norm_pi_pow
#print axioms LibPiAdic.norm_ell
#print axioms LibPiAdic.eps_const
#print axioms LibPiAdic.pi_digit
#print axioms LibPiAdic.pi_int
#print axioms LibPiAdic.int_pi
#print axioms LibPiAdic.unit_eps
