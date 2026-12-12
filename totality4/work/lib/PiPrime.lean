/-
  lib/PiPrime.lean — T46 shared library (G1655): π = 1 − ζ is a prime element of ℤ[ζ_ℓ] (ℓ = n + 2 prime, n ≥ 1).

    Dvd           A ∣ B in ℤ[ζ_ℓ]
    eps_pi        ε(π) = 0
    pi_dvd_eps    π ∣ A ⇒ ε(A) = 0
    pi_prime      π ∣ AB ⇒ π ∣ A ∨ π ∣ B
    pi_not_unit   π is not a unit
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PhiDomain

namespace LibPiPrime
open DetChain LibRing LibTPoly LibKumFrob LibMonicQuot LibPhiRed

variable (n : Nat)

def Dvd (A B : TP Int n) : Prop := ∃ C : TP Int n, B = (phiR n).mul A C

theorem eps_pi (hn : 1 ≤ n) {T : Type} (G : LibKumTower.FFData T) (hpG : G.p1 + 1 = n + 2) :
    LibEpsHom.eps G.K n (LibNormOneMinus.oneSubT n) = G.K.zero := by
  have hh := LibEpsHom.eps_hom G.K n (hpG ▸ G.hch)
  show LibEpsHom.eps G.K n ((phiR n).add (phiR n).one ((phiR n).neg (tt LibInt.intR n))) = _
  rw [hh.2.2.1, LibFrobCyc.hom_neg (phiR n) G.K _ hh, hh.2.1]
  show G.K.add G.K.one (G.K.neg (LibQuotEval.evq LibInt.intR G.K (castZ G.K) G.K.one n (tt LibInt.intR n))) = _
  rw [LibVandEval.evq_t LibInt.intR G.K (castZ G.K) (LibHeckeHom.castZ_hom G.K) n hn]
  lib_ring

theorem pi_dvd_eps (hn : 1 ≤ n) {T : Type} (G : LibKumTower.FFData T) (hpG : G.p1 + 1 = n + 2) (A : TP Int n)
    (h : Dvd n (LibNormOneMinus.oneSubT n) A) : LibEpsHom.eps G.K n A = G.K.zero := by
  obtain ⟨C, hC⟩ := h
  have hh := LibEpsHom.eps_hom G.K n (hpG ▸ G.hch)
  rw [hC, hh.2.2.2, eps_pi n hn G hpG]; lib_ring

/-- **π is prime.** -/
theorem pi_prime (hn : 1 ≤ n) (hl : LibPrimePow.Prime (n + 2)) (A B : TP Int n)
    (h : Dvd n (LibNormOneMinus.oneSubT n) ((phiR n).mul A B)) :
    Dvd n (LibNormOneMinus.oneSubT n) A ∨ Dvd n (LibNormOneMinus.oneSubT n) B := by
  obtain ⟨T, G, hpG⟩ := LibPhiDomain.ell_field n hn hl
  have hh := LibEpsHom.eps_hom G.K n (hpG ▸ G.hch)
  have e := pi_dvd_eps n hn G hpG _ h
  rw [hh.2.2.2] at e
  cases G.nozd _ _ e with
  | inl ha => exact Or.inl (LibEpsHom.eps_ker n hn G hpG A ha)
  | inr hb => exact Or.inr (LibEpsHom.eps_ker n hn G hpG B hb)

theorem pi_not_unit (hn : 1 ≤ n) (hl : LibPrimePow.Prime (n + 2)) (U : TP Int n)
    (h : (phiR n).mul (LibNormOneMinus.oneSubT n) U = (phiR n).one) : False := by
  obtain ⟨T, G, hpG⟩ := LibPhiDomain.ell_field n hn hl
  have hh := LibEpsHom.eps_hom G.K n (hpG ▸ G.hch)
  have e := congrArg (LibEpsHom.eps G.K n) h
  rw [hh.2.2.2, eps_pi n hn G hpG, hh.2.1] at e
  apply G.one_ne
  rw [← e]; lib_ring

end LibPiPrime

#print axioms LibPiPrime.eps_pi
#print axioms LibPiPrime.pi_dvd_eps
#print axioms LibPiPrime.pi_prime
#print axioms LibPiPrime.pi_not_unit
