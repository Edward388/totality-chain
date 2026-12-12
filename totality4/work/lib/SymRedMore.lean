/-
  lib/SymRedMore.lean — T46 shared library (G1775–G1779): the residue symbol on ℤ[ζ_ℓ] through a ring map
  ρ : ℤ[ζ_ℓ] → K into a finite field (e.g. LibSymRed.sym_red), |K^×| = ℓE, ℓ = n + 2.

    red_inv_exp     ρα ρβ = 1, symbols w^i, w^i′ ⇒ ℓ ∣ i + i′
    red_ker         trivial symbols multiply to a trivial symbol
    red_neg         ℓ odd ⇒ ρ(−α)^E = ρ(α)^E
    red_pow_ell     ρα ≠ 0 ⇒ ρ(α^ℓ)^E = 1
    red_fiber       ρα ≠ 0, ρβ β′ = 1: equal symbols ⇔ ρα·β′ is an ℓ-th power
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SymFiber
import lib.SymExp
import lib.PhiRed

namespace LibSymRedMore
open DetChain LibRing LibKumTower LibKumUnits LibTPoly LibKumFrob LibMonicQuot LibPhiRed LibHeckeHom

variable {T : Type} (G : FFData T) (n E : Nat) (hU : (erase G.dec G.K.zero G.els).length = (n + 2) * E)
  (ρ : TP Int n → T) (hρ : IsHom (phiR n) G.K ρ)

/-- **ℓ ∣ i + i′ for inverse residues.** -/
theorem red_inv_exp (w : T) (hw : pw G.K w (n + 2) = G.K.one) (ho : ∀ i, 0 < i → i < n + 2 → pw G.K w i ≠ G.K.one)
    (α β : TP Int n) (hab : G.K.mul (ρ α) (ρ β) = G.K.one) (i i' : Nat)
    (hi : pw G.K (ρ α) E = pw G.K w i) (hi' : pw G.K (ρ β) E = pw G.K w i') : ∃ c, i + i' = (n + 2) * c := by
  refine LibSymCrit.sym_exp_sum G n w hw ho _ ?_
  rw [LibEuler.pw_add_r, ← hi, ← hi', ← LibEuler.mul_pw_r, hab]; exact LibFermat.pw_one G.K E

include hρ in
theorem red_ker (α β : TP Int n) (ha : pw G.K (ρ α) E = G.K.one) (hb : pw G.K (ρ β) E = G.K.one) :
    pw G.K (ρ ((phiR n).mul α β)) E = G.K.one := by
  rw [hρ.2.2.2]; exact LibSymFiber.ker_mul G E _ _ ha hb

include hU hρ in
theorem red_neg (r : Nat) (hr : n + 2 = 2 * r + 1) (α : TP Int n) :
    pw G.K (ρ ((phiR n).neg α)) E = pw G.K (ρ α) E := by
  rw [LibFrobCyc.hom_neg (phiR n) G.K ρ hρ, show G.K.neg (ρ α) = G.K.mul (G.K.neg G.K.one) (ρ α) by lib_ring,
    LibEuler.mul_pw_r, LibSymExp.sym_neg_one G n E hU r hr]; lib_ring

include hU hρ in
theorem red_pow_ell (α : TP Int n) (ha : ρ α ≠ G.K.zero) : pw G.K (ρ (pw (phiR n) α (n + 2))) E = G.K.one := by
  rw [LibFrobCyc.hom_pw (phiR n) G.K ρ hρ]; exact LibSymCrit.sym_pow_ell G n E hU _ ha

include hU in
theorem red_fiber (α β : TP Int n) (b' : T) (ha : ρ α ≠ G.K.zero) (hb : G.K.mul (ρ β) b' = G.K.one) :
    pw G.K (ρ α) E = pw G.K (ρ β) E ↔ ∃ z, G.K.mul (ρ α) b' = pw G.K z (n + 2) :=
  LibSymFiber.sym_fiber G n E hU _ _ _ ha hb

end LibSymRedMore

#print axioms LibSymRedMore.red_inv_exp
#print axioms LibSymRedMore.red_ker
#print axioms LibSymRedMore.red_neg
#print axioms LibSymRedMore.red_pow_ell
#print axioms LibSymRedMore.red_fiber
