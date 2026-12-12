/-
  lib/SymIdxRed.lean — T46 shared library (G1810–G1814): the symbol exponent LibSymIdx.idx on ℤ[ζ_ℓ]
  through a ring map ρ : ℤ[ζ_ℓ] → K into a finite field (|K^×| = ℓE, w of order ℓ, ℓ = n + 2).

    idx_castZ       p ≢ 1 (mod ℓ), castZ a ≠ 0 ⇒ idx(castZ a) = 0
    idx_red_mul     idx(ρ(αβ)) = (idx ρα + idx ρβ) mod ℓ
    idx_red_pow_ell idx(ρ(α^ℓ)) = 0
    idx_red_conj    idx(red_w(σ_a α)) = idx(red_(w^a) α)
    idx_red_neg     ℓ odd ⇒ idx(ρ(−α)) = idx(ρ α)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SymIdx3
import lib.SymRedMore

namespace LibSymIdxRed
open DetChain LibRing LibMod LibKumTower LibKumUnits LibSymIdx LibTPoly LibKumFrob LibMonicQuot LibPhiRed LibSigmaPhi
  LibHeckeHom

variable {T : Type} (G : FFData T) (n E : Nat) (w : T)
  (hU : (erase G.dec G.K.zero G.els).length = (n + 2) * E) (hw : pw G.K w (n + 2) = G.K.one)
  (ho : ∀ i, 0 < i → i < n + 2 → pw G.K w i ≠ G.K.one)

include hU hw ho in
theorem idx_castZ (hl : LibPrimePow.Prime (n + 2)) (hq1 : ∀ c, G.p1 ≠ c * (n + 2)) (a : Int) (ha : castZ G.K a ≠ G.K.zero) :
    idx G n E w (castZ G.K a) = 0 :=
  (idx_zero G n E w hU hw ho _ ha).2 (LibSymCrit.sym_rat_ff G n E hU hl hq1 a ha)

variable (ρ : TP Int n → T) (hρ : IsHom (phiR n) G.K ρ)

include hU hw ho hρ in
theorem idx_red_mul (α β : TP Int n) (ha : ρ α ≠ G.K.zero) (hb : ρ β ≠ G.K.zero) :
    idx G n E w (ρ ((phiR n).mul α β)) = md (n + 2) (idx G n E w (ρ α) + idx G n E w (ρ β)) := by
  rw [hρ.2.2.2]; exact idx_mul G n E w hU hw ho _ _ ha hb

include hU hw ho hρ in
theorem idx_red_pow_ell (α : TP Int n) (ha : ρ α ≠ G.K.zero) : idx G n E w (ρ (pw (phiR n) α (n + 2))) = 0 := by
  rw [LibFrobCyc.hom_pw (phiR n) G.K ρ hρ]; exact LibSymIdx2.idx_pow_ell G n E w hU hw ho _ ha

include hU hρ in
theorem idx_red_neg (r : Nat) (hr : n + 2 = 2 * r + 1) (α : TP Int n) :
    idx G n E w (ρ ((phiR n).neg α)) = idx G n E w (ρ α) := by
  rw [LibFrobCyc.hom_neg (phiR n) G.K ρ hρ]; exact LibSymIdx3.idx_neg G n E w hU r hr _

include hw ho in
theorem idx_red_conj (hn : 1 ≤ n) (a b q : Nat) (hab : a * b = 1 + q * (n + 2)) (ha0 : 0 < a) (ha : a < n + 2) (α : TP Int n) :
    idx G n E w (redP G.K n w (sig n a α)) = idx G n E w (redP G.K n (pw G.K w a) α) := by
  have h1 : w ≠ G.K.one := fun e => ho 1 (Nat.succ_pos 0) (Nat.succ_lt_succ (Nat.succ_pos n)) (by
    show G.K.mul G.K.one w = G.K.one; rw [e]; lib_ring)
  rw [red_sig G.K G.nozd n hn a b q hab w hw h1 (ho a ha0 ha) α]

end LibSymIdxRed

#print axioms LibSymIdxRed.idx_castZ
#print axioms LibSymIdxRed.idx_red_mul
#print axioms LibSymIdxRed.idx_red_pow_ell
#print axioms LibSymIdxRed.idx_red_neg
#print axioms LibSymIdxRed.idx_red_conj
