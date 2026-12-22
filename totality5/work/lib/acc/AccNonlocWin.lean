/-
  lib/acc/AccNonlocWin.lean — T46 shared library, P vs NP cell 5' (round 19, 19a of work/PNP_MAG.md): the two-sided
  constraint on a reduction σ from element distinctness to a target F' that has both a deterministic ACC0 formula g
  (from the assumption, via magnification) and a local oracle formula (an AND of T oracle gates of fan-in ℓ).
    two_sided   both  2^(wK(K+1)) ≤ 4^(K+1)·(d·nodes g + 5)^(3c·leaves g)   (AccCompAmp.comp_amp)
                and   wK(K+1) ≤ (K+1) + T·ℓ·c·(ℓ + 2d)                       (AccGapRedNo.gap_red_no)
    win_arith   the exponent window: with output-bit formulas of size m^((1-1/c')/2) (c ≈ d) the second inequality holds,
                and the first contradicts leaves g = m^(1+ε) exactly when ε < 1/2 + 1/(2c'); with MMW's ε = (2+2k)/c' both
                hold when c' > 4 + 4k  (scaled by 2c': c' + (4 + 4k) < 2c')
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccGapRedNo

namespace LibAccNonlocWin
open Found.Pnp815 LibAccNechAF LibAccMagLocal LibAccMagNechOracle LibAccNechCount LibAccNechED LibAccCompNo LibAccGapRedNo

/-- **Both constraints at once.** -/
theorem two_sided (K w u : Nat) (hw : 0 < w) (hK : 0 < K) (hu : K + 1 ≤ 2 ^ u)
    (σ : Nat → AF) (c d : Nat) (hd : 1 ≤ d) (hσb : ∀ j, blA (fun _ => true) (σ j) ≤ c) (hσn : ∀ j, ndA (σ j) ≤ d)
    (F' : (Nat → Bool) → Bool) (hF : ∀ x, F' (fun j => evA x (σ j)) = edB K (w + u) x)
    (g : AF) (hg : ∀ y, evA y g = F' y)
    (idx : Nat → Nat → Nat) (ℓ T : Nat) (O : List Bool → Bool)
    (hloc : ∀ y, evO O y (.andG (mkL (tgt idx ℓ) T)) = F' y) :
    2 ^ (w * K * (K + 1)) ≤ 4 ^ (K + 1) * (d * ndA g + 5) ^ (3 * (c * blA (fun _ => true) g)) ∧
    w * K * (K + 1) ≤ (K + 1) + T * (ℓ * (c * (ℓ + 2 * d))) :=
  ⟨LibAccCompAmp.comp_amp K w u hw hK hu σ c d hd hσb hσn F' hF g hg,
   gap_red_no K w u hw hu σ c d hσb hσn idx ℓ T O (fun x => by rw [hloc]; exact hF x)⟩

/-- **The exponent window is non-empty for c' > 4 + 4k.** -/
theorem win_arith (k c' : Nat) (h : 4 + 4 * k < c') : c' + (4 + 4 * k) < 2 * c' := by
  have e : 2 * c' = c' + c' := by lib_nat
  rw [e]; exact Nat.add_lt_add_left h c'

end LibAccNonlocWin

#print axioms LibAccNonlocWin.two_sided
#print axioms LibAccNonlocWin.win_arith
