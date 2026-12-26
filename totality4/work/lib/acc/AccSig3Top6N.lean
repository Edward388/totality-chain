/-
  lib/acc/AccSig3Top6N.lean — T46 shared library, P vs NP cell 5' (round 711). **sig3_top6 in terms of the input
  length.** With N = |tB W (m+1)| <= (m+1)(137 W + 178) (AccSig3NForm.len_le): a depth-2 MOD_6 circuit deciding
  Sig3Lang at length N with B large gates and repetition-free small gates of fan-in <= D (Wc wires) has
  N^2 <= (137 W + 178)^2 (4 M D Wc + 2 M (m+1)), M = 28 (B + 2) (sig3_top6N).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSig3NForm
namespace LibAccSig3Top6N
set_option autoImplicit false
open LibMod (md)
open LibAccSig3Bin (Sig3Lang)
open LibAccTop6C (topsum Gate)
open LibAccTop6W (ndS)
open LibAccTop6Wire (wires)
open LibAccSig3Mod3 (tB)

theorem sq_le (a b : Nat) (h : a ≤ b) : a * a ≤ b * b := Nat.mul_le_mul h h

/-- **sig3_top6 in the input length.** -/
theorem sig3_top6N (m W D : Nat) (hW : m + 1 + 4 ≤ 2 ^ W) (Cs Cb : List Gate) (h : Nat → Bool)
    (hD : ∀ y : List Bool, y.length = (tB W (m + 1)).length → (h (md 6 (topsum y (Cs ++ Cb))) = true ↔ Sig3Lang y))
    (hS : ∀ g, g ∈ Cs → ndS g.1) (hF : ∀ g, g ∈ Cs → g.1.length ≤ D) :
    (tB W (m + 1)).length * (tB W (m + 1)).length
      ≤ ((137 * W + 178) * (137 * W + 178)) *
        (4 * (28 * (Cb.length + 1 + 1)) * (D * wires Cs) + 2 * (28 * (Cb.length + 1 + 1)) * (m + 1)) := by
  have h1 := LibAccSig3Top6.sig3_top6 (m + 1) W D hW Cs Cb h hD hS hF
  have h2 := sq_le _ _ (LibAccSig3NForm.len_le W m)
  refine Nat.le_trans h2 ?_
  have e : (m + 1) * (137 * W + 178) * ((m + 1) * (137 * W + 178))
      = ((137 * W + 178) * (137 * W + 178)) * ((m + 1) * (m + 1)) := by
    generalize m + 1 = v; generalize 137 * W + 178 = w; lib_nat
  rw [e]
  exact Nat.mul_le_mul_left _ h1

end LibAccSig3Top6N

#print axioms LibAccSig3Top6N.sq_le
#print axioms LibAccSig3Top6N.sig3_top6N
