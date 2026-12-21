/-
  lib/acc/AccNWNeg.lean — T46 shared library, P vs NP cell 4 (A3-EW), PRG counting side (window 5 request 2026-12-19
  20:34): the reconstruction for a distinguisher that separates in EITHER direction, with the size written in terms of
  D itself (szA (.neg D) = szA D + 1, lvA (.neg D) = lvA D).
    nw_recon_neg    generator accepted less often ⇒ F with szA F ≤ szA D + 1 + lvA D·5·2^(kk−1) + 1
    nw_recon_two    a gap in either direction ⇒ F with szA F ≤ szA D + 1 + lvA D·5·2^(kk−1) + 1 (one bound for both)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccNWDesThm

namespace LibAccNWNeg
open Found.Pnp815 LibAccEwAF2 LibAccAFSubst LibAccPrgNextBit LibAccSmallBias LibAccEwSplit LibAccEwHit LibAccEwProb
open LibAccNWPiece LibAccNWThm LibAccNWThmDown LibEulerCrit LibFFInst LibZp

variable (m : Nat)

/-- **Reconstruction from a test that accepts generator outputs less often.** -/
theorem nw_recon_neg (hp : Prime1 (k m)) (kk d : Nat) (f : List Bool → Bool) (D : AF)
    (hgap : 2 ^ ((k m + 1) ^ kk) * cntT (fun s => evA (asgB (Gn (k m) f kk s)) D) (cube ((k m + 1) * (k m + 1))) +
      (k m + 1) ^ kk * d < 2 ^ ((k m + 1) * (k m + 1)) * cntT (fun L => evA (asgB L) D) (cube ((k m + 1) ^ kk))) :
    ∃ F : AF, szA F ≤ szA D + 1 + lvA D * (5 * 2 ^ (kk - 1)) + 1 ∧
      2 ^ (k m + 1) * (2 ^ ((k m + 1) * (k m + 1)) * 2 ^ ((k m + 1) ^ kk) + 2 * d) <
        2 ^ ((k m + 1) * (k m + 1)) * 2 ^ ((k m + 1) ^ kk) * 2 *
          cntT (fun y => beq' (evA (asgB y) F) (f y)) (cube (k m + 1)) :=
  nw_recon_down m hp kk d f D hgap

/-- **Reconstruction from a gap in either direction.** -/
theorem nw_recon_two (hp : Prime1 (k m)) (kk d : Nat) (f : List Bool → Bool) (D : AF)
    (hgap : (2 ^ ((k m + 1) * (k m + 1)) * cntT (fun L => evA (asgB L) D) (cube ((k m + 1) ^ kk)) + (k m + 1) ^ kk * d <
        2 ^ ((k m + 1) ^ kk) * cntT (fun s => evA (asgB (Gn (k m) f kk s)) D) (cube ((k m + 1) * (k m + 1)))) ∨
      (2 ^ ((k m + 1) ^ kk) * cntT (fun s => evA (asgB (Gn (k m) f kk s)) D) (cube ((k m + 1) * (k m + 1))) +
        (k m + 1) ^ kk * d < 2 ^ ((k m + 1) * (k m + 1)) * cntT (fun L => evA (asgB L) D) (cube ((k m + 1) ^ kk)))) :
    ∃ F : AF, szA F ≤ szA D + 1 + lvA D * (5 * 2 ^ (kk - 1)) + 1 ∧
      2 ^ (k m + 1) * (2 ^ ((k m + 1) * (k m + 1)) * 2 ^ ((k m + 1) ^ kk) + 2 * d) <
        2 ^ ((k m + 1) * (k m + 1)) * 2 ^ ((k m + 1) ^ kk) * 2 *
          cntT (fun y => beq' (evA (asgB y) F) (f y)) (cube (k m + 1)) := by
  cases hgap with
  | inl h =>
    match nw_recon m hp kk d f D h with
    | ⟨F, hF, hA⟩ =>
      refine ⟨F, Nat.le_trans hF ?_, hA⟩
      exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.le_succ _) _) 1
  | inr h => exact nw_recon_neg m hp kk d f D h

end LibAccNWNeg

#print axioms LibAccNWNeg.nw_recon_neg
#print axioms LibAccNWNeg.nw_recon_two
