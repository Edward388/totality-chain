/-
  bsd/CongruentFamily2.lean — T39 cycle 35: the n = 2p family as one statement.

  Lean 4 core plus bsd/Congruent2pF.
    family2_rank0   for every prime p = 8j + 5, the seven non-torsion classes of the two descent maps
                    for y² = x³ − 4p²x (E-side ±2, ±p; E'-side 2, p, 2p) have no primitive solution.
-/
import bsd.Congruent2pF

namespace CongruentFamily2
open FTAChain FrobChain QRChain ESChain BSDChain CongruentDescent Congruent2p Congruent2pP Congruent2pE Congruent2pF

theorem family2_rank0 (j : Nat) (hp : Pr (((j + j + 1) + (j + j + 1)) + ((j + j + 1) + (j + j + 1)) + 1)) (N M e : Nat) :
    let P := ((j + j + 1) + (j + j + 1)) + ((j + j + 1) + (j + j + 1)) + 1
    (N * N + 2 * q4 e * (P * P) = 2 * q4 M → Dv P M ∧ Dv P e) ∧
    (N * N + 2 * q4 M = 2 * q4 e * (P * P) → Dv P M ∧ Dv P e) ∧
    (N * N + P * (4 * q4 e) = P * q4 M → Dv P M ∧ Dv P e) ∧
    (N * N + P * q4 M = P * (4 * q4 e) → Dv P M ∧ Dv P e) ∧
    (N * N = 2 * q4 M + 8 * (P * P) * q4 e → Dv P M ∧ Dv P e) ∧
    (N * N = P * (Mod16.q4 M + 16 * Mod16.q4 e) → Mod16.odd16 (Mod16.r16 M) = false ∧ Mod16.odd16 (Mod16.r16 e) = false) ∧
    (N * N = P * (2 * Mod16.q4 M + 8 * Mod16.q4 e) → Mod16.odd16 (Mod16.r16 M) = false ∧ Mod16.odd16 (Mod16.r16 e) = false) :=
  ⟨descE2 j hp N M e, descEm2 j hp N M e, descEp j hp N M e, descEmp j hp N M e, desc2_5 j hp N M e,
   descP_5 j hp N M e, desc2p_5 j hp N M e⟩

end CongruentFamily2

#print axioms CongruentFamily2.family2_rank0
