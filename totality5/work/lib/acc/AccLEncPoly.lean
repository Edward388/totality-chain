/-
  lib/acc/AccLEncPoly.lean — T46 shared library, P vs NP cell 4 (A3-EW), amplification: one polynomial bound for the
  length of the L′ input (window 5, 2026-12-19 23:28 PST: "|u| ≤ poly (|F|, 2^q, n)"). For the field tables of F
  with N = |F|, advice of length ≤ N with entries ≤ N and any position word jb, the input u = preI … ++ jb has
  |u| ≤ 2 (t + q + |g| + K + |bs|) + |jb| + 22 (N+1)^3 (len_u_poly).
    len_u_poly
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccGetWBin

namespace LibAccLEncPoly
open LibAccFieldTable LibKumTower LibAccLEnc LibAccLEncF LibAccEncW

/-- **Polynomial length of the L′ input.** -/
theorem len_u_poly {R : Type} (F : FFData R) (t q : Nat) (g : List Bool) (K : Nat) (A : List Nat) (bs jb : List Bool)
    (hA : A.length ≤ F.els.length) (hAe : ∀ a, a ∈ A → a ≤ F.els.length) :
    (preI t F.els.length (tabL (addI F) F.els.length) (tabL (mulI F) F.els.length) (enc F F.K.zero) (enc F F.K.one) q
      g K A bs ++ jb).length ≤
      2 * (t + q + g.length + K + bs.length) + jb.length +
        22 * ((F.els.length + 1) * (F.els.length + 1) * (F.els.length + 1)) := by
  rw [len_app]
  have h := len_preF F t q g K A bs hA hAe
  generalize (preI t F.els.length (tabL (addI F) F.els.length) (tabL (mulI F) F.els.length) (enc F F.K.zero)
    (enc F F.K.one) q g K A bs).length = P at h ⊢
  generalize F.els.length = N at h ⊢
  generalize g.length = G at h ⊢
  generalize bs.length = B at h ⊢
  generalize jb.length = J
  have e : 2 * (t + q + G + K + B) + J + 22 * ((N + 1) * (N + 1) * (N + 1)) =
      ((2 * t + 2) + (2 * N + 2) + 2 * ((N + 1) * ((N + 1) * (2 * N + 2))) + 2 * (2 * N + 2) + (2 * q + 2) +
        (2 * G + 2) + (2 * K + 2) + (N + 1) * (2 * N + 2) + (2 * B + 2)) + J + (18 * (N * N * N) + 52 * (N * N) + 44 * N) := by
    lib_nat
  rw [e]
  exact Nat.le_trans (Nat.add_le_add_right h J) (Nat.le_add_right _ _)

end LibAccLEncPoly

#print axioms LibAccLEncPoly.len_u_poly
