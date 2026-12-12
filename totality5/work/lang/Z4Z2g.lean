/-
  lang/Z4Z2g — T43, cycle 427: **8 | #E(𝔽_p) ∪ {O} for y² = x(x + a²)(x + b²)** (torsion Z/4 × Z/2: P = (ab, ab(a + b)) of order 4
  and T_a = (−a², 0)), a, b, a ± b ≠ 0, p odd.

  Orbit42 with t = τ_P (Z4Z2c), s = σ_a (FullTwo.ta at −a², −b²): t⁴ = σ₀² = id (Z4Z2c.tauP2, G5Two.tau2), s² = id (FullTwo.TT2),
  st = ts (Z4Z2f.comm), the curve indicator is invariant (Z4Z2c.onE_tauP, FullTwo.onE_TT). Fixed points: t, t², t³, st, st³ all
  lead to σ₀ x = x (the elements of order 4 square to σ₀), s and st² = σ_b (FullTwo.key) are the other 2-torsion translations;
  none fixes a point of E ∪ {O} (G5Two.onE_fix, FullTwo.onE_TTfix: discriminants (a² − b²)², b⁴, a⁴ ≠ 0).
    sig_eq, g8
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.Z4Z2f
import lang.Orbit42

namespace Z4Z2g

open FTAChain ZMod YMChain FiniteRecChain QChar ConicSum PencilClosed G4Step G4Gen G4Map Pairs G5Two Z4Z2 Z4Z2c Z4Z2d Orbit42
open FiniteRecChain (ite_pos' ite_neg')

variable (m : Nat) (a b : Zp (2 * m + 1 + 1))

theorem sig_eq (Q : Option (Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1))) : FullTwo.sig m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (a))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (b) (b))) Q = G5Two.tau m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).mul (b) (b))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).mul (b) (b))) Q := by
  unfold FullTwo.sig
  rw [show (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (a))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (b) (b)))) = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).mul (b) (b)) by lib_ring, show (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (a))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (b) (b))) = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).mul (b) (b)) by lib_ring]

/-- **8 | 1 + #E(𝔽_p)** for y² = x(x + a²)(x + b²). -/
theorem g8 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (hg : Good m a b) :
    ∃ k : Int, 1 + sumK LibInt.intR (cnt2 m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).mul (b) (b))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).mul (b) (b)))) (pL m) = 8 * k := by
  have hBn : (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).mul (b) (b)) ≠ (ring (2 * m + 1 + 1)).zero := nz_mul m hpr _ _ (nz_mul m hpr _ _ hg.1 hg.1) (nz_mul m hpr _ _ hg.2.1 hg.2.1)
  have haa : (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (a)) ≠ (ring (2 * m + 1 + 1)).zero := fun e => nz_mul m hpr _ _ hg.1 hg.1 (by rw [show (ring (2 * m + 1 + 1)).mul (a) (a) = (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (a))) by lib_ring, e]; lib_ring)
  have hbb : (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (b) (b)) ≠ (ring (2 * m + 1 + 1)).zero := fun e => nz_mul m hpr _ _ hg.2.1 hg.2.1 (by rw [show (ring (2 * m + 1 + 1)).mul (b) (b) = (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (b) (b))) by lib_ring, e]; lib_ring)
  have hab' : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (a))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (b) (b)))) ≠ (ring (2 * m + 1 + 1)).zero := fun e => nz_mul m hpr _ _ hg.2.2.2.1 hg.2.2.1
    (by rw [show (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).neg (b))) ((ring (2 * m + 1 + 1)).add (a) (b)) = (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (a))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (b) (b))))) by lib_ring, e]; lib_ring)
  have hBa : (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (a))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (a))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (b) (b))))) ≠ (ring (2 * m + 1 + 1)).zero := nz_mul m hpr _ _ haa hab'
  have hd0 : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).mul (b) (b))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).mul (b) (b)))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).mul (b) (b))))) ≠ (ring (2 * m + 1 + 1)).zero := by
    rw [show (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).mul (b) (b))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).mul (b) (b)))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).mul (b) (b))))) = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).neg (b))) ((ring (2 * m + 1 + 1)).add (a) (b))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).neg (b))) ((ring (2 * m + 1 + 1)).add (a) (b))) by lib_ring]
    exact nz_mul m hpr _ _ (nz_mul m hpr _ _ hg.2.2.2.1 hg.2.2.1) (nz_mul m hpr _ _ hg.2.2.2.1 hg.2.2.1)
  have hda : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (a)))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (b) (b))))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (a)))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (b) (b)))))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (a))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (a))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (b) (b)))))))) ≠ (ring (2 * m + 1 + 1)).zero := by
    rw [show (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (a)))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (b) (b))))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (a)))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (b) (b)))))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (a))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (a))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (b) (b)))))))) = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (b) (b))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (b) (b))) by lib_ring]; exact nz_mul m hpr _ _ hbb hbb
  have hdb : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (b) (b)))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (a))))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (b) (b)))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (a)))))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (b) (b))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (b) (b))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (a)))))))) ≠ (ring (2 * m + 1 + 1)).zero := by
    rw [show (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (b) (b)))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (a))))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (b) (b)))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (a)))))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (b) (b))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (b) (b))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (a)))))))) = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (a))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (a))) by lib_ring]; exact nz_mul m hpr _ _ haa haa
  have ht2 : ∀ Q, tauP m a b (tauP m a b Q) = G5Two.tau m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).mul (b) (b))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).mul (b) (b))) Q := fun Q => tauP2 m a b hpr hg.1 hg.2.1 hg.2.2.1 hg.2.2.2.2 Q
  have hs2 : ∀ Q, Z4Z2e.sa m a b (Z4Z2e.sa m a b Q) = Q := fun Q => by
    unfold Z4Z2e.sa FullTwo.ta; exact FullTwo.TT2 m _ _ _ hpr hBa Q
  have hst : ∀ Q, Z4Z2e.sa m a b (tauP m a b Q) = tauP m a b (Z4Z2e.sa m a b Q) := fun Q => Z4Z2f.comm m a b hpr hg Q
  have hfix0 : ∀ Q, G5Two.tau m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).mul (b) (b))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).mul (b) (b))) Q = Q → G5Two.onE m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).mul (b) (b))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).mul (b) (b))) Q = 0 := fun Q h => G5Two.onE_fix m hpr _ _ hg.2.2.2.2 hd0 Q h
  have hfixa : ∀ Q, Z4Z2e.sa m a b Q = Q → G5Two.onE m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).mul (b) (b))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).mul (b) (b))) Q = 0 := fun Q h =>
    FullTwo.onE_TTfix m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).mul (b) (b))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).mul (b) (b))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (a)))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (b) (b))))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (a))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (a))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (b) (b)))))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (a))) (fun x => by lib_ring) hpr hg.2.2.2.2 hda Q h
  have hfixb : ∀ Q, FullTwo.tb m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (a))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (b) (b))) Q = Q → G5Two.onE m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).mul (b) (b))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).mul (b) (b))) Q = 0 := fun Q h =>
    FullTwo.onE_TTfix m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).mul (b) (b))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).mul (b) (b))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (b) (b)))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (a))))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (b) (b))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (b) (b))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (a)))))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (b) (b))) (fun x => by lib_ring) hpr hg.2.2.2.2 hdb Q h
  have e : sumK LibInt.intR (G5Two.onE m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).mul (b) (b))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).mul (b) (b)))) (ptsL m) = 1 + sumK LibInt.intR (cnt2 m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).mul (b) (b))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).mul (b) (b)))) (pL m) := by
    show LibInt.intR.add 1 (sumK LibInt.intR (G5Two.onE m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).mul (b) (b))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).mul (b) (b)))) ((pL m).map some)) = _
    rw [sum_map]; rfl
  rw [← e]
  refine ⟨_, orbit42 (ptsL m) (complete_pts m) (code m) (code_inj m) (Z4Z2e.sa m a b) (tauP m a b)
    (fun y => hs2 y) (fun y => by show tauP m a b (tauP m a b (tauP m a b (tauP m a b y))) = y; rw [ht2, ht2, G5Two.tau2 m hpr _ _ hBn])
    (fun y => hst y) (G5Two.onE m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).mul (b) (b))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).mul (b) (b))))
    (fun Q => by unfold Z4Z2e.sa FullTwo.ta; exact FullTwo.onE_TT m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).mul (b) (b))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).mul (b) (b))) _ _ _ (fun x => by lib_ring) hpr Q)
    (fun Q => onE_tauP m a b hpr Q) ?_⟩
  intro x hx
  have ht4 : ∀ y, tauP m a b (tauP m a b (tauP m a b (tauP m a b y))) = y := fun y => by rw [ht2, ht2, G5Two.tau2 m hpr _ _ hBn]
  have hfix2 : tauP m a b (tauP m a b x) = x → G5Two.onE m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).mul (b) (b))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).mul (b) (b))) x = 0 := fun h => hfix0 x (by rw [← ht2]; exact h)
  rcases hx with h | h | h | h | h | h | h
  · have h' : tauP m a b x = x := h
    exact hfix2 (by rw [h', h'])
  · exact hfix2 h
  · have h' : tauP m a b (tauP m a b (tauP m a b x)) = x := h
    have h1 : tauP m a b x = x := by
      calc tauP m a b x = tauP m a b (tauP m a b (tauP m a b (tauP m a b x))) := by rw [h']
        _ = x := ht4 x
    exact hfix2 (by rw [h1, h1])
  · exact hfixa x h
  · have h' : Z4Z2e.sa m a b (tauP m a b x) = x := h
    exact hfix2 (by
      calc tauP m a b (tauP m a b x) = tauP m a b (Z4Z2e.sa m a b (Z4Z2e.sa m a b (tauP m a b x))) := by rw [hs2]
        _ = Z4Z2e.sa m a b (tauP m a b (Z4Z2e.sa m a b (tauP m a b x))) := (hst _).symm
        _ = x := by rw [h', h'])
  · have h' : Z4Z2e.sa m a b (tauP m a b (tauP m a b x)) = x := h
    rw [ht2, ← sig_eq] at h'
    unfold Z4Z2e.sa at h'
    rw [← FullTwo.comm m _ _ hpr haa hbb hab', FullTwo.key m _ _ hpr haa hbb hab'] at h'
    exact hfixb x h'
  · have h' : Z4Z2e.sa m a b (tauP m a b (tauP m a b (tauP m a b x))) = x := h
    have hc3 : ∀ y, Z4Z2e.sa m a b (tauP m a b (tauP m a b (tauP m a b y))) = tauP m a b (tauP m a b (tauP m a b (Z4Z2e.sa m a b y))) := fun y => by rw [hst, hst, hst]
    have e6 : tauP m a b (tauP m a b (tauP m a b (tauP m a b (tauP m a b (tauP m a b x))))) = x := by
      calc tauP m a b (tauP m a b (tauP m a b (tauP m a b (tauP m a b (tauP m a b x))))) = tauP m a b (tauP m a b (tauP m a b (Z4Z2e.sa m a b (Z4Z2e.sa m a b (tauP m a b (tauP m a b (tauP m a b x))))))) := by rw [hs2]
        _ = Z4Z2e.sa m a b (tauP m a b (tauP m a b (tauP m a b (Z4Z2e.sa m a b (tauP m a b (tauP m a b (tauP m a b x))))))) := (hc3 _).symm
        _ = x := by rw [h', h']
    exact hfix2 (by
      calc tauP m a b (tauP m a b x) = tauP m a b (tauP m a b (tauP m a b (tauP m a b (tauP m a b (tauP m a b x))))) := (ht4 _).symm
        _ = x := e6)

end Z4Z2g

#print axioms Z4Z2g.sig_eq
#print axioms Z4Z2g.g8
