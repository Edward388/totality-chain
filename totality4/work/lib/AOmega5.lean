/-
  lib/AOmega5.lean — T46 shared library (odd perfect numbers have at least six prime factors):
    no_omega5   no odd perfect number has exactly five distinct prime factors
                (one prime-range certificate on the open box, 563117 nodes, checked in chunks: AOmega5Box)
    omega_ge6   an odd perfect number has at least six distinct prime factors (Gradstein)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AOmega5Box
import lib.AOmega4Box
import lib.AOmega4

namespace LibAOmega5
open LibAOddPerfectList LibAOddEuler LibANoSets LibABoxCheck LibABoxRange

/-- **No odd perfect number has exactly five distinct prime factors.** -/
theorem no_omega5 (P1 a P2 b P3 c P4 d P5 e : Nat)
    (hp : primesP [(P1, a), (P2, b), (P3, c), (P4, d), (P5, e)])
    (hc : LibAOddPerfectNo3.chainP [(P1, a), (P2, b), (P3, c), (P4, d), (P5, e)])
    (ho : oddsP [(P1, a), (P2, b), (P3, c), (P4, d), (P5, e)])
    (hpos : posE [(P1, a), (P2, b), (P3, c), (P4, d), (P5, e)]) :
    ¬ Perf [(P1, a), (P2, b), (P3, c), (P4, d), (P5, e)] := by
  have h1 : 2 ≤ P1 := LibAOmega4Box.two_le_odd hp.1 ho.1
  have h2 : 3 ≤ P2 := Nat.le_trans (Nat.succ_le_succ h1) hc.1
  have h3 : 4 ≤ P3 := Nat.le_trans (Nat.succ_le_succ h2) hc.2.1
  have h4 : 5 ≤ P4 := Nat.le_trans (Nat.succ_le_succ h3) hc.2.2.1
  have h5 : 6 ≤ P5 := Nat.le_trans (Nat.succ_le_succ h4) hc.2.2.2.1
  exact not_perfect_range _ _ _ LibAOmega5Box.cert_ok
    ⟨⟨h1, trivial, hpos.1, trivial⟩, ⟨h2, trivial, hpos.2.1, trivial⟩, ⟨h3, trivial, hpos.2.2.1, trivial⟩,
     ⟨h4, trivial, hpos.2.2.2.1, trivial⟩, ⟨h5, trivial, hpos.2.2.2.2.1, trivial⟩, trivial⟩ hp hc ho

/-- **Gradstein: an odd perfect number has at least six distinct prime factors.** -/
theorem omega_ge6 (L : List (Nat × Nat)) (hp : primesP L) (hc : LibAOddPerfectNo3.chainP L) (ho : oddsP L)
    (hpos : posE L) (h : Perf L) : 6 ≤ L.length := by
  have h5 := LibAOmega4.omega_ge5 L hp hc ho hpos h
  cases Nat.lt_or_ge L.length 6 with
  | inr g => exact g
  | inl l =>
    have e5 : L.length = 5 := Nat.le_antisymm (Nat.le_of_lt_succ l) h5
    cases L with
    | nil => exact absurd (show (0 : Nat) = 5 from e5) (by decide)
    | cons x L =>
    cases L with
    | nil => exact absurd (show (1 : Nat) = 5 from e5) (by decide)
    | cons y L =>
    cases L with
    | nil => exact absurd (show (2 : Nat) = 5 from e5) (by decide)
    | cons z L =>
    cases L with
    | nil => exact absurd (show (3 : Nat) = 5 from e5) (by decide)
    | cons w L =>
    cases L with
    | nil => exact absurd (show (4 : Nat) = 5 from e5) (by decide)
    | cons v L =>
    cases L with
    | cons u L =>
      have e : L.length + 1 + 1 + 1 + 1 + 1 + 1 = 5 := e5
      exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj e)))))
    | nil =>
      exact (no_omega5 x.1 x.2 y.1 y.2 z.1 z.2 w.1 w.2 v.1 v.2 hp hc ho hpos h).elim

end LibAOmega5

#print axioms LibAOmega5.no_omega5
#print axioms LibAOmega5.omega_ge6
