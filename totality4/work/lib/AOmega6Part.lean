/-
  lib/AOmega6Part.lean — T46 shared library (six prime factors: the second prime is 5 or 7):
    B6, via_box   the box p = 3, q = m + 1 fixed, the other four primes open; a checked certificate on it excludes the case
    ok11          the q = 11 certificate (AOmega6Q11Box, 7349 nodes)
    six_q57       an odd perfect number with exactly six prime factors has p = 3 and q ∈ {5, 7}
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AOmega6Q11Box
import lib.AOddLower
import lib.AOddOmega56

namespace LibAOmega6Part
open LibAOddPerfectList LibAOddEuler LibANoSets LibABoxCheck LibABoxRange LibAOddPerfectNo3

def B6 (m : Nat) : List RB :=
  [⟨2, some 2, 1, none⟩, ⟨m, some m, 1, none⟩, ⟨m + 1, none, 1, none⟩, ⟨m + 2, none, 1, none⟩,
   ⟨m + 3, none, 1, none⟩, ⟨m + 4, none, 1, none⟩]

theorem via_box (m : Nat) (c : RCert) (hok : checkR (B6 m) c = true) (x y z u v w : Nat × Nat)
    (hp : primesP [x, y, z, u, v, w]) (hc : chainP [x, y, z, u, v, w]) (ho : oddsP [x, y, z, u, v, w])
    (hpos : posE [x, y, z, u, v, w]) (hx : x.1 = 2) (hy : y.1 = m) : ¬ Perf [x, y, z, u, v, w] := by
  have h3 : m + 1 ≤ z.1 := by rw [← hy]; exact hc.2.1
  have h4 : m + 2 ≤ u.1 := Nat.le_trans (Nat.succ_le_succ h3) hc.2.2.1
  have h5 : m + 3 ≤ v.1 := Nat.le_trans (Nat.succ_le_succ h4) hc.2.2.2.1
  have h6 : m + 4 ≤ w.1 := Nat.le_trans (Nat.succ_le_succ h5) hc.2.2.2.2.1
  exact not_perfect_range _ _ _ hok
    ⟨⟨Nat.le_of_eq hx.symm, Nat.le_of_eq hx, hpos.1, trivial⟩,
     ⟨Nat.le_of_eq hy.symm, Nat.le_of_eq hy, hpos.2.1, trivial⟩,
     ⟨h3, trivial, hpos.2.2.1, trivial⟩, ⟨h4, trivial, hpos.2.2.2.1, trivial⟩,
     ⟨h5, trivial, hpos.2.2.2.2.1, trivial⟩, ⟨h6, trivial, hpos.2.2.2.2.2.1, trivial⟩, trivial⟩ hp hc ho

theorem ok11 : checkR (B6 10) LibAOmega6Q11Box.c0 = true := LibAOmega6Q11Box.cert_ok

/-- **Six prime factors: p = 3 and q ∈ {5, 7}.** -/
theorem six_q57 (x y z u v w : Nat × Nat)
    (hp : primesP [x, y, z, u, v, w]) (hc : chainP [x, y, z, u, v, w]) (ho : oddsP [x, y, z, u, v, w])
    (hpos : posE [x, y, z, u, v, w]) (h : Perf [x, y, z, u, v, w]) : x.1 = 2 ∧ (y.1 = 4 ∨ y.1 = 6) := by
  obtain ⟨hx, hy10⟩ := LibAOddOmega56.six_q x y z u v w hp hc ho h
  refine ⟨hx, ?_⟩
  obtain ⟨c, ec⟩ := ho.2.1
  have hy4 : 4 ≤ y.1 := LibAOddLower.even_step (k := 1) ec (Nat.lt_of_le_of_lt (Nat.le_of_eq hx.symm) hc.1)
  cases Nat.eq_or_lt_of_le hy4 with
  | inl e => exact Or.inl e.symm
  | inr l4 =>
  have hy6 : 6 ≤ y.1 := LibAOddLower.even_step (k := 2) ec l4
  cases Nat.eq_or_lt_of_le hy6 with
  | inl e => exact Or.inr e.symm
  | inr l6 =>
  have hy10' : 10 ≤ y.1 := LibAOddLower.skip (k := 3) ec l6 hp.2.1 LibAOddLower.not_prime9
  exact (via_box 10 _ ok11 x y z u v w hp hc ho hpos hx (Nat.le_antisymm hy10 hy10') h).elim

end LibAOmega6Part

#print axioms LibAOmega6Part.via_box
#print axioms LibAOmega6Part.ok11
#print axioms LibAOmega6Part.six_q57
