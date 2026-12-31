/-
  lib/AOddOmega56.lean — T46 shared library (odd perfect numbers with five or six prime factors: p = 3, q ≤ 11):
    p_eq3      at most six increasing odd primes, perfect  ⇒  the smallest is 3   (no3_lt7)
    five_q     five factors:  p = 3 and q ≤ 11   (five_q_le11)
    six_q      six factors:   p = 3 and q ≤ 11   (six_q_le11)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AOddOmega4q5
import lib.AOddPerfect56

namespace LibAOddOmega56
open DetChain LibInt LibAOddPerfectList LibAOddPerfectNo3 LibAOddEuler LibAOddOmega4q5

theorem p_eq3 (x : Nat × Nat) (L : List (Nat × Nat)) (hp : primesP (x :: L)) (hc : chainP (x :: L))
    (ho : oddsP (x :: L)) (hlen : lenLe B6 (x :: L))
    (h : LibDivFun.sig intR 1 (nval (x :: L)) = 2 * ((nval (x :: L) : Nat) : Int)) : x.1 = 2 := by
  obtain ⟨c1, hc1⟩ := ho.1
  have h1 : 1 ≤ x.1 := Nat.le_of_lt_succ hp.1.1
  cases c1 with
  | zero => rw [hc1] at h1; exact absurd h1 (by decide)
  | succ c1 => cases c1 with
    | zero => exact hc1
    | succ c1 =>
      have h4 : 4 ≤ x.1 := by rw [hc1]; exact Nat.le.intro (k := 2 * c1) (by lib_nat)
      exact absurd h (no3_lt7 x L hp hc h4 hlen)

theorem q_le {x y : Nat × Nat} {L : List (Nat × Nat)} (ho : oddsP (x :: y :: L)) (hx : x.1 = 2)
    (hc : chainP (x :: y :: L)) (hfar : 12 ≤ y.1 → False) : y.1 ≤ 10 := by
  have h0 : 2 < y.1 := by have := hc.1; rw [hx] at this; exact this
  rcases step2 ho.2.1 ⟨1, rfl⟩ h0 with e | h1
  · rw [e]; decide
  rcases step2 ho.2.1 ⟨2, rfl⟩ (lt2 h1) with e | h2
  · rw [e]; decide
  rcases step2 ho.2.1 ⟨3, rfl⟩ (lt2 h2) with e | h3
  · rw [e]; decide
  rcases step2 ho.2.1 ⟨4, rfl⟩ (lt2 h3) with e | h4
  · rw [e]; decide
  exact (hfar h4).elim

/-- **A five-factor odd perfect number has p = 3 and q ≤ 11.** -/
theorem five_q (x y z u v : Nat × Nat) (hp : primesP [x, y, z, u, v]) (hc : chainP [x, y, z, u, v])
    (ho : oddsP [x, y, z, u, v]) (h : LibDivFun.sig intR 1 (nval [x, y, z, u, v]) = 2 * ((nval [x, y, z, u, v] : Nat) : Int)) :
    x.1 = 2 ∧ y.1 ≤ 10 := by
  have hx := p_eq3 x [y, z, u, v] hp hc ho trivial h
  exact ⟨hx, q_le ho hx hc (fun hy =>
    LibAOddPerfectSmallOmega.five_q_le11 x y [z, u, v] hp hc hx hy trivial h)⟩

/-- **A six-factor odd perfect number has p = 3 and q ≤ 11.** -/
theorem six_q (x y z u v w : Nat × Nat) (hp : primesP [x, y, z, u, v, w]) (hc : chainP [x, y, z, u, v, w])
    (ho : oddsP [x, y, z, u, v, w])
    (h : LibDivFun.sig intR 1 (nval [x, y, z, u, v, w]) = 2 * ((nval [x, y, z, u, v, w] : Nat) : Int)) :
    x.1 = 2 ∧ y.1 ≤ 10 := by
  have hx := p_eq3 x [y, z, u, v, w] hp hc ho trivial h
  exact ⟨hx, q_le ho hx hc (fun hy =>
    LibAOddPerfect56.six_q_le11 x y [z, u, v, w] hp hc hx hy trivial h)⟩

end LibAOddOmega56

#print axioms LibAOddOmega56.p_eq3
#print axioms LibAOddOmega56.five_q
#print axioms LibAOddOmega56.six_q

#print axioms LibAOddOmega56.q_le
