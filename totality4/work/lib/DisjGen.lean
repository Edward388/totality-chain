/-
  lib/DisjGen.lean — T46 shared library (G2317, for agent1 T49/T50): lib/DisjPQ without per-case input.
  For P, Q ≥ 2 the form F₁ = Px² + xy + Qy² never takes the value 1, hence for every prime p ∤ PQ the forms
  F₀ = x² + xy + PQy² and F₁ never both represent p.
    ne_one_gen     F₁(x, y) ≠ 1   (P = a + 2, Q = b + 2; y = 0: P·x² = 1 impossible;
                   y ≠ 0: 4P·F₁ + y² = (2Px + y)² + 4PQ·y² > 4P + y²)
    disjGen        p prime, p ∤ P, p ∤ Q ⇒ ¬(F₀(a,b) = p ∧ F₁(c,d) = p)
  Lean 4 core only, proofs by hand (lib_nat_le for the polynomial inequality), no axioms.
-/
import lib.DisjPQ
import lib.NatLe

namespace LibDisjGen
open LibInt LibGcd LibNormPiA LibDisjPQ

theorem big (a b s : Nat) : 4 * (a + 2) + (s + 1) + 1 ≤ 4 * (a + 2) * (b + 2) * (s + 1) := by lib_nat_le

theorem nat_y (a b s M : Nat) (h : M * M + 4 * (a + 2) * (b + 2) * (s + 1) = 4 * (a + 2) + (s + 1)) : False :=
  Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_succ_self (4 * (a + 2) + (s + 1)))
    (Nat.le_trans (big a b s) (Nat.le_trans (Nat.le_add_left _ (M * M)) (Nat.le_of_eq h))))

theorem nat_x (a : Nat) : ∀ X : Nat, (a + 2) * (X * X) = 1 → False
  | 0, h => Nat.noConfusion h
  | k + 1, h => by
    have h2 : 2 ≤ (a + 2) * ((k + 1) * (k + 1)) := by lib_nat_le
    exact absurd (Nat.le_trans h2 (Nat.le_of_eq h)) (by decide)

/-- **F₁ ≠ 1 for P, Q ≥ 2.** -/
theorem ne_one_gen (a b : Nat) (x y : Int) : F1 ((a + 2 : Nat) : Int) ((b + 2 : Nat) : Int) x y ≠ 1 := fun h => by
  cases y with
  | ofNat n =>
    cases n with
    | zero =>
      have e : ((a + 2 : Nat) : Int) * (x * x) = 1 := by
        have e0 : F1 ((a + 2 : Nat) : Int) ((b + 2 : Nat) : Int) x (Int.ofNat 0) = ((a + 2 : Nat) : Int) * (x * x) := by
          unfold F1; show _ = _; lib_int
        exact e0.symm.trans h
      rw [sq_natAbs x] at e
      exact nat_x a _ (Int.ofNat.inj e)
    | succ n =>
      have e : (2 * ((a + 2 : Nat) : Int) * x + Int.ofNat (n + 1)) * (2 * ((a + 2 : Nat) : Int) * x + Int.ofNat (n + 1))
          + 4 * ((a + 2 : Nat) : Int) * ((b + 2 : Nat) : Int) * (Int.ofNat (n + 1) * Int.ofNat (n + 1))
          = 4 * ((a + 2 : Nat) : Int) * F1 ((a + 2 : Nat) : Int) ((b + 2 : Nat) : Int) x (Int.ofNat (n + 1))
            + Int.ofNat (n + 1) * Int.ofNat (n + 1) := by unfold F1; lib_int
      rw [h, sq_natAbs (2 * ((a + 2 : Nat) : Int) * x + Int.ofNat (n + 1))] at e
      have e2 : (n + 1) * (n + 1) = (n * n + n + n) + 1 := by lib_nat
      have e3 := Int.ofNat.inj e
      rw [e2] at e3
      exact nat_y a b _ _ (by rw [e3]; lib_nat)
  | negSucc n =>
    have e : (2 * ((a + 2 : Nat) : Int) * x + Int.negSucc n) * (2 * ((a + 2 : Nat) : Int) * x + Int.negSucc n)
        + 4 * ((a + 2 : Nat) : Int) * ((b + 2 : Nat) : Int) * (Int.ofNat (n + 1) * Int.ofNat (n + 1))
        = 4 * ((a + 2 : Nat) : Int) * F1 ((a + 2 : Nat) : Int) ((b + 2 : Nat) : Int) x (Int.negSucc n)
          + Int.ofNat (n + 1) * Int.ofNat (n + 1) := by
      have en : Int.negSucc n = -Int.ofNat (n + 1) := rfl
      rw [en]; unfold F1; lib_int
    rw [h, sq_natAbs (2 * ((a + 2 : Nat) : Int) * x + Int.negSucc n)] at e
    have e2 : (n + 1) * (n + 1) = (n * n + n + n) + 1 := by lib_nat
    have e3 := Int.ofNat.inj e
    rw [e2] at e3
    exact nat_y a b _ _ (by rw [e3]; lib_nat)

/-- **No prime p ∤ PQ is represented by both x² + xy + PQy² and Px² + xy + Qy² (P, Q ≥ 2).** -/
theorem disjGen (a b : Nat) {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp0 : (p : Int) ≠ 0)
    (hpP : ¬ IDv (p : Int) ((a + 2 : Nat) : Int)) (hpQ : ¬ IDv (p : Int) ((b + 2 : Nat) : Int)) {u v w z : Int}
    (h0 : F0 ((a + 2 : Nat) : Int) ((b + 2 : Nat) : Int) u v = (p : Int))
    (h1 : F1 ((a + 2 : Nat) : Int) ((b + 2 : Nat) : Int) w z = (p : Int)) : False :=
  disjPQ (ne_one_gen a b) hP hp0 hpP hpQ h0 h1

end LibDisjGen

#print axioms LibDisjGen.big
#print axioms LibDisjGen.ne_one_gen
#print axioms LibDisjGen.disjGen

#print axioms LibDisjGen.nat_y
#print axioms LibDisjGen.nat_x
