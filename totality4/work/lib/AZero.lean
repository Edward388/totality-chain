/-
  lib/AZero.lean — T46 shared library (G2447, for agent1 T48 (vanishing of CM coefficients)):
    ram_empty, inert_once_empty   the lists of normalized elements are empty
    a_ram         d ∣ n ⇒ a(n) = 0              (N ≡ ρ² mod d, so d ∣ N forces d ∣ ρ)
    a_inert_once  q inert, q ∣ n exactly once ⇒ a(n) = 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.InertA

namespace LibAZero
open LibInt LibGcd LibNormPiA LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibNrmDec
  LibNormList LibASum LibFactorO LibFactorStrict LibInertA

theorem empty_zero (k e n : Nat) (h : ∀ g, g ∈ nrmL k e n → False) : aS k e n = (0, 0) := by
  show sumL (nrmL k e n) = _
  rw [nil_of_empty _ h]; rfl

/-- no normalized element has norm divisible by d. -/
theorem ram_empty (k e : Nat) (hD : ∀ x, x ∣ e + 1 → x = 1 ∨ x = e + 1)
    (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) (n : Nat) (hn : IDv ((e + 1 : Nat) : Int) (n : Int)) :
    ∀ g, g ∈ nrmL k e n → False := fun g hg => by
  obtain ⟨hg1, hg2⟩ := (nrmL_iff k e n g).1 hg
  obtain ⟨x, y⟩ := g
  apply hg2.1
  have hsq : IDv ((e + 1 : Nat) : Int) (rho ((k + 2 : Nat) : Int) (x, y) * rho ((k + 2 : Nat) : Int) (x, y)) := by
    obtain ⟨c, hc⟩ := hn
    refine ⟨c + (x * y + ((k + 2 : Nat) : Int) * (y * y)), ?_⟩
    have e1 := res_norm ((k + 2 : Nat) : Int) x y
    have hN : N ((k + 2 : Nat) : Int) x y = (n : Int) := hg1
    have e2 : rho ((k + 2 : Nat) : Int) (x, y) * rho ((k + 2 : Nat) : Int) (x, y)
        = N ((k + 2 : Nat) : Int) x y - (N ((k + 2 : Nat) : Int) x y - rho ((k + 2 : Nat) : Int) (x, y) * rho ((k + 2 : Nat) : Int) (x, y)) := by
      lib_int
    rw [e2, e1, hN, hc, hK]; lib_int
  cases euclid_int hD hsq with
  | inl h => exact h
  | inr h => exact h

/-- **a(n) = 0 when d ∣ n.** -/
theorem a_ram (k e : Nat) (hD : ∀ x, x ∣ e + 1 → x = 1 ∨ x = e + 1)
    (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) (n : Nat) (hn : IDv ((e + 1 : Nat) : Int) (n : Int)) :
    aS k e n = (0, 0) := empty_zero k e n (ram_empty k e hD hK n hn)

/-- no normalized element has norm q m with q inert, q ∤ m. -/
theorem inert_once_empty (k e : Nat) (q m : Nat) (h1 : 1 < q) (hI : Inert ((k + 2 : Nat) : Int) q)
    (hm : ¬ q ∣ m) : ∀ g, g ∈ nrmL k e (q * m) → False := fun g hg => by
  obtain ⟨hg1, _⟩ := (nrmL_iff k e (q * m) g).1 hg
  obtain ⟨x, y⟩ := g
  have hN : N ((k + 2 : Nat) : Int) x y = (q : Int) * (m : Int) := hg1
  obtain ⟨a, b, _, _, e1⟩ := split_q _ q hI x y (m : Int) hN
  obtain ⟨c, hc⟩ := nonneg_N k a b
  rw [hN, hc] at e1
  apply hm
  refine ⟨c, ?_⟩
  have e2 : q * m = q * (q * c) := by
    apply Int.ofNat.inj
    show (q : Int) * (m : Int) = (q : Int) * ((q : Int) * (c : Int))
    rw [e1]; lib_int
  exact Nat.eq_of_mul_eq_mul_left (Nat.lt_trans (Nat.succ_pos 0) h1) e2

/-- **a(n) = 0 when an inert q divides n exactly once.** -/
theorem a_inert_once (k e : Nat) (q m : Nat) (h1 : 1 < q) (hI : Inert ((k + 2 : Nat) : Int) q)
    (hm : ¬ q ∣ m) : aS k e (q * m) = (0, 0) := empty_zero k e (q * m) (inert_once_empty k e q m h1 hI hm)

end LibAZero

#print axioms LibAZero.empty_zero
#print axioms LibAZero.ram_empty
#print axioms LibAZero.a_ram
#print axioms LibAZero.inert_once_empty
#print axioms LibAZero.a_inert_once
