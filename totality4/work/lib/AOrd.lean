/-
  lib/AOrd.lean — T46 shared library (G2582, for agent1 (CM forms are ordinary at split primes)):
    below, dY_case, core   small Nat contradictions (no omega)
    ordinary               split p ≠ d:  p ∤ aZ(p)
  (from aZ(p)² + d y² = 4p with d = 4k + 7 ≥ 7: p ∣ aZ(p) forces p ≤ 4 or aZ(p) = 0, both impossible)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ARat
import lib.BoxBound

namespace LibAOrd
open LibInt LibGcd LibNormPiA LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibASum LibARec LibAMult LibARat
  LibBoxBound LibFactorStrict LibAPn

theorem below {n c R : Nat} (h : n = c + R) (hc : n < c) : False := by
  have : c ≤ n := by rw [h]; exact Nat.le_add_right c R
  exact Nat.lt_irrefl n (Nat.lt_of_lt_of_le hc this)

theorem dY_case (d Y n m : Nat) (hd : 7 ≤ d) (hnm : m < n) (hn7 : n < m + 7) (h : n = m + d * (Y * Y)) : False := by
  cases Y with
  | zero =>
    rw [show d * (0 * 0) = 0 by lib_nat, Nat.add_zero] at h
    rw [h] at hnm; exact Nat.lt_irrefl _ hnm
  | succ Y =>
    obtain ⟨t, ht⟩ := Nat.le.dest hd
    rw [← ht, show m + (7 + t) * ((Y + 1) * (Y + 1)) = (m + 7) + (t + (7 + t) * (Y * Y + 2 * Y)) by lib_nat] at h
    exact below h hn7

theorem core (p a d Y : Nat) (hd : 7 ≤ d) (hP : ∀ x, x ∣ p → x = 1 ∨ x = p) (hp1 : 1 < p)
    (h : 4 * p = p * (a + 1) * (p * (a + 1)) + d * (Y * Y)) : False := by
  match p, hP, hp1, h with
  | 0, _, hp1, _ => exact absurd hp1 (by decide)
  | 1, _, hp1, _ => exact absurd hp1 (Nat.lt_irrefl 1)
  | 4, hP, _, _ =>
    cases hP 2 ⟨2, rfl⟩ with
    | inl h2 => exact absurd h2 (by decide)
    | inr h2 => exact absurd h2 (by decide)
  | 2, _, _, h =>
    cases a with
    | zero => exact dY_case d Y 8 4 hd (by decide) (by decide) h
    | succ a =>
      rw [show 2 * (a + 1 + 1) * (2 * (a + 1 + 1)) + d * (Y * Y) = 9 + (7 + 16 * a + 4 * (a * a) + d * (Y * Y)) by lib_nat] at h
      exact below h (by decide)
  | 3, _, _, h =>
    cases a with
    | zero => exact dY_case d Y 12 9 hd (by decide) (by decide) h
    | succ a =>
      rw [show 3 * (a + 1 + 1) * (3 * (a + 1 + 1)) + d * (Y * Y) = 13 + (23 + 36 * a + 9 * (a * a) + d * (Y * Y)) by lib_nat] at h
      exact below h (by decide)
  | s + 5, _, _, h =>
    rw [show (s + 5) * (a + 1) * ((s + 5) * (a + 1)) + d * (Y * Y)
        = (4 * (s + 5) + 1) + (4 + 6 * s + s * s + (s + 5) * (s + 5) * (a * (a + 2)) + d * (Y * Y)) by lib_nat] at h
    exact below h (Nat.lt_succ_self _)

/-- **CM forms are ordinary at split primes.** -/
theorem ordinary (k e : Nat) (h1 : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int))
    {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp1 : 1 < p) (hpd : p ≠ e + 1) (x y : Int)
    (hxy : N ((k + 2 : Nat) : Int) x y = (p : Int)) (hπ : Nrm (e + 1) ((k + 2 : Nat) : Int) (x, y)) :
    ¬ IDv (p : Int) (aZ k e p) := fun hdv => by
  have ea : aZ k e p = 2 * x + y := congrArg Prod.fst (a_split k e h1 hp hn hpm hK hP hp1 hpd x y hxy hπ)
  rw [ea] at hdv
  have hr := four_norm_nat k x y p hxy
  obtain ⟨a, ha⟩ := idv_natAbs hdv
  rw [ha] at hr
  have he : e + 1 = 4 * k + 7 := by
    apply Int.ofNat.inj
    show ((e + 1 : Nat) : Int) = ((4 * k + 7 : Nat) : Int)
    rw [← hK]
    show 4 * ((k : Int) + 2) - 1 = 4 * (k : Int) + 7
    lib_int
  have hD := prime_of_table h1 hp
  rw [he] at hD hpd
  cases a with
  | zero =>
    have h4 : 4 * p = (4 * k + 7) * (y.natAbs * y.natAbs) := by rw [hr]; lib_nat
    have n4 : ¬ (4 * k + 7) ∣ 4 := fun ⟨c, hc⟩ => by
      cases c with
      | zero => rw [Nat.mul_zero] at hc; exact Nat.noConfusion hc
      | succ c =>
        rw [show (4 * k + 7) * (c + 1) = 7 + (4 * k + (4 * k + 7) * c) by lib_nat] at hc
        exact below hc (by decide)
    have np : ¬ (4 * k + 7) ∣ p := fun hdp => by
      cases hP _ hdp with
      | inl e1 =>
        have e1' : 1 = 7 + 4 * k := by rw [← e1]; lib_nat
        exact below e1' (by decide)
      | inr e2 => exact hpd e2.symm
    exact LibAMult.euclid_nat hD n4 np ⟨y.natAbs * y.natAbs, h4⟩
  | succ a => exact core p a (4 * k + 7) y.natAbs (Nat.le_add_left 7 (4 * k)) hP hp1 hr

end LibAOrd

#print axioms LibAOrd.dY_case
#print axioms LibAOrd.core
#print axioms LibAOrd.ordinary

#print axioms LibAOrd.below
