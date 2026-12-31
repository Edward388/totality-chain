/-
  lib/SignTable.lean — T46 shared library (G2419, for agent1 T48 (normalization of Hecke characters)):
  for the six class-number-one discriminants d = 7, 11, 19, 43, 67, 163, decided by finite tables and lifted to ℤ:
    anyB, allB, anyB_sound, allB_sound   bounded Boolean search with soundness by induction (no List lemmas)
    prime_of_table   allB (e < 2 ∨ d mod e ≠ 0) ⇒ the divisors of d are 1 and d
    neg_one_of_table −1 is not a square mod d
    pm_of_table      d ∤ z ⇒ z or −z is a square mod d
    exactly_one      with lib/ResNorm.not_both: exactly one of z, −z is a square mod d
    tables           the three tables hold for d = 7, 11, 19, 43, 67, 163
  Lean 4 core only, proofs by hand plus decided tables, no axioms.
-/
import lib.ResNorm
import lib.NatModBridge

namespace LibSignTable
open LibInt LibGcd LibNormPiA LibRepRed LibResNorm

def anyB (f : Nat → Bool) : Nat → Bool
  | 0 => false
  | n + 1 => f n || anyB f n

def allB (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => f n && allB f n

theorem or_split {x y : Bool} (h : (x || y) = true) : x = true ∨ y = true := by
  cases x
  · exact Or.inr h
  · exact Or.inl rfl

theorem and_split {x y : Bool} (h : (x && y) = true) : x = true ∧ y = true := by
  cases x
  · exact Bool.noConfusion h
  · exact ⟨rfl, h⟩

theorem anyB_sound (f : Nat → Bool) : ∀ n, anyB f n = true → ∃ x, x < n ∧ f x = true
  | 0, h => Bool.noConfusion h
  | n + 1, h => by
    cases or_split h with
    | inl h1 => exact ⟨n, Nat.lt_succ_self n, h1⟩
    | inr h2 =>
      obtain ⟨x, hx, hf⟩ := anyB_sound f n h2
      exact ⟨x, Nat.lt_trans hx (Nat.lt_succ_self n), hf⟩

theorem allB_sound (f : Nat → Bool) : ∀ n, allB f n = true → ∀ x, x < n → f x = true
  | 0, _, x, hx => absurd hx (Nat.not_succ_le_zero x)
  | n + 1, h, x, hx => by
    obtain ⟨h1, h2⟩ := and_split h
    cases Nat.decEq x n with
    | isTrue e => rw [e]; exact h1
    | isFalse ne =>
      have : x < n := by
        cases Nat.lt_or_ge x n with
        | inl l => exact l
        | inr g => exact absurd (Nat.le_antisymm (Nat.le_of_lt_succ hx) g) ne
      exact allB_sound f n h2 x this

def primeT (d : Nat) : Bool := allB (fun e => Nat.blt e 2 || !(Nat.beq (d % e) 0)) d
def negT (d : Nat) : Bool := allB (fun x => !(Nat.beq ((x * x + 1) % d) 0)) d
def pmT (d : Nat) : Bool :=
  allB (fun r => Nat.beq r 0 || anyB (fun x => Nat.beq ((x * x) % d) r) d || anyB (fun x => Nat.beq ((x * x + r) % d) 0) d) d

theorem tables : (primeT 7 && negT 7 && pmT 7 && primeT 11 && negT 11 && pmT 11 && primeT 19 && negT 19 && pmT 19 &&
    primeT 43 && negT 43 && pmT 43 && primeT 67 && negT 67 && pmT 67 && primeT 163 && negT 163 && pmT 163) = true := by
  decide +kernel

theorem dvd_mod {d n : Nat} (hd : 0 < d) (h : d ∣ n) : n % d = 0 := by
  rw [LibNatMod.mod_eq_md hd]; exact LibMod.md_zero_of_dvd hd h

theorem mod_dvd {d n : Nat} (hd : 0 < d) (h : n % d = 0) : d ∣ n := by
  rw [LibNatMod.mod_eq_md hd] at h; exact LibMod.dvd_of_md_zero h

theorem le_of_dvd' {e d : Nat} (hd : 0 < d) (h : e ∣ d) : e ≤ d := by
  obtain ⟨c, hc⟩ := h
  cases c with
  | zero => rw [Nat.mul_zero] at hc; rw [hc] at hd; exact absurd hd (Nat.lt_irrefl 0)
  | succ c => rw [hc]; show e ≤ e * c + e; exact Nat.le_add_left e (e * c)

/-- **Primality from the table.** -/
theorem prime_of_table {d : Nat} (hd : 1 < d) (hT : primeT d = true) : ∀ e, e ∣ d → e = 1 ∨ e = d := fun e he => by
  have hd0 : 0 < d := Nat.lt_trans (Nat.lt_succ_self 0) hd
  have hle := le_of_dvd' hd0 he
  cases Nat.decEq e d with
  | isTrue h => exact Or.inr h
  | isFalse ne =>
    have hlt : e < d := by
      cases Nat.lt_or_ge e d with
      | inl l => exact l
      | inr g => exact absurd (Nat.le_antisymm hle g) ne
    have hf := allB_sound _ d hT e hlt
    cases or_split hf with
    | inl h2 =>
      -- e < 2
      have h2' : e < 2 := Nat.le_of_ble_eq_true h2
      cases e with
      | zero => obtain ⟨c, hc⟩ := he; rw [Nat.zero_mul] at hc; rw [hc] at hd; exact absurd hd (by decide)
      | succ e' =>
        cases e' with
        | zero => exact Or.inl rfl
        | succ e'' => exact absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h2')) (Nat.not_succ_le_zero e'')
    | inr h3 =>
      exfalso
      have he0 : 0 < e := by
        cases e with
        | zero => obtain ⟨c, hc⟩ := he; rw [Nat.zero_mul] at hc; rw [hc] at hd; exact absurd hd (by decide)
        | succ e => exact Nat.succ_pos e
      rw [dvd_mod he0 he] at h3
      exact absurd h3 (by decide)

/-- reduce an integer modulo d = e + 1 and transfer divisibility of s² + D. -/
theorem reduce (e : Nat) (s D : Int) (h : IDv ((e + 1 : Nat) : Int) (s * s + D)) :
    ∃ r : Nat, r ≤ e ∧ IDv ((e + 1 : Nat) : Int) ((r : Int) * (r : Int) + D) := by
  obtain ⟨r, t, hr, hst⟩ := divZ e s
  refine ⟨r, hr, ?_⟩
  obtain ⟨c, hc⟩ := h
  refine ⟨c - (2 * (r : Int) * t + ((e + 1 : Nat) : Int) * (t * t)), ?_⟩
  have e1 : (r : Int) * (r : Int) + D = (s * s + D) - ((e + 1 : Nat) : Int) * (2 * (r : Int) * t + ((e + 1 : Nat) : Int) * (t * t)) := by
    rw [hst]; lib_int
  rw [e1, hc]; lib_int

/-- **−1 is not a square mod d.** -/
theorem neg_one_of_table (e : Nat) (hT : negT (e + 1) = true) : ¬ ∃ s : Int, IDv ((e + 1 : Nat) : Int) (s * s + 1) := by
  intro ⟨s, hs⟩
  obtain ⟨r, hr, hd⟩ := reduce e s 1 hs
  have hd' : (e + 1) ∣ r * r + 1 := idv_natAbs hd
  have hf := allB_sound _ (e + 1) hT r (Nat.lt_succ_of_le hr)
  rw [dvd_mod (Nat.succ_pos e) hd'] at hf
  exact absurd hf (by decide)

theorem sq_branch (x e r : Nat) (hx : Nat.beq ((x * x) % (e + 1)) r = true) (t z : Int)
    (hzt : z = (r : Int) + ((e + 1 : Nat) : Int) * t) : IDv ((e + 1 : Nat) : Int) ((x : Int) * (x : Int) - z) := by
  have hx' : (x * x) % (e + 1) = r := LibMod.beq_true hx
  rw [LibNatMod.mod_eq_md (Nat.succ_pos e)] at hx'
  have hsp := LibMod.spec (e + 1) (x * x)
  rw [hx'] at hsp
  refine ⟨LibMod.dv (e + 1) (x * x) - t, ?_⟩
  have ex : (x : Int) * (x : Int) = ((e + 1 : Nat) : Int) * (LibMod.dv (e + 1) (x * x) : Int) + (r : Int) := by
    show ((x * x : Nat) : Int) = (((e + 1) * LibMod.dv (e + 1) (x * x) + r : Nat) : Int)
    rw [← hsp]
  rw [ex, hzt]; lib_int

theorem neg_branch (x e r : Nat) (hx : Nat.beq ((x * x + r) % (e + 1)) 0 = true) (t z : Int)
    (hzt : z = (r : Int) + ((e + 1 : Nat) : Int) * t) : IDv ((e + 1 : Nat) : Int) ((x : Int) * (x : Int) + z) := by
  have hx' : (x * x + r) % (e + 1) = 0 := LibMod.beq_true hx
  obtain ⟨c, hc⟩ := mod_dvd (Nat.succ_pos e) hx'
  refine ⟨(c : Int) + t, ?_⟩
  have ex : (x : Int) * (x : Int) + (r : Int) = ((e + 1 : Nat) : Int) * (c : Int) := by
    show ((x * x + r : Nat) : Int) = (((e + 1) * c : Nat) : Int)
    rw [hc]
  have e2 : (x : Int) * (x : Int) + z = ((x : Int) * (x : Int) + (r : Int)) + ((e + 1 : Nat) : Int) * t := by
    rw [hzt]; lib_int
  rw [e2, ex]; lib_int

theorem zero_branch (e r : Nat) (h0 : Nat.beq r 0 = true) (t z : Int)
    (hzt : z = (r : Int) + ((e + 1 : Nat) : Int) * t) : IDv ((e + 1 : Nat) : Int) z := by
  have : r = 0 := LibMod.beq_true h0
  refine ⟨t, ?_⟩
  rw [hzt, this]
  show (0 : Int) + ((e + 1 : Nat) : Int) * t = ((e + 1 : Nat) : Int) * t
  lib_int

/-- **z or −z is a square mod d** (d ∤ z). -/
theorem pm_of_table (e : Nat) (hT : pmT (e + 1) = true) (z : Int) (hz : ¬ IDv ((e + 1 : Nat) : Int) z) :
    (∃ s : Int, IDv ((e + 1 : Nat) : Int) (s * s - z)) ∨ (∃ s : Int, IDv ((e + 1 : Nat) : Int) (s * s + z)) := by
  obtain ⟨r, t, hr, hzt⟩ := divZ e z
  have hf := allB_sound _ (e + 1) hT r (Nat.lt_succ_of_le hr)
  cases or_split hf with
  | inl h12 =>
    cases or_split h12 with
    | inl h0 => exact absurd (zero_branch e r h0 t z hzt) hz
    | inr h1 =>
      obtain ⟨x, _, hx⟩ := anyB_sound _ (e + 1) h1
      exact Or.inl ⟨(x : Int), sq_branch x e r hx t z hzt⟩
  | inr h2 =>
    obtain ⟨x, _, hx⟩ := anyB_sound _ (e + 1) h2
    exact Or.inr ⟨(x : Int), neg_branch x e r hx t z hzt⟩

/-- **Exactly one of z, −z is a square** mod d (d ∤ z), for a d passing the three tables. -/
theorem exactly_one (e : Nat) (h1 : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (z : Int) (hz : ¬ IDv ((e + 1 : Nat) : Int) z) :
    ((∃ s : Int, IDv ((e + 1 : Nat) : Int) (s * s - z)) ∨ (∃ s : Int, IDv ((e + 1 : Nat) : Int) (s * s + z))) ∧
    ¬ ((∃ s : Int, IDv ((e + 1 : Nat) : Int) (s * s - z)) ∧ (∃ s : Int, IDv ((e + 1 : Nat) : Int) (s * s + z))) :=
  ⟨pm_of_table e hpm z hz, fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ =>
    not_both (prime_of_table h1 hp) (neg_one_of_table e hn) z hz a b ha hb⟩

end LibSignTable

#print axioms LibSignTable.anyB_sound
#print axioms LibSignTable.allB_sound
#print axioms LibSignTable.tables
#print axioms LibSignTable.prime_of_table
#print axioms LibSignTable.reduce
#print axioms LibSignTable.neg_one_of_table
#print axioms LibSignTable.pm_of_table
#print axioms LibSignTable.exactly_one
#print axioms LibSignTable.zero_branch


#print axioms LibSignTable.or_split
#print axioms LibSignTable.and_split
#print axioms LibSignTable.dvd_mod
#print axioms LibSignTable.mod_dvd
#print axioms LibSignTable.le_of_dvd'
#print axioms LibSignTable.sq_branch
#print axioms LibSignTable.neg_branch
