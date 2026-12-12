/-
  lang/Recip1 — T43, cycle 1 (branch R8): reciprocity as a split idempotent, and GL1 over ℚ.

  The pattern of the chain (FTAChain.split_idem, read_inj): placing then reading is the identity,
  reading then placing is idempotent. Read as an adjunction between a Galois side `A` and an
  automorphic side `B`:
    unit_iso      read ∘ place = id                         (the unit is an isomorphism)
    e_idem        e = place ∘ read is idempotent
    image_iff     b is in the image of place  ↔  e b = b     (the counit is an isomorphism on Fix e)
    place_inj     place is injective
  So A ≅ Fix(e): reciprocity is the statement that the automorphic objects are the fixed points.

  GL1 over ℚ, modulus N. Galois side: functions χ on residues (Dirichlet-type, periodic mod N).
  Automorphic side: eigen-systems λ : ℕ → R indexed by primes. place χ = (p ↦ χ (p % N)) is
  "Frobenius at p is p mod N". read λ = (a ↦ λ (w a)) with a prime witness w a ≡ a (mod N).
    gl1_unit      read (place χ) = χ on residues with a witness
    gl1_fix       an eigen-system is fixed by e iff it is p ↦ χ (p % N) for some χ (pointwise)
  Witnesses for N = 5 and N = 8 are checked by evaluation (`rfl` on concrete numbers).

  Lean 4 core only, proofs by hand, no axioms.
-/

namespace Recip1

universe u

section Split
variable {A B : Type u} (place : A → B) (read : B → A)

def e (b : B) : B := place (read b)

theorem unit_iso (h : ∀ a, read (place a) = a) (a : A) : read (place a) = a := h a

theorem e_idem (h : ∀ a, read (place a) = a) (b : B) : e place read (e place read b) = e place read b :=
  congrArg place (h (read b))

theorem image_iff (h : ∀ a, read (place a) = a) (b : B) : (∃ a, place a = b) ↔ e place read b = b :=
  ⟨fun ⟨a, ha⟩ => by
      show place (read b) = b
      rw [← ha, h a],
   fun hb => ⟨read b, hb⟩⟩

theorem place_inj (h : ∀ a, read (place a) = a) {a a' : A} (hp : place a = place a') : a = a' :=
  Eq.trans (h a).symm (Eq.trans (congrArg read hp) (h a'))

end Split

/-! ## GL1 over ℚ -/

section GL1
variable {R : Type u} (N : Nat) (w : Nat → Nat)

/-- Galois side: functions on ℕ that only see the residue mod N. -/
def Periodic (χ : Nat → R) : Prop := ∀ n, χ n = χ (n % N)

/-- Frobenius at p acts through p mod N. -/
def placeF (χ : Nat → R) : Nat → R := fun p => χ (p % N)

/-- Read an eigen-system at the prime witnesses. -/
def readF (lam : Nat → R) : Nat → R := fun a => lam (w (a % N))

theorem mod_mod' (a : Nat) (hw : ∀ b, b < N → w b % N = b) (hN : 0 < N) :
    w (a % N) % N = a % N := hw (a % N) (Nat.mod_lt a hN)

theorem gl1_unit (χ : Nat → R) (hχ : Periodic N χ) (hw : ∀ b, b < N → w b % N = b) (hN : 0 < N)
    (a : Nat) : readF N w (placeF N χ) a = χ a := by
  show χ (w (a % N) % N) = χ a
  rw [mod_mod' N w a hw hN, ← hχ a]

/-- **GL1 reciprocity (finite form).** An eigen-system `λ` is fixed by `e = place ∘ read` iff it is
    `p ↦ χ (p % N)` for a periodic `χ`. -/
theorem gl1_fix (lam : Nat → R) (hw : ∀ b, b < N → w b % N = b) (hN : 0 < N)
    (hmod : ∀ a, a < N → a % N = a) :
    (∃ χ : Nat → R, Periodic N χ ∧ ∀ p, placeF N χ p = lam p) ↔ ∀ p, placeF N (readF N w lam) p = lam p := by
  constructor
  · intro ⟨χ, hχ, hl⟩ p
    rw [← hl p]
    show lam (w ((p % N) % N)) = χ (p % N)
    rw [← hl (w ((p % N) % N))]
    show χ (w ((p % N) % N) % N) = χ (p % N)
    have hpp : (p % N) % N = p % N := hmod (p % N) (Nat.mod_lt p hN)
    rw [hpp, hw (p % N) (Nat.mod_lt p hN)]
  · intro hf
    refine ⟨readF N w lam, fun n => ?_, hf⟩
    show lam (w (n % N)) = lam (w ((n % N) % N))
    rw [hmod (n % N) (Nat.mod_lt n hN)]

end GL1

/-! ## Prime witnesses, checked by evaluation -/

/-- Trial-division primality as a Boolean. -/
def noDivBelow (n : Nat) : Nat → Bool
  | 0 => true
  | 1 => true
  | k + 2 => (n % (k + 2) != 0) && noDivBelow n (k + 1)

def isPrimeB (n : Nat) : Bool := (1 < n) && noDivBelow n (n - 1)

/-- Witnesses mod 5: residues 1, 2, 3, 4 -> primes 11, 2, 3, 19 (residue 0: 5). -/
def w5 : Nat → Nat
  | 0 => 5 | 1 => 11 | 2 => 2 | 3 => 3 | _ => 19

theorem w5_prime : (isPrimeB (w5 1), isPrimeB (w5 2), isPrimeB (w5 3), isPrimeB (w5 4))
    = (true, true, true, true) := rfl

theorem w5_res : (w5 0 % 5, w5 1 % 5, w5 2 % 5, w5 3 % 5, w5 4 % 5) = (0, 1, 2, 3, 4) := rfl

theorem w5_hw : ∀ b, b < 5 → w5 b % 5 = b
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | k + 5, hk => absurd hk (Nat.not_lt_of_le (Nat.le_add_left 5 k))

/-- Witnesses mod 8: odd residues 1, 3, 5, 7 -> primes 17, 3, 5, 7; even residues by 2 and placeholders. -/
def w8 : Nat → Nat
  | 0 => 8 | 1 => 17 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5 | 6 => 6 | _ => 7

theorem w8_prime : (isPrimeB (w8 1), isPrimeB (w8 3), isPrimeB (w8 5), isPrimeB (w8 7))
    = (true, true, true, true) := rfl

theorem w8_hw : ∀ b, b < 8 → w8 b % 8 = b
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl
  | k + 8, hk => absurd hk (Nat.not_lt_of_le (Nat.le_add_left 8 k))

theorem mod5_small : ∀ a, a < 5 → a % 5 = a
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | k + 5, hk => absurd hk (Nat.not_lt_of_le (Nat.le_add_left 5 k))

theorem mod8_small : ∀ a, a < 8 → a % 8 = a
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl
  | k + 8, hk => absurd hk (Nat.not_lt_of_le (Nat.le_add_left 8 k))

/-- GL1 reciprocity mod 5 and mod 8, with the witnesses above. -/
theorem gl1_mod5 {R : Type u} (lam : Nat → R) :
    (∃ χ : Nat → R, Periodic 5 χ ∧ ∀ p, placeF 5 χ p = lam p) ↔ ∀ p, placeF 5 (readF 5 w5 lam) p = lam p :=
  gl1_fix 5 w5 lam w5_hw (Nat.zero_lt_succ 4) mod5_small

theorem gl1_mod8 {R : Type u} (lam : Nat → R) :
    (∃ χ : Nat → R, Periodic 8 χ ∧ ∀ p, placeF 8 χ p = lam p) ↔ ∀ p, placeF 8 (readF 8 w8 lam) p = lam p :=
  gl1_fix 8 w8 lam w8_hw (Nat.zero_lt_succ 7) mod8_small

end Recip1

#print axioms Recip1.unit_iso
#print axioms Recip1.e_idem
#print axioms Recip1.image_iff
#print axioms Recip1.place_inj
#print axioms Recip1.mod_mod'
#print axioms Recip1.gl1_unit
#print axioms Recip1.gl1_fix
#print axioms Recip1.w5_prime
#print axioms Recip1.w5_res
#print axioms Recip1.w5_hw
#print axioms Recip1.w8_prime
#print axioms Recip1.w8_hw
#print axioms Recip1.mod5_small
#print axioms Recip1.mod8_small
#print axioms Recip1.gl1_mod5
#print axioms Recip1.gl1_mod8
