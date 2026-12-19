/-
  lib/acc/AccModAmp.lean — T46 shared library, ACC0 groundwork (P vs NP step 3, Beigel–Tarui): the amplifying
  polynomial amp y = 3 y^2 − 2 y^3 over the integers keeps residues 0 and 1 while squaring the modulus.
    amp_zero    y = t M        →  amp y = (3 t^2 − 2 t^3 M) M^2
    amp_one     y = 1 + t M    →  amp y = 1 + (−3 t^2 − 2 t^3 M) M^2
    ampN j      j-fold iterate of amp (degree 3^j)
    sqN M j     M^(2^j) by repeated squaring
    ampN_zero   y = t M  →  ∃ t', ampN j y = t' · sqN M j
    ampN_one    y = 1 + t M  →  ∃ t', ampN j y = 1 + t' · sqN M j
    ampN_bool   on 0 and 1 the iterate is the identity
  The witnesses are explicit integers, so no divisibility library is used.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.IntRing

namespace LibAccModAmp
open LibInt

/-- the amplifying polynomial 3 y^2 − 2 y^3. -/
def amp (y : Int) : Int := 3 * (y * y) - 2 * (y * y * y)

/-- the j-fold iterate of amp. -/
def ampN : Nat → Int → Int
  | 0, y => y
  | j + 1, y => amp (ampN j y)

/-- M^(2^j) by repeated squaring. -/
def sqN (M : Int) : Nat → Int
  | 0 => M
  | j + 1 => sqN M j * sqN M j

theorem amp_zero (t M : Int) : amp (t * M) = (3 * (t * t) - 2 * (t * t * t) * M) * (M * M) := by
  unfold amp; lib_int

theorem amp_one (t M : Int) :
    amp (1 + t * M) = 1 + (-3 * (t * t) - 2 * (t * t * t) * M) * (M * M) := by
  unfold amp; lib_int

theorem amp_at_zero : amp 0 = 0 := rfl
theorem amp_at_one : amp 1 = 1 := rfl

theorem ampN_zero (M : Int) : ∀ (j : Nat) (y t : Int), y = t * M → ∃ t' : Int, ampN j y = t' * sqN M j
  | 0, _, t, h => ⟨t, h⟩
  | j + 1, y, t, h =>
    match ampN_zero M j y t h with
    | ⟨u, hu⟩ => ⟨3 * (u * u) - 2 * (u * u * u) * sqN M j, by
        show amp (ampN j y) = _
        rw [hu]; exact amp_zero u (sqN M j)⟩

theorem ampN_one (M : Int) : ∀ (j : Nat) (y t : Int), y = 1 + t * M → ∃ t' : Int, ampN j y = 1 + t' * sqN M j
  | 0, _, t, h => ⟨t, h⟩
  | j + 1, y, t, h =>
    match ampN_one M j y t h with
    | ⟨u, hu⟩ => ⟨-3 * (u * u) - 2 * (u * u * u) * sqN M j, by
        show amp (ampN j y) = _
        rw [hu]; exact amp_one u (sqN M j)⟩

theorem ampN_bool : ∀ (j : Nat) (b : Bool), ampN j (if b then 1 else 0) = (if b then 1 else 0)
  | 0, _ => rfl
  | j + 1, true => by show amp (ampN j 1) = 1; rw [show (1 : Int) = (if true then 1 else 0) from rfl, ampN_bool j true]; rfl
  | j + 1, false => by show amp (ampN j 0) = 0; rw [show (0 : Int) = (if false then 1 else 0) from rfl, ampN_bool j false]; rfl

/-- sqN M j = M · M^(2^j − 1): every sqN is a multiple of M. -/
theorem sqN_mul (M : Int) : ∀ j, ∃ c : Int, sqN M j = c * M
  | 0 => ⟨1, by show M = 1 * M; lib_int⟩
  | j + 1 => match sqN_mul M j with
    | ⟨c, hc⟩ => ⟨c * sqN M j, by show sqN M j * sqN M j = _; rw [hc]; lib_int⟩

end LibAccModAmp

#print axioms LibAccModAmp.amp
#print axioms LibAccModAmp.ampN
#print axioms LibAccModAmp.sqN
#print axioms LibAccModAmp.amp_zero
#print axioms LibAccModAmp.amp_one
#print axioms LibAccModAmp.amp_at_zero
#print axioms LibAccModAmp.amp_at_one
#print axioms LibAccModAmp.ampN_zero
#print axioms LibAccModAmp.ampN_one
#print axioms LibAccModAmp.ampN_bool
#print axioms LibAccModAmp.sqN_mul
