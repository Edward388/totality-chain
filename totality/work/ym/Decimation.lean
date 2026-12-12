/-
  ym/Decimation — T45, cycle 1 (R7): the block map on character coefficients, split into an
  idempotent part and a contracting part.

  Coefficients a : ℕ → R (a 0 is the trivial character, normalised to 1). Decimation of k
  plaquettes (exact in two dimensions, the decimation half of a Migdal–Kadanoff step in four):
      dec k a r = (a r)^k.
  Read/place pattern: hP = "project to the Haar point" (keep a 0, set the rest to 0) is idempotent,
  and decimation commutes with it (dec_proj). On the complement it contracts:
      pw_le_self      0 ≤ x ≤ 1  ⇒  x^(k+1) ≤ x
      pw_contract     0 ≤ x ≤ θ      ⇒  x^(k+1) ≤ θ^k · x
      dec_contract    if 0 ≤ a r ≤ θ ≤ 1 for every r ≠ 0, then dec (k+1) a r ≤ θ^k · a r for r ≠ 0,
                      and the ball {0 ≤ a r ≤ θ} is mapped into itself (dec_ball)
  NUMERIC_T45.txt: in four dimensions the bond-moving half (β ↦ 4β) undoes this on Wilson data
  for β ≥ 2, and the factor tends to 1 as β → ∞; the contraction is not uniform there.

  Lean 4 core only, proofs by hand, no axioms.
-/
import YMChain

namespace Decimation

open YMChain

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def pw (x : R) : Nat → R
  | 0 => K.one
  | k + 1 => K.mul (pw x k) x

def dec (k : Nat) (a : Nat → R) (r : Nat) : R := pw K (a r) k

/-- Projection to the Haar point: keep the trivial coefficient. -/
def hP (a : Nat → R) : Nat → R
  | 0 => a 0
  | _ + 1 => K.zero

theorem hP_idem (a : Nat → R) (r : Nat) : hP K (hP K a) r = hP K a r := by
  cases r with
  | zero => rfl
  | succ r => rfl

theorem pw_one (k : Nat) : pw K K.one k = K.one := by
  induction k with
  | zero => rfl
  | succ k ih => show K.mul (pw K K.one k) K.one = K.one; rw [ih, K.one_mul]

theorem pw_zero_succ (k : Nat) : pw K K.zero (k + 1) = K.zero := by
  show K.mul (pw K K.zero k) K.zero = K.zero
  exact DetChain.mul_zero K _

/-- Decimation commutes with the projection. -/
theorem dec_proj (k : Nat) (a : Nat → R) (r : Nat) :
    dec K (k + 1) (hP K a) r = hP K (dec K (k + 1) a) r := by
  cases r with
  | zero => show pw K (a 0) (k + 1) = pw K (a 0) (k + 1); rfl
  | succ r => exact pw_zero_succ K k

theorem pw_nonneg (x : R) (h0 : O.le K.zero x) (h1z : O.le K.zero K.one) : ∀ k, O.le K.zero (pw K x k)
  | 0 => h1z
  | k + 1 => O.mul_nonneg _ _ (pw_nonneg x h0 h1z k) h0

theorem pw_le_one (x : R) (h0 : O.le K.zero x) (h1 : O.le x K.one) (h1z : O.le K.zero K.one) :
    ∀ k, O.le (pw K x k) K.one
  | 0 => O.le_refl _
  | k + 1 => by
    show O.le (K.mul (pw K x k) x) K.one
    have a1 := O.mul_le_mul_right _ _ x (pw_le_one x h0 h1 h1z k) h0
    rw [K.one_mul] at a1
    exact O.le_trans _ _ _ a1 h1

theorem pw_mono (x y : R) (hx : O.le K.zero x) (hxy : O.le x y) (h1z : O.le K.zero K.one) :
    ∀ k, O.le (pw K x k) (pw K y k)
  | 0 => O.le_refl _
  | k + 1 => by
    show O.le (K.mul (pw K x k) x) (K.mul (pw K y k) y)
    have hy : O.le K.zero y := O.le_trans _ _ _ hx hxy
    have s1 := O.mul_le_mul_right _ _ x (pw_mono x y hx hxy h1z k) hx
    have s2 := O.mul_le_mul_right _ _ (pw K y k) hxy (pw_nonneg K O y hy h1z k)
    rw [K.mul_comm x (pw K y k), K.mul_comm y (pw K y k)] at s2
    exact O.le_trans _ _ _ s1 s2

/-- `x^(k+1) ≤ θ^k x` for `0 ≤ x ≤ θ ≤ 1`. -/
theorem pw_contract (x θ : R) (h0 : O.le K.zero x) (hxθ : O.le x θ)
    (h1z : O.le K.zero K.one) (k : Nat) :
    O.le (pw K x (k + 1)) (K.mul (pw K θ k) x) :=
  O.mul_le_mul_right _ _ x (pw_mono K O x θ h0 hxθ h1z k) h0

theorem pw_le_self (x : R) (h0 : O.le K.zero x) (h1 : O.le x K.one) (h1z : O.le K.zero K.one) (k : Nat) :
    O.le (pw K x (k + 1)) x := by
  have := O.mul_le_mul_right _ _ x (pw_le_one K O x h0 h1 h1z k) h0
  rw [K.one_mul] at this
  exact this

/-- **Contraction off the Haar point.** -/
theorem dec_contract (a : Nat → R) (θ : R) (h1z : O.le K.zero K.one)
    (hb : ∀ r, O.le K.zero (a (r + 1)) ∧ O.le (a (r + 1)) θ) (k r : Nat) :
    O.le (dec K (k + 1) a (r + 1)) (K.mul (pw K θ k) (a (r + 1))) :=
  pw_contract K O _ θ (hb r).1 (hb r).2 h1z k

/-- The ball `0 ≤ a r ≤ θ` (r ≠ 0) is mapped into itself. -/
theorem dec_ball (a : Nat → R) (θ : R) (h1z : O.le K.zero K.one)
    (hb : ∀ r, O.le K.zero (a (r + 1)) ∧ O.le (a (r + 1)) θ) (hθ1 : O.le θ K.one) (k r : Nat) :
    O.le K.zero (dec K (k + 1) a (r + 1)) ∧ O.le (dec K (k + 1) a (r + 1)) θ :=
  ⟨pw_nonneg K O _ (hb r).1 h1z (k + 1),
   O.le_trans _ _ _ (pw_le_self K O _ (hb r).1 (O.le_trans _ _ _ (hb r).2 hθ1) h1z k) (hb r).2⟩

end Decimation

#print axioms Decimation.hP_idem
#print axioms Decimation.pw_one
#print axioms Decimation.pw_zero_succ
#print axioms Decimation.dec_proj
#print axioms Decimation.pw_nonneg
#print axioms Decimation.pw_le_one
#print axioms Decimation.pw_mono
#print axioms Decimation.pw_contract
#print axioms Decimation.pw_le_self
#print axioms Decimation.dec_contract
#print axioms Decimation.dec_ball
