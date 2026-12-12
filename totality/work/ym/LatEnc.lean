/-
  ym/LatEnc — T27, cycle 57 (general R×T certificates, step 2): the mixed-radix encoding of a hypercubic box is injective.
    encV n v        x₀ + n(x₁ + n(x₂ + …)) for a coordinate list v
    encL n d v μ    μ + d · encV n v, the index of the link (v, μ)
    digit_inj       x, x' < n, x + n a = x' + n a' ⇒ x = x' ∧ a = a'
    encV_inj        coordinate lists of equal length with entries < n are determined by encV
    encL_inj        links are determined by their index
  (no division: comparison of n·a with n·a' instead of div/mod, which pull propext)
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.SparseDot

namespace LatEnc

def encV (n : Nat) : List Nat → Nat
  | [] => 0
  | x :: v => x + n * encV n v

def encL (n d : Nat) (v : List Nat) (μ : Nat) : Nat := μ + d * encV n v

def allLt (n : Nat) : List Nat → Prop
  | [] => True
  | x :: v => x + 1 ≤ n ∧ allLt n v

theorem cancel_r (a b c : Nat) (h : a + c = b + c) : a = b :=
  Nat.le_antisymm (AnimalSupp.le_cancel a b c (Nat.le_of_eq h)) (AnimalSupp.le_cancel b a c (Nat.le_of_eq h.symm))

theorem lt_dig (n x a a' : Nat) (hx : x + 1 ≤ n) (ha : a + 1 ≤ a') (x' : Nat) : x + n * a + 1 ≤ x' + n * a' := by
  have h1 : n * (a + 1) ≤ n * a' := Nat.mul_le_mul_left n ha
  have h2 : x + n * a + 1 ≤ n * (a + 1) := by
    show x + n * a + 1 ≤ n * a + n
    have := Nat.add_le_add_left hx (n * a)
    rw [show n * a + (x + 1) = x + n * a + 1 by lib_nat] at this
    exact this
  exact Nat.le_trans h2 (Nat.le_trans h1 (Nat.le_add_left _ _))

theorem digit_inj (n x x' a a' : Nat) (hx : x + 1 ≤ n) (hx' : x' + 1 ≤ n) (h : x + n * a = x' + n * a') : x = x' ∧ a = a' := by
  have ha : a = a' := by
    rcases Nat.lt_or_ge a a' with l | g
    · exact absurd (lt_dig n x a a' hx l x') (fun c => Nat.lt_irrefl _ (by rw [h] at c; exact c))
    · rcases Nat.lt_or_eq_of_le g with l | e
      · exact absurd (lt_dig n x' a' a hx' l x) (fun c => Nat.lt_irrefl _ (by rw [← h] at c; exact c))
      · exact e.symm
  refine ⟨?_, ha⟩
  rw [ha] at h
  exact cancel_r x x' (n * a') h

theorem encV_inj (n : Nat) : ∀ (v w : List Nat), v.length = w.length → allLt n v → allLt n w → encV n v = encV n w → v = w
  | [], [], _, _, _, _ => rfl
  | x :: v, y :: w, hl, hv, hw, h => by
    obtain ⟨e1, e2⟩ := digit_inj n x y (encV n v) (encV n w) hv.1 hw.1 h
    rw [e1, encV_inj n v w (Nat.succ.inj hl) hv.2 hw.2 e2]

theorem encL_inj (n d : Nat) (v w : List Nat) (μ ν : Nat) (hl : v.length = w.length) (hv : allLt n v) (hw : allLt n w)
    (hμ : μ + 1 ≤ d) (hν : ν + 1 ≤ d) (h : encL n d v μ = encL n d w ν) : v = w ∧ μ = ν := by
  obtain ⟨e1, e2⟩ := digit_inj d μ ν (encV n v) (encV n w) hμ hν h
  exact ⟨encV_inj n v w hl hv hw e2, e1⟩

end LatEnc

#print axioms LatEnc.encV
#print axioms LatEnc.encL
#print axioms LatEnc.allLt
#print axioms LatEnc.cancel_r
#print axioms LatEnc.lt_dig
#print axioms LatEnc.digit_inj
#print axioms LatEnc.encV_inj
#print axioms LatEnc.encL_inj
