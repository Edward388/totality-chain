/-
  lib/acc/AccTopDeg.lean — T46 shared library, P vs NP cell 5' (round 577, Yu ladder Y2b). Degree bounds and
  homogeneous components on the nested-pair algebras: degLe f d (all monomials of degree <= d), proj d f (degree-d part),
  and the top-degree comparison of the cube algebra (x^2 = x) with the square-zero algebra (x^2 = 0):
  top_mul: if deg f <= d and deg g <= e then proj (d+e) (f *_1 g) = proj d f *_0 proj e g.
    degLe, proj, proj_add, proj_zero, degLe_zero, degLe_add, degLe_mono, degLe_mul1, proj_high, top_mul
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccCube1
namespace LibAccTopDeg
set_option autoImplicit false
open DetChain
open LibAccSqZero (Sq sqR pairRing)
open LibAccCube1 (sq1R pair1Ring)

variable {R : Type}

/-- Degree at most d. -/
def degLe (K : CRing R) : (n : Nat) → Sq R n → Nat → Prop
  | 0, _, _ => True
  | n + 1, f, d => degLe K n f.1 d ∧ (match d with
      | 0 => f.2 = (sqR K n).zero
      | d + 1 => degLe K n f.2 d)

/-- Homogeneous component of degree d. -/
def proj (K : CRing R) : (n : Nat) → Nat → Sq R n → Sq R n
  | 0, d, c => cond (Nat.beq d 0) c K.zero
  | n + 1, d, f => (proj K n d f.1, match d with
      | 0 => (sqR K n).zero
      | d + 1 => proj K n d f.2)

theorem proj_zero (K : CRing R) : ∀ n d, proj K n d (sqR K n).zero = (sqR K n).zero
  | 0, d => by show cond (Nat.beq d 0) K.zero K.zero = K.zero; cases Nat.beq d 0 <;> rfl
  | n + 1, 0 => by show (proj K n 0 (sqR K n).zero, (sqR K n).zero) = ((sqR K n).zero, (sqR K n).zero); rw [proj_zero K n 0]
  | n + 1, d + 1 => by
    show (proj K n (d + 1) (sqR K n).zero, proj K n d (sqR K n).zero) = ((sqR K n).zero, (sqR K n).zero)
    rw [proj_zero K n (d + 1), proj_zero K n d]

theorem proj_add (K : CRing R) : ∀ n d (f g : Sq R n), proj K n d ((sqR K n).add f g) = (sqR K n).add (proj K n d f) (proj K n d g)
  | 0, d, f, g => by
    show cond (Nat.beq d 0) (K.add f g) K.zero = K.add (cond (Nat.beq d 0) f K.zero) (cond (Nat.beq d 0) g K.zero)
    cases Nat.beq d 0
    · show K.zero = K.add K.zero K.zero; rw [K.zero_add]
    · rfl
  | n + 1, 0, f, g => by
    show (proj K n 0 ((sqR K n).add f.1 g.1), (sqR K n).zero)
      = ((sqR K n).add (proj K n 0 f.1) (proj K n 0 g.1), (sqR K n).add (sqR K n).zero (sqR K n).zero)
    rw [proj_add K n 0, (sqR K n).zero_add]
  | n + 1, d + 1, f, g => by
    show (proj K n (d + 1) ((sqR K n).add f.1 g.1), proj K n d ((sqR K n).add f.2 g.2))
      = ((sqR K n).add (proj K n (d + 1) f.1) (proj K n (d + 1) g.1), (sqR K n).add (proj K n d f.2) (proj K n d g.2))
    rw [proj_add K n (d + 1), proj_add K n d]

theorem degLe_zero (K : CRing R) : ∀ n d, degLe K n (sqR K n).zero d
  | 0, _ => trivial
  | n + 1, 0 => ⟨degLe_zero K n 0, rfl⟩
  | n + 1, d + 1 => ⟨degLe_zero K n (d + 1), degLe_zero K n d⟩

theorem degLe_mono (K : CRing R) : ∀ n (f : Sq R n) d d', degLe K n f d → d ≤ d' → degLe K n f d'
  | 0, _, _, _, _, _ => trivial
  | n + 1, f, 0, 0, h, _ => h
  | n + 1, f, 0, d' + 1, h, _ => ⟨degLe_mono K n f.1 0 (d' + 1) h.1 (Nat.zero_le _), by
      have e : f.2 = (sqR K n).zero := h.2
      rw [e]; exact degLe_zero K n d'⟩
  | n + 1, _, _ + 1, 0, _, hd => absurd hd (Nat.not_succ_le_zero _)
  | n + 1, f, d + 1, d' + 1, h, hd =>
    ⟨degLe_mono K n f.1 (d + 1) (d' + 1) h.1 hd, degLe_mono K n f.2 d d' h.2 (Nat.le_of_succ_le_succ hd)⟩

theorem degLe_add (K : CRing R) : ∀ n (f g : Sq R n) d, degLe K n f d → degLe K n g d → degLe K n ((sqR K n).add f g) d
  | 0, _, _, _, _, _ => trivial
  | n + 1, f, g, 0, hf, hg => ⟨degLe_add K n f.1 g.1 0 hf.1 hg.1, by
      have e1 : f.2 = (sqR K n).zero := hf.2
      have e2 : g.2 = (sqR K n).zero := hg.2
      show (sqR K n).add f.2 g.2 = (sqR K n).zero
      rw [e1, e2, (sqR K n).zero_add]⟩
  | n + 1, f, g, d + 1, hf, hg => ⟨degLe_add K n f.1 g.1 (d + 1) hf.1 hg.1, degLe_add K n f.2 g.2 d hf.2 hg.2⟩

theorem proj_high (K : CRing R) : ∀ n (f : Sq R n) d s, degLe K n f d → d < s → proj K n s f = (sqR K n).zero
  | 0, f, d, s, _, h => by
    show cond (Nat.beq s 0) f K.zero = K.zero
    cases s with
    | zero => exact absurd h (Nat.not_lt_zero _)
    | succ s => rfl
  | n + 1, _, _, 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, f, 0, s + 1, hf, _ => by
    have e : f.2 = (sqR K n).zero := hf.2
    show (proj K n (s + 1) f.1, proj K n s f.2) = ((sqR K n).zero, (sqR K n).zero)
    rw [proj_high K n f.1 0 (s + 1) hf.1 (Nat.zero_lt_succ s), e, proj_zero]
  | n + 1, f, d + 1, s + 1, hf, h => by
    show (proj K n (s + 1) f.1, proj K n s f.2) = ((sqR K n).zero, (sqR K n).zero)
    rw [proj_high K n f.1 (d + 1) (s + 1) hf.1 h, proj_high K n f.2 d s hf.2 (Nat.lt_of_succ_lt_succ h)]

theorem add_eq (K : CRing R) : ∀ n (f g : Sq R n), (sq1R K n).add f g = (sqR K n).add f g
  | 0, _, _ => rfl
  | n + 1, f, g => by
    show ((sq1R K n).add f.1 g.1, (sq1R K n).add f.2 g.2) = ((sqR K n).add f.1 g.1, (sqR K n).add f.2 g.2)
    rw [add_eq K n f.1 g.1, add_eq K n f.2 g.2]

theorem zero_eq (K : CRing R) : ∀ n, (sq1R K n).zero = (sqR K n).zero
  | 0 => rfl
  | n + 1 => by
    show ((sq1R K n).zero, (sq1R K n).zero) = ((sqR K n).zero, (sqR K n).zero)
    rw [zero_eq K n]

theorem mul1_zero (K : CRing R) (n : Nat) (f : Sq R n) : (sq1R K n).mul f (sqR K n).zero = (sqR K n).zero := by
  rw [← zero_eq]; let A := sq1R K n; show A.mul f A.zero = A.zero; lib_ring

theorem zero_mul1 (K : CRing R) (n : Nat) (f : Sq R n) : (sq1R K n).mul (sqR K n).zero f = (sqR K n).zero := by
  rw [← zero_eq]; let A := sq1R K n; show A.mul A.zero f = A.zero; lib_ring

/-- **Degree of a cube product.** -/
theorem degLe_mul1 (K : CRing R) : ∀ n (f g : Sq R n) d e, degLe K n f d → degLe K n g e →
    degLe K n ((sq1R K n).mul f g) (d + e)
  | 0, _, _, _, _, _, _ => trivial
  | n + 1, f, g, 0, 0, hf, hg => by
    have eb : f.2 = (sqR K n).zero := hf.2
    have eq : g.2 = (sqR K n).zero := hg.2
    refine ⟨degLe_mul1 K n f.1 g.1 0 0 hf.1 hg.1, ?_⟩
    show (sq1R K n).add ((sq1R K n).add ((sq1R K n).mul f.1 g.2) ((sq1R K n).mul f.2 g.1)) ((sq1R K n).mul f.2 g.2) = (sqR K n).zero
    rw [eb, eq, mul1_zero, zero_mul1, zero_mul1, add_eq, add_eq, (sqR K n).zero_add, (sqR K n).zero_add]
  | n + 1, f, g, 0, e + 1, hf, hg => by
    have eb : f.2 = (sqR K n).zero := hf.2
    refine ⟨degLe_mul1 K n f.1 g.1 0 (e + 1) hf.1 hg.1, ?_⟩
    show degLe K n ((sq1R K n).add ((sq1R K n).add ((sq1R K n).mul f.1 g.2) ((sq1R K n).mul f.2 g.1)) ((sq1R K n).mul f.2 g.2)) (0 + e)
    rw [eb, zero_mul1, zero_mul1, add_eq, add_eq]
    exact degLe_add K n _ _ _ (degLe_add K n _ _ _ (degLe_mul1 K n f.1 g.2 0 e hf.1 hg.2) (degLe_zero K n _)) (degLe_zero K n _)
  | n + 1, f, g, d + 1, 0, hf, hg => by
    have eq : g.2 = (sqR K n).zero := hg.2
    refine ⟨degLe_mul1 K n f.1 g.1 (d + 1) 0 hf.1 hg.1, ?_⟩
    show degLe K n ((sq1R K n).add ((sq1R K n).add ((sq1R K n).mul f.1 g.2) ((sq1R K n).mul f.2 g.1)) ((sq1R K n).mul f.2 g.2)) (d + 0)
    rw [eq, mul1_zero, mul1_zero, add_eq, add_eq]
    exact degLe_add K n _ _ _ (degLe_add K n _ _ _ (degLe_zero K n _) (degLe_mul1 K n f.2 g.1 d 0 hf.2 hg.1)) (degLe_zero K n _)
  | n + 1, f, g, d + 1, e + 1, hf, hg => by
    refine ⟨degLe_mul1 K n f.1 g.1 (d + 1) (e + 1) hf.1 hg.1, ?_⟩
    show degLe K n ((sq1R K n).add ((sq1R K n).add ((sq1R K n).mul f.1 g.2) ((sq1R K n).mul f.2 g.1)) ((sq1R K n).mul f.2 g.2)) (d + 1 + e)
    rw [add_eq, add_eq]
    have hs : d + (e + 1) = d + 1 + e := (Nat.succ_add d e).symm
    refine degLe_add K n _ _ _ (degLe_add K n _ _ _ (degLe_mul1 K n f.1 g.2 (d + 1) e hf.1 hg.2) ?_) ?_
    · have h2 := degLe_mul1 K n f.2 g.1 d (e + 1) hf.2 hg.1
      rw [hs] at h2; exact h2
    · exact degLe_mono K n _ (d + e) _ (degLe_mul1 K n f.2 g.2 d e hf.2 hg.2)
        (Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self (d + e)) (Nat.le_of_eq (Nat.succ_add d e).symm)))

/-- **Top degree of a cube product is the square-zero product.** -/
theorem top_mul (K : CRing R) : ∀ n (f g : Sq R n) d e, degLe K n f d → degLe K n g e →
    proj K n (d + e) ((sq1R K n).mul f g) = (sqR K n).mul (proj K n d f) (proj K n e g)
  | 0, f, g, 0, 0, _, _ => rfl
  | 0, f, g, 0, e + 1, _, _ => by show K.zero = K.mul f K.zero; lib_ring
  | 0, f, g, d + 1, 0, _, _ => by show K.zero = K.mul K.zero g; lib_ring
  | 0, f, g, d + 1, e + 1, _, _ => by show K.zero = K.mul K.zero K.zero; lib_ring
  | n + 1, f, g, 0, 0, hf, hg => by
    have eb : f.2 = (sqR K n).zero := hf.2
    have eq : g.2 = (sqR K n).zero := hg.2
    show (proj K n 0 ((sq1R K n).mul f.1 g.1), (sqR K n).zero)
      = ((sqR K n).mul (proj K n 0 f.1) (proj K n 0 g.1),
         (sqR K n).add ((sqR K n).mul (proj K n 0 f.1) (sqR K n).zero) ((sqR K n).mul (sqR K n).zero (proj K n 0 g.1)))
    rw [top_mul K n f.1 g.1 0 0 hf.1 hg.1]
    have z : (sqR K n).add ((sqR K n).mul (proj K n 0 f.1) (sqR K n).zero) ((sqR K n).mul (sqR K n).zero (proj K n 0 g.1)) = (sqR K n).zero := by
      let A := sqR K n; show A.add (A.mul (proj K n 0 f.1) A.zero) (A.mul A.zero (proj K n 0 g.1)) = A.zero; lib_ring
    rw [z]
  | n + 1, f, g, 0, e + 1, hf, hg => by
    have eb : f.2 = (sqR K n).zero := hf.2
    show (proj K n (0 + (e + 1)) ((sq1R K n).mul f.1 g.1),
        proj K n (0 + e) ((sq1R K n).add ((sq1R K n).add ((sq1R K n).mul f.1 g.2) ((sq1R K n).mul f.2 g.1)) ((sq1R K n).mul f.2 g.2)))
      = ((sqR K n).mul (proj K n 0 f.1) (proj K n (e + 1) g.1),
         (sqR K n).add ((sqR K n).mul (proj K n 0 f.1) (proj K n e g.2)) ((sqR K n).mul (sqR K n).zero (proj K n (e + 1) g.1)))
    rw [top_mul K n f.1 g.1 0 (e + 1) hf.1 hg.1, eb, zero_mul1, zero_mul1, add_eq, add_eq, proj_add, proj_add, proj_zero,
      top_mul K n f.1 g.2 0 e hf.1 hg.2]
    have z : (sqR K n).add ((sqR K n).add ((sqR K n).mul (proj K n 0 f.1) (proj K n e g.2)) (sqR K n).zero) (sqR K n).zero
        = (sqR K n).add ((sqR K n).mul (proj K n 0 f.1) (proj K n e g.2)) ((sqR K n).mul (sqR K n).zero (proj K n (e + 1) g.1)) := by
      let A := sqR K n
      show A.add (A.add (A.mul (proj K n 0 f.1) (proj K n e g.2)) A.zero) A.zero
        = A.add (A.mul (proj K n 0 f.1) (proj K n e g.2)) (A.mul A.zero (proj K n (e + 1) g.1)); lib_ring
    rw [z]
  | n + 1, f, g, d + 1, 0, hf, hg => by
    have eq : g.2 = (sqR K n).zero := hg.2
    show (proj K n (d + 1 + 0) ((sq1R K n).mul f.1 g.1),
        proj K n (d + 0) ((sq1R K n).add ((sq1R K n).add ((sq1R K n).mul f.1 g.2) ((sq1R K n).mul f.2 g.1)) ((sq1R K n).mul f.2 g.2)))
      = ((sqR K n).mul (proj K n (d + 1) f.1) (proj K n 0 g.1),
         (sqR K n).add ((sqR K n).mul (proj K n (d + 1) f.1) (sqR K n).zero) ((sqR K n).mul (proj K n d f.2) (proj K n 0 g.1)))
    rw [top_mul K n f.1 g.1 (d + 1) 0 hf.1 hg.1, eq, mul1_zero, mul1_zero, add_eq, add_eq, proj_add, proj_add, proj_zero,
      top_mul K n f.2 g.1 d 0 hf.2 hg.1]
    have z : (sqR K n).add ((sqR K n).add (sqR K n).zero ((sqR K n).mul (proj K n d f.2) (proj K n 0 g.1))) (sqR K n).zero
        = (sqR K n).add ((sqR K n).mul (proj K n (d + 1) f.1) (sqR K n).zero) ((sqR K n).mul (proj K n d f.2) (proj K n 0 g.1)) := by
      let A := sqR K n
      show A.add (A.add A.zero (A.mul (proj K n d f.2) (proj K n 0 g.1))) A.zero
        = A.add (A.mul (proj K n (d + 1) f.1) A.zero) (A.mul (proj K n d f.2) (proj K n 0 g.1)); lib_ring
    rw [z]
  | n + 1, f, g, d + 1, e + 1, hf, hg => by
    have hs : d + (e + 1) = d + 1 + e := (Nat.succ_add d e).symm
    show (proj K n (d + 1 + (e + 1)) ((sq1R K n).mul f.1 g.1),
        proj K n (d + 1 + e) ((sq1R K n).add ((sq1R K n).add ((sq1R K n).mul f.1 g.2) ((sq1R K n).mul f.2 g.1)) ((sq1R K n).mul f.2 g.2)))
      = ((sqR K n).mul (proj K n (d + 1) f.1) (proj K n (e + 1) g.1),
         (sqR K n).add ((sqR K n).mul (proj K n (d + 1) f.1) (proj K n e g.2)) ((sqR K n).mul (proj K n d f.2) (proj K n (e + 1) g.1)))
    have t2 := top_mul K n f.2 g.1 d (e + 1) hf.2 hg.1
    rw [hs] at t2
    have hi : proj K n (d + 1 + e) ((sq1R K n).mul f.2 g.2) = (sqR K n).zero :=
      proj_high K n _ (d + e) _ (degLe_mul1 K n f.2 g.2 d e hf.2 hg.2)
        (Nat.lt_of_lt_of_le (Nat.lt_succ_self (d + e)) (Nat.le_of_eq (Nat.succ_add d e).symm))
    rw [top_mul K n f.1 g.1 (d + 1) (e + 1) hf.1 hg.1, add_eq, add_eq, proj_add, proj_add, hi, t2,
      top_mul K n f.1 g.2 (d + 1) e hf.1 hg.2]
    have z : (sqR K n).add ((sqR K n).add ((sqR K n).mul (proj K n (d + 1) f.1) (proj K n e g.2))
          ((sqR K n).mul (proj K n d f.2) (proj K n (e + 1) g.1))) (sqR K n).zero
        = (sqR K n).add ((sqR K n).mul (proj K n (d + 1) f.1) (proj K n e g.2)) ((sqR K n).mul (proj K n d f.2) (proj K n (e + 1) g.1)) := by
      let A := sqR K n
      show A.add (A.add (A.mul (proj K n (d + 1) f.1) (proj K n e g.2)) (A.mul (proj K n d f.2) (proj K n (e + 1) g.1))) A.zero
        = A.add (A.mul (proj K n (d + 1) f.1) (proj K n e g.2)) (A.mul (proj K n d f.2) (proj K n (e + 1) g.1)); lib_ring
    rw [z]

end LibAccTopDeg

#print axioms LibAccTopDeg.degLe
#print axioms LibAccTopDeg.proj
#print axioms LibAccTopDeg.proj_zero
#print axioms LibAccTopDeg.proj_add
#print axioms LibAccTopDeg.degLe_zero
#print axioms LibAccTopDeg.degLe_mono
#print axioms LibAccTopDeg.degLe_add
#print axioms LibAccTopDeg.proj_high
#print axioms LibAccTopDeg.add_eq
#print axioms LibAccTopDeg.zero_eq
#print axioms LibAccTopDeg.mul1_zero
#print axioms LibAccTopDeg.zero_mul1
#print axioms LibAccTopDeg.degLe_mul1
#print axioms LibAccTopDeg.top_mul
