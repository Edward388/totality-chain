/-
  lib/acc/AccALMTop.lean — T46 shared library, P vs NP cell 5' (round 578, Yu ladder Y2c). For linear forms L_j and
  constants b_j, the cube function G = prod_j (1 - (L_j - b_j)^2) has degree <= 2B and its degree-2B part is the
  square-zero product prod_j (-(L_j L_j)) (prod_top). Tools: lin (linear form sum_i c_i x_i), degLe_lin, proj1_lin,
  degLe_cst, proj0_cst, one_eq, neg_eq, proj_neg, degLe_neg, gFac (the factor 1 - (L - b)^2), gFac_deg, gFac_top.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccTopDeg
namespace LibAccALMTop
set_option autoImplicit false
open DetChain
open LibAccSqZero (Sq sqR cst)
open LibAccCube1 (sq1R)
open LibAccTopDeg (degLe proj proj_add proj_zero degLe_zero degLe_add degLe_mono degLe_mul1 proj_high top_mul add_eq zero_eq)

variable {R : Type}

/-- The linear form sum_{i<n} c_i x_i. -/
def lin (K : CRing R) (c : Nat → R) : (n : Nat) → Sq R n
  | 0 => K.zero
  | n + 1 => (lin K c n, cst K (c n) n)

theorem degLe_cst (K : CRing R) (c : R) : ∀ n, degLe K n (cst K c n) 0
  | 0 => trivial
  | n + 1 => ⟨degLe_cst K c n, rfl⟩

theorem proj0_cst (K : CRing R) (c : R) : ∀ n, proj K n 0 (cst K c n) = cst K c n
  | 0 => rfl
  | n + 1 => by
    show (proj K n 0 (cst K c n), (sqR K n).zero) = (cst K c n, (sqR K n).zero)
    rw [proj0_cst K c n]

theorem degLe_lin (K : CRing R) (c : Nat → R) : ∀ n, degLe K n (lin K c n) 1
  | 0 => trivial
  | n + 1 => ⟨degLe_lin K c n, degLe_cst K (c n) n⟩

theorem proj1_lin (K : CRing R) (c : Nat → R) : ∀ n, proj K n 1 (lin K c n) = lin K c n
  | 0 => rfl
  | n + 1 => by
    show (proj K n 1 (lin K c n), proj K n 0 (cst K (c n) n)) = (lin K c n, cst K (c n) n)
    rw [proj1_lin K c n, proj0_cst]

theorem one_eq (K : CRing R) : ∀ n, (sq1R K n).one = cst K K.one n
  | 0 => rfl
  | n + 1 => by
    show ((sq1R K n).one, (sq1R K n).zero) = (cst K K.one n, (sqR K n).zero)
    rw [one_eq K n, zero_eq]

theorem one_eq0 (K : CRing R) : ∀ n, (sqR K n).one = cst K K.one n
  | 0 => rfl
  | n + 1 => by
    show ((sqR K n).one, (sqR K n).zero) = (cst K K.one n, (sqR K n).zero)
    rw [one_eq0 K n]

theorem neg_eq (K : CRing R) : ∀ n (f : Sq R n), (sq1R K n).neg f = (sqR K n).neg f
  | 0, _ => rfl
  | n + 1, f => by
    show ((sq1R K n).neg f.1, (sq1R K n).neg f.2) = ((sqR K n).neg f.1, (sqR K n).neg f.2)
    rw [neg_eq K n f.1, neg_eq K n f.2]

theorem degLe_neg (K : CRing R) : ∀ n (f : Sq R n) d, degLe K n f d → degLe K n ((sqR K n).neg f) d
  | 0, _, _, _ => trivial
  | n + 1, f, 0, h => ⟨degLe_neg K n f.1 0 h.1, by
      have e : f.2 = (sqR K n).zero := h.2
      show (sqR K n).neg f.2 = (sqR K n).zero
      rw [e]; let A := sqR K n; show A.neg A.zero = A.zero; lib_ring⟩
  | n + 1, f, d + 1, h => ⟨degLe_neg K n f.1 (d + 1) h.1, degLe_neg K n f.2 d h.2⟩

theorem proj_neg (K : CRing R) : ∀ n d (f : Sq R n), proj K n d ((sqR K n).neg f) = (sqR K n).neg (proj K n d f)
  | 0, d, f => by
    show cond (Nat.beq d 0) (K.neg f) K.zero = K.neg (cond (Nat.beq d 0) f K.zero)
    cases Nat.beq d 0
    · show K.zero = K.neg K.zero; lib_ring
    · rfl
  | n + 1, 0, f => by
    show (proj K n 0 ((sqR K n).neg f.1), (sqR K n).zero) = ((sqR K n).neg (proj K n 0 f.1), (sqR K n).neg (sqR K n).zero)
    rw [proj_neg K n 0 f.1]
    have z : (sqR K n).neg (sqR K n).zero = (sqR K n).zero := by let A := sqR K n; show A.neg A.zero = A.zero; lib_ring
    rw [z]
  | n + 1, d + 1, f => by
    show (proj K n (d + 1) ((sqR K n).neg f.1), proj K n d ((sqR K n).neg f.2))
      = ((sqR K n).neg (proj K n (d + 1) f.1), (sqR K n).neg (proj K n d f.2))
    rw [proj_neg K n (d + 1) f.1, proj_neg K n d f.2]

/-- The cube factor 1 - (L - b)^2. -/
def gFac (K : CRing R) (n : Nat) (L : Sq R n) (b : R) : Sq R n :=
  (sq1R K n).add (sq1R K n).one ((sq1R K n).neg ((sq1R K n).mul ((sq1R K n).add L (cst K (K.neg b) n))
    ((sq1R K n).add L (cst K (K.neg b) n))))

theorem gFac_deg (K : CRing R) (n : Nat) (L : Sq R n) (b : R) (hL : degLe K n L 1) : degLe K n (gFac K n L b) 2 := by
  have hM : degLe K n ((sq1R K n).add L (cst K (K.neg b) n)) 1 := by
    rw [add_eq]; exact degLe_add K n _ _ 1 hL (degLe_mono K n _ 0 1 (degLe_cst K _ n) (Nat.zero_le 1))
  unfold gFac
  rw [add_eq, neg_eq, one_eq]
  exact degLe_add K n _ _ 2 (degLe_mono K n _ 0 2 (degLe_cst K _ n) (Nat.zero_le 2)) (degLe_neg K n _ 2 (degLe_mul1 K n _ _ 1 1 hM hM))

theorem gFac_top (K : CRing R) (n : Nat) (L : Sq R n) (b : R) (hL : degLe K n L 1) (hP : proj K n 1 L = L) :
    proj K n 2 (gFac K n L b) = (sqR K n).neg ((sqR K n).mul L L) := by
  have hM : degLe K n ((sq1R K n).add L (cst K (K.neg b) n)) 1 := by
    rw [add_eq]; exact degLe_add K n _ _ 1 hL (degLe_mono K n _ 0 1 (degLe_cst K _ n) (Nat.zero_le 1))
  have pM : proj K n 1 ((sq1R K n).add L (cst K (K.neg b) n)) = L := by
    rw [add_eq, proj_add, hP, proj_high K n _ 0 1 (degLe_cst K _ n) (Nat.zero_lt_one)]
    let A := sqR K n; show A.add L A.zero = L; lib_ring
  unfold gFac
  rw [add_eq, neg_eq, one_eq, proj_add, proj_neg, proj_high K n _ 0 2 (degLe_cst K _ n) (Nat.zero_lt_succ 1)]
  have t := top_mul K n _ _ 1 1 hM hM
  rw [pM] at t
  show (sqR K n).add (sqR K n).zero ((sqR K n).neg (proj K n (1 + 1) _)) = _
  rw [t, (sqR K n).zero_add]

/-- Product over j < B in the cube algebra. -/
def prod1 (K : CRing R) (n : Nat) (G : Nat → Sq R n) : Nat → Sq R n
  | 0 => (sq1R K n).one
  | B + 1 => (sq1R K n).mul (prod1 K n G B) (G B)

/-- Product over j < B in the square-zero algebra. -/
def prod0 (K : CRing R) (n : Nat) (G : Nat → Sq R n) : Nat → Sq R n
  | 0 => (sqR K n).one
  | B + 1 => (sqR K n).mul (prod0 K n G B) (G B)

/-- **Top part of a product of degree-2 factors.** -/
theorem prod_top (K : CRing R) (n : Nat) (G : Nat → Sq R n) (hG : ∀ j, degLe K n (G j) 2) :
    ∀ B, degLe K n (prod1 K n G B) (2 * B) ∧ proj K n (2 * B) (prod1 K n G B) = prod0 K n (fun j => proj K n 2 (G j)) B
  | 0 => by
    refine ⟨?_, ?_⟩
    · show degLe K n (sq1R K n).one 0
      rw [one_eq]; exact degLe_cst K _ n
    · show proj K n 0 (sq1R K n).one = (sqR K n).one
      rw [one_eq, proj0_cst, one_eq0]
  | B + 1 => by
    obtain ⟨h1, h2⟩ := prod_top K n G hG B
    refine ⟨degLe_mul1 K n _ _ (2 * B) 2 h1 (hG B), ?_⟩
    show proj K n (2 * B + 2) ((sq1R K n).mul (prod1 K n G B) (G B)) = (sqR K n).mul (prod0 K n (fun j => proj K n 2 (G j)) B) (proj K n 2 (G B))
    rw [top_mul K n _ _ (2 * B) 2 h1 (hG B), h2]

end LibAccALMTop

#print axioms LibAccALMTop.lin
#print axioms LibAccALMTop.degLe_cst
#print axioms LibAccALMTop.proj0_cst
#print axioms LibAccALMTop.degLe_lin
#print axioms LibAccALMTop.proj1_lin
#print axioms LibAccALMTop.one_eq
#print axioms LibAccALMTop.one_eq0
#print axioms LibAccALMTop.neg_eq
#print axioms LibAccALMTop.degLe_neg
#print axioms LibAccALMTop.proj_neg
#print axioms LibAccALMTop.gFac
#print axioms LibAccALMTop.gFac_deg
#print axioms LibAccALMTop.gFac_top
#print axioms LibAccALMTop.prod1
#print axioms LibAccALMTop.prod0
#print axioms LibAccALMTop.prod_top
