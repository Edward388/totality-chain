/-
  lib/acc/AccALMSol.lean — T46 shared library, P vs NP cell 5' (round 579, Yu ladder Y2d). The cube Nullstellensatz step
  over F_3 (ZN 2): if the square-zero product prod_{j<B} (-(L_j L_j)) of the linear forms L_j = sum_i c_{j,i} x_i is
  nonzero, then for every target b there is a 0/1 point p with sum_{i<n, p i} c_{j,i} = b_j for all j < B (alm_f3).
    ev_one, ev_neg, ev_cst, linEv, ev_lin, prod0_congr, isZ_zero_self, ev_prod1, f3_sq, sub_zero_eq, alm_f3
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccALMTop
import lib.ZpField
namespace LibAccALMSol
set_option autoImplicit false
open DetChain
open LibAccSqZero (Sq sqR cst)
open LibAccCube1 (sq1R ev ev_zero ev_add ev_mul isZ isZ_zero nonzero_point)
open LibAccTopDeg (degLe proj proj_zero zero_eq)
open LibAccALMTop (lin gFac gFac_deg gFac_top prod1 prod0 prod_top degLe_lin proj1_lin)

variable {R : Type}

theorem ev_one (K : CRing R) : ∀ n p, ev K n (sq1R K n).one p = K.one
  | 0, _ => rfl
  | n + 1, p => by
    show K.add (ev K n (sq1R K n).one p) (cond (p n) (ev K n (sq1R K n).zero p) K.zero) = K.one
    rw [ev_one K n p, ev_zero]
    cases p n
    · show K.add K.one K.zero = K.one; lib_ring
    · show K.add K.one K.zero = K.one; lib_ring

theorem neg_unique (K : CRing R) (a x : R) (h : K.add a x = K.zero) : x = K.neg a := by
  have e : x = K.add (K.add a x) (K.neg a) := by lib_ring
  rw [h] at e; exact e.trans (K.zero_add _)

theorem ev_neg (K : CRing R) (n : Nat) (f : Sq R n) (p : Nat → Bool) :
    ev K n ((sq1R K n).neg f) p = K.neg (ev K n f p) := by
  apply neg_unique
  rw [← ev_add, (sq1R K n).add_neg, ev_zero]

theorem ev_cst (K : CRing R) (c : R) : ∀ n p, ev K n (cst K c n) p = c
  | 0, _ => rfl
  | n + 1, p => by
    show K.add (ev K n (cst K c n) p) (cond (p n) (ev K n (sqR K n).zero p) K.zero) = c
    rw [ev_cst K c n p, ← zero_eq, ev_zero]
    cases p n
    · show K.add c K.zero = c; lib_ring
    · show K.add c K.zero = c; lib_ring

/-- The value of sum_i c_i x_i at a 0/1 point: the sum of c_i over i < n with p i. -/
def linEv (K : CRing R) (c : Nat → R) (p : Nat → Bool) : Nat → R
  | 0 => K.zero
  | n + 1 => K.add (linEv K c p n) (cond (p n) (c n) K.zero)

theorem ev_lin (K : CRing R) (c : Nat → R) : ∀ n p, ev K n (lin K c n) p = linEv K c p n
  | 0, _ => rfl
  | n + 1, p => by
    show K.add (ev K n (lin K c n) p) (cond (p n) (ev K n (cst K (c n) n) p) K.zero) = K.add (linEv K c p n) (cond (p n) (c n) K.zero)
    rw [ev_lin K c n p, ev_cst]

theorem prod0_congr (K : CRing R) (n : Nat) (F G : Nat → Sq R n) (h : ∀ j, F j = G j) :
    ∀ B, prod0 K n F B = prod0 K n G B
  | 0 => rfl
  | B + 1 => by
    show (sqR K n).mul (prod0 K n F B) (F B) = (sqR K n).mul (prod0 K n G B) (G B)
    rw [prod0_congr K n F G h B, h B]

theorem isZ_zero_self (K : CRing R) (dz : R → Bool) (h0 : dz K.zero = true) : ∀ n, isZ K dz n (sqR K n).zero = true
  | 0 => h0
  | n + 1 => by
    show (isZ K dz n (sqR K n).zero && isZ K dz n (sqR K n).zero) = true
    rw [isZ_zero_self K dz h0 n]; rfl

/-- If a product is nonzero at p, so is every factor. -/
theorem ev_prod1 (K : CRing R) (n : Nat) (G : Nat → Sq R n) (p : Nat → Bool) :
    ∀ B, ev K n (prod1 K n G B) p ≠ K.zero → ∀ j, j < B → ev K n (G j) p ≠ K.zero
  | 0, _, j, hj => absurd hj (Nat.not_lt_zero j)
  | B + 1, h, j, hj => by
    have e : ev K n (prod1 K n G (B + 1)) p = K.mul (ev K n (prod1 K n G B) p) (ev K n (G B) p) := ev_mul K n _ _ p
    rw [e] at h
    match Nat.le.dest (Nat.le_of_lt_succ hj) with
    | ⟨0, hk⟩ =>
      have hk' : j = B := hk
      rw [hk']
      intro z; apply h; rw [z]; lib_ring
    | ⟨k + 1, hk⟩ =>
      have hl : j < B := Nat.lt_of_lt_of_le (Nat.lt_succ_self j) (Nat.le.intro (show j + 1 + k = B from by
        rw [← hk]; exact (Nat.succ_add j k).trans rfl))
      refine ev_prod1 K n G p B ?_ j hl
      intro z; apply h; rw [z]; lib_ring

theorem sub_zero_eq (K : CRing R) (a b : R) (h : K.add a (K.neg b) = K.zero) : a = b := by
  have e : a = K.add (K.add a (K.neg b)) b := by lib_ring
  rw [h] at e; exact e.trans (K.zero_add b)

open LibMod (ZN znR)

/-- Over F_3: if 1 - y^2 is nonzero then y = 0. -/
theorem f3_sq (y : ZN 2) (h : (znR 2).add (znR 2).one ((znR 2).neg ((znR 2).mul y y)) ≠ (znR 2).zero) : y = (znR 2).zero := by
  obtain ⟨v, hv⟩ := y
  match v, hv with
  | 0, _ => rfl
  | 1, _ => exact absurd rfl h
  | 2, _ => exact absurd rfl h
  | v + 3, hv => exact absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hv))) (Nat.not_succ_le_zero v)

def dz3 (c : ZN 2) : Bool := Nat.beq c.val 0

theorem dz3_t (c : ZN 2) (h : dz3 c = true) : c = (znR 2).zero := LibZp.eq_zero_of_val 2 (Nat.eq_of_beq_eq_true h)

theorem dz3_f (c : ZN 2) (h : dz3 c = false) : c ≠ (znR 2).zero := fun e => by
  have v : c.val = 0 := LibZp.val_of_eq_zero 2 e
  have q : dz3 c = true := by unfold dz3; rw [v]; rfl
  rw [h] at q; exact Bool.noConfusion q

/-- **Cube Nullstellensatz step over F_3.** If prod_{j<B} (-(L_j L_j)) is nonzero in the square-zero algebra,
    every target b has a 0/1 solution p of sum_{i<n, p i} c_{j,i} = b_j (j < B). -/
theorem alm_f3 (n B : Nat) (c : Nat → Nat → ZN 2) (b : Nat → ZN 2)
    (hnz : isZ (znR 2) dz3 n (prod0 (znR 2) n (fun j => (sqR (znR 2) n).neg ((sqR (znR 2) n).mul (lin (znR 2) (c j) n) (lin (znR 2) (c j) n))) B) = false) :
    ∃ p : Nat → Bool, ∀ j, j < B → linEv (znR 2) (c j) p n = b j := by
  let K := znR 2
  let G : Nat → Sq (ZN 2) n := fun j => gFac K n (lin K (c j) n) (b j)
  have hG : ∀ j, degLe K n (G j) 2 := fun j => gFac_deg K n _ _ (degLe_lin K (c j) n)
  obtain ⟨_, htop⟩ := prod_top K n G hG B
  have hc : ∀ j, proj K n 2 (G j) = (sqR K n).neg ((sqR K n).mul (lin K (c j) n) (lin K (c j) n)) :=
    fun j => gFac_top K n _ _ (degLe_lin K (c j) n) (proj1_lin K (c j) n)
  rw [prod0_congr K n _ _ hc B] at htop
  have hz : isZ K dz3 n (prod1 K n G B) = false := by
    cases e : isZ K dz3 n (prod1 K n G B)
    · rfl
    · have z := isZ_zero K dz3 dz3_t n _ e
      rw [z, zero_eq, proj_zero] at htop
      rw [← htop, isZ_zero_self K dz3 rfl n] at hnz
      exact Bool.noConfusion hnz
  obtain ⟨p, hp⟩ := nonzero_point K dz3 dz3_t dz3_f n _ hz
  refine ⟨p, fun j hj => ?_⟩
  have hj' := ev_prod1 K n G p B hp j hj
  have eG : ev K n (G j) p = K.add K.one (K.neg (K.mul (K.add (linEv K (c j) p n) (K.neg (b j))) (K.add (linEv K (c j) p n) (K.neg (b j))))) := by
    show ev K n ((sq1R K n).add (sq1R K n).one ((sq1R K n).neg ((sq1R K n).mul ((sq1R K n).add (lin K (c j) n) (cst K (K.neg (b j)) n))
      ((sq1R K n).add (lin K (c j) n) (cst K (K.neg (b j)) n))))) p = _
    rw [ev_add, ev_one, ev_neg, ev_mul, ev_add, ev_lin, ev_cst]
  rw [eG] at hj'
  exact sub_zero_eq K _ _ (f3_sq _ hj')

end LibAccALMSol

#print axioms LibAccALMSol.ev_one
#print axioms LibAccALMSol.neg_unique
#print axioms LibAccALMSol.ev_neg
#print axioms LibAccALMSol.ev_cst
#print axioms LibAccALMSol.linEv
#print axioms LibAccALMSol.ev_lin
#print axioms LibAccALMSol.prod0_congr
#print axioms LibAccALMSol.isZ_zero_self
#print axioms LibAccALMSol.ev_prod1
#print axioms LibAccALMSol.sub_zero_eq
#print axioms LibAccALMSol.f3_sq
#print axioms LibAccALMSol.dz3
#print axioms LibAccALMSol.dz3_t
#print axioms LibAccALMSol.dz3_f
#print axioms LibAccALMSol.alm_f3
