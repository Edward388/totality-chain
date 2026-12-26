/-
  lib/acc/AccOlson3.lean — T46 shared library, P vs NP cell 5' (round 1384, route M11 of zs4_z6). The Davenport bound for
  (Z/3)^B (Olson): among more than 2B vectors of (Z/3)^B some nonempty subfamily sums to zero (olson3). Polynomial method
  on the 0/1 cube over F_3: F = prod_t (1 - L_t^2) has degree <= 2B < n, while G = prod_{j<n} (1 - x_j) (gc, nested pairs)
  has nonzero top part; so F - G is a nonzero multilinear function and does not vanish at some 0/1 point p
  (AccCube1.nonzero_point). At p = 0 both are 1, so p is nonzero; there G = 0, so F(p) /= 0 and every L_t(p) = 0.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccALMSol
namespace LibAccOlson3
set_option autoImplicit false
open DetChain
open LibMod (ZN znR)
open LibAccSqZero (Sq sqR cst)
open LibAccCube1 (sq1R ev ev_zero ev_add ev_mul isZ isZ_zero nonzero_point)
open LibAccTopDeg (degLe proj proj_zero proj_add proj_high zero_eq add_eq degLe_mono)
open LibAccALMTop (lin gFac gFac_deg prod1 prod_top degLe_lin neg_eq proj_neg degLe_neg one_eq)
open LibAccALMSol (ev_one ev_neg ev_cst linEv ev_lin ev_prod1 f3_sq dz3 dz3_t dz3_f sub_zero_eq isZ_zero_self)

variable {R : Type}

/-- prod_{j<n} (1 - x_j), written as nested pairs. -/
def gc (K : CRing R) : (n : Nat) → Sq R n
  | 0 => K.one
  | n + 1 => (gc K n, (sqR K n).neg (gc K n))

/-- some coordinate below n is set. -/
def anyB : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | n + 1, p => anyB n p || p n

theorem ev_gc (K : CRing R) : ∀ n (p : Nat → Bool), ev K n (gc K n) p = cond (anyB n p) K.zero K.one
  | 0, _ => rfl
  | n + 1, p => by
    show K.add (ev K n (gc K n) p) (cond (p n) (ev K n ((sqR K n).neg (gc K n)) p) K.zero) = cond (anyB n p || p n) K.zero K.one
    rw [← neg_eq, ev_neg, ev_gc K n p]
    cases anyB n p <;> cases p n
    · show K.add K.one K.zero = K.one; lib_ring
    · show K.add K.one (K.neg K.one) = K.zero; lib_ring
    · show K.add K.zero K.zero = K.zero; lib_ring
    · show K.add K.zero (K.neg K.zero) = K.zero; lib_ring

theorem degLe_gc (K : CRing R) : ∀ n, degLe K n (gc K n) n
  | 0 => trivial
  | n + 1 => ⟨degLe_mono K n _ n (n + 1) (degLe_gc K n) (Nat.le_succ n), degLe_neg K n _ n (degLe_gc K n)⟩

theorem isZ_neg (K : CRing R) (dz : R → Bool) (hz : ∀ c, dz c = true → c = K.zero) (h0 : dz K.zero = true)
    (n : Nat) (f : Sq R n) (h : isZ K dz n f = false) : isZ K dz n ((sqR K n).neg f) = false := by
  cases e : isZ K dz n ((sqR K n).neg f) with
  | false => rfl
  | true =>
    have z := isZ_zero K dz hz n _ e
    rw [zero_eq] at z
    have hf : f = (sqR K n).zero := by
      have q : f = (sqR K n).neg ((sqR K n).neg f) := by let A := sqR K n; show f = A.neg (A.neg f); lib_ring
      rw [q, z]; let A := sqR K n; show A.neg A.zero = A.zero; lib_ring
    rw [hf, isZ_zero_self K dz h0 n] at h
    exact Bool.noConfusion h

/-- the top part of gc is nonzero. -/
theorem gc_top (K : CRing R) (dz : R → Bool) (hz : ∀ c, dz c = true → c = K.zero) (h0 : dz K.zero = true)
    (h1 : dz K.one = false) : ∀ n, isZ K dz n (proj K n n (gc K n)) = false
  | 0 => by show dz (cond (Nat.beq 0 0) K.one K.zero) = false; exact h1
  | n + 1 => by
    show (isZ K dz n (proj K n (n + 1) (gc K n)) && isZ K dz n (proj K n n ((sqR K n).neg (gc K n)))) = false
    rw [proj_neg, isZ_neg K dz hz h0 n _ (gc_top K dz hz h0 h1 n)]
    cases isZ K dz n (proj K n (n + 1) (gc K n)) <;> rfl

theorem linEv_zero (K : CRing R) (c : Nat → R) (p : Nat → Bool) : ∀ n, anyB n p = false → linEv K c p n = K.zero
  | 0, _ => rfl
  | n + 1, h => by
    have h' : (anyB n p || p n) = false := h
    cases e1 : anyB n p with
    | true => rw [e1] at h'; exact Bool.noConfusion h'
    | false =>
      rw [e1] at h'
      show K.add (linEv K c p n) (cond (p n) (c n) K.zero) = K.zero
      have e2 : p n = false := by revert h'; cases p n <;> intro q <;> first | rfl | exact Bool.noConfusion q
      rw [linEv_zero K c p n e1, e2]; show K.add K.zero K.zero = K.zero; lib_ring

theorem ev_prod_one (K : CRing R) (n : Nat) (G : Nat → Sq R n) (p : Nat → Bool) (h : ∀ j, ev K n (G j) p = K.one) :
    ∀ B, ev K n (prod1 K n G B) p = K.one
  | 0 => ev_one K n p
  | B + 1 => by
    show ev K n ((sq1R K n).mul (prod1 K n G B) (G B)) p = K.one
    rw [ev_mul, ev_prod_one K n G p h B, h B]; lib_ring

theorem one_ne3 : dz3 (znR 2).one = false := rfl

/-- **olson3**: 2B + 1 vectors of (Z/3)^B have a nonempty zero-sum subfamily. -/
theorem olson3 (n B : Nat) (c : Nat → Nat → ZN 2) (hn : 2 * B < n) :
    ∃ p : Nat → Bool, anyB n p = true ∧ ∀ t, t < B → linEv (znR 2) (c t) p n = (znR 2).zero := by
  let K := znR 2
  let G : Nat → Sq (ZN 2) n := fun t => gFac K n (lin K (c t) n) K.zero
  have hG : ∀ t, degLe K n (G t) 2 := fun t => gFac_deg K n _ _ (degLe_lin K (c t) n)
  obtain ⟨hdeg, _⟩ := prod_top K n G hG B
  let F := prod1 K n G B
  let P := (sqR K n).add F ((sqR K n).neg (gc K n))
  have hPF : proj K n n F = (sqR K n).zero := proj_high K n F (2 * B) n hdeg hn
  have hP : proj K n n P = (sqR K n).neg (proj K n n (gc K n)) := by
    show proj K n n ((sqR K n).add F ((sqR K n).neg (gc K n))) = _
    rw [proj_add, hPF, proj_neg]; let A := sqR K n; show A.add A.zero _ = _; lib_ring
  have hz : isZ K dz3 n P = false := by
    cases e : isZ K dz3 n P with
    | false => rfl
    | true =>
      have z := isZ_zero K dz3 dz3_t n _ e
      rw [zero_eq] at z
      have t := gc_top K dz3 dz3_t rfl one_ne3 n
      have t2 := isZ_neg K dz3 dz3_t rfl n _ t
      rw [← hP, z, proj_zero, isZ_zero_self K dz3 rfl n] at t2
      exact Bool.noConfusion t2
  obtain ⟨p, hp⟩ := nonzero_point K dz3 dz3_t dz3_f n P hz
  have evP : ev K n P p = K.add (ev K n F p) (K.neg (ev K n (gc K n) p)) := by
    show ev K n ((sqR K n).add F ((sqR K n).neg (gc K n))) p = _
    rw [← add_eq, ← neg_eq, ev_add, ev_neg]
  have eG : ∀ t, ev K n (G t) p = K.add K.one (K.neg (K.mul (K.add (linEv K (c t) p n) (K.neg K.zero))
      (K.add (linEv K (c t) p n) (K.neg K.zero)))) := fun t => by
    show ev K n ((sq1R K n).add (sq1R K n).one ((sq1R K n).neg ((sq1R K n).mul ((sq1R K n).add (lin K (c t) n) (cst K (K.neg K.zero) n))
      ((sq1R K n).add (lin K (c t) n) (cst K (K.neg K.zero) n))))) p = _
    rw [ev_add, ev_one, ev_neg, ev_mul, ev_add, ev_lin, ev_cst]
  cases ea : anyB n p with
  | false =>
    exfalso
    apply hp
    rw [evP, ev_gc, ea]
    have h1 : ∀ t, ev K n (G t) p = K.one := fun t => by
      rw [eG t, linEv_zero K (c t) p n ea]; show K.add K.one (K.neg (K.mul (K.add K.zero (K.neg K.zero)) (K.add K.zero (K.neg K.zero)))) = K.one; lib_ring
    show K.add (ev K n (prod1 K n G B) p) (K.neg K.one) = K.zero
    rw [ev_prod_one K n G p h1 B]; lib_ring
  | true =>
    refine ⟨p, ea, fun t ht => ?_⟩
    have hF : ev K n F p ≠ K.zero := by
      intro z; apply hp; rw [evP, z, ev_gc, ea]; show K.add K.zero (K.neg K.zero) = K.zero; lib_ring
    have hj := ev_prod1 K n G p B hF t ht
    rw [eG t] at hj
    exact sub_zero_eq K _ _ (f3_sq _ hj)

end LibAccOlson3

#print axioms LibAccOlson3.olson3
#print axioms LibAccOlson3.gc_top
#print axioms LibAccOlson3.ev_gc
#print axioms LibAccOlson3.degLe_gc
#print axioms LibAccOlson3.isZ_neg
#print axioms LibAccOlson3.linEv_zero
#print axioms LibAccOlson3.ev_prod_one
#print axioms LibAccOlson3.one_ne3
