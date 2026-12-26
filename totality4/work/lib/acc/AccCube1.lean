/-
  lib/acc/AccCube1.lean — T46 shared library, P vs NP cell 5' (round 576, Yu ladder Y2a). Multilinear functions on the
  Boolean cube as the algebra R[x]/(x_i^2 - x_i) on the same nested pairs as AccSqZero: (a, b) = a + x_n b with
  (a, b)(c, d) = (ac, ad + bc + bd) (sq1R: a CRing at every level); evaluation at a point p (ev, a ring map: ev_add,
  ev_mul), and a nonzero element has a point where it does not vanish (nonzero_point, decidable coefficients).
    pair1Ring, sq1R, ev, ev_zero, ev_add, ev_mul, ev_congr, isZ, isZ_zero, nonzero_point
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSqZero
namespace LibAccCube1
set_option autoImplicit false
open DetChain
open LibAccSqZero (Sq)

section Pair
variable {S : Type} (K : CRing S)

/-- The ring S[x]/(x^2 - x) on pairs (a, b) = a + b x. -/
def pair1Ring : CRing (S × S) where
  add := fun p q => (K.add p.1 q.1, K.add p.2 q.2)
  mul := fun p q => (K.mul p.1 q.1, K.add (K.add (K.mul p.1 q.2) (K.mul p.2 q.1)) (K.mul p.2 q.2))
  neg := fun p => (K.neg p.1, K.neg p.2)
  zero := (K.zero, K.zero)
  one := (K.one, K.zero)
  add_assoc := fun p q r => by
    show (K.add (K.add p.1 q.1) r.1, K.add (K.add p.2 q.2) r.2) = (K.add p.1 (K.add q.1 r.1), K.add p.2 (K.add q.2 r.2))
    rw [K.add_assoc, K.add_assoc]
  add_comm := fun p q => by
    show (K.add p.1 q.1, K.add p.2 q.2) = (K.add q.1 p.1, K.add q.2 p.2)
    rw [K.add_comm p.1, K.add_comm p.2]
  zero_add := fun p => by
    show (K.add K.zero p.1, K.add K.zero p.2) = p
    rw [K.zero_add, K.zero_add]
  add_neg := fun p => by
    show (K.add p.1 (K.neg p.1), K.add p.2 (K.neg p.2)) = (K.zero, K.zero)
    rw [K.add_neg, K.add_neg]
  mul_assoc := fun p q r => by
    show (K.mul (K.mul p.1 q.1) r.1,
        K.add (K.add (K.mul (K.mul p.1 q.1) r.2)
          (K.mul (K.add (K.add (K.mul p.1 q.2) (K.mul p.2 q.1)) (K.mul p.2 q.2)) r.1))
          (K.mul (K.add (K.add (K.mul p.1 q.2) (K.mul p.2 q.1)) (K.mul p.2 q.2)) r.2))
      = (K.mul p.1 (K.mul q.1 r.1),
        K.add (K.add (K.mul p.1 (K.add (K.add (K.mul q.1 r.2) (K.mul q.2 r.1)) (K.mul q.2 r.2)))
          (K.mul p.2 (K.mul q.1 r.1)))
          (K.mul p.2 (K.add (K.add (K.mul q.1 r.2) (K.mul q.2 r.1)) (K.mul q.2 r.2))))
    have e1 : K.mul (K.mul p.1 q.1) r.1 = K.mul p.1 (K.mul q.1 r.1) := by lib_ring
    have e2 : K.add (K.add (K.mul (K.mul p.1 q.1) r.2)
          (K.mul (K.add (K.add (K.mul p.1 q.2) (K.mul p.2 q.1)) (K.mul p.2 q.2)) r.1))
          (K.mul (K.add (K.add (K.mul p.1 q.2) (K.mul p.2 q.1)) (K.mul p.2 q.2)) r.2)
        = K.add (K.add (K.mul p.1 (K.add (K.add (K.mul q.1 r.2) (K.mul q.2 r.1)) (K.mul q.2 r.2)))
          (K.mul p.2 (K.mul q.1 r.1)))
          (K.mul p.2 (K.add (K.add (K.mul q.1 r.2) (K.mul q.2 r.1)) (K.mul q.2 r.2))) := by lib_ring
    rw [e1, e2]
  mul_comm := fun p q => by
    show (K.mul p.1 q.1, K.add (K.add (K.mul p.1 q.2) (K.mul p.2 q.1)) (K.mul p.2 q.2))
      = (K.mul q.1 p.1, K.add (K.add (K.mul q.1 p.2) (K.mul q.2 p.1)) (K.mul q.2 p.2))
    have e1 : K.mul p.1 q.1 = K.mul q.1 p.1 := by lib_ring
    have e2 : K.add (K.add (K.mul p.1 q.2) (K.mul p.2 q.1)) (K.mul p.2 q.2)
        = K.add (K.add (K.mul q.1 p.2) (K.mul q.2 p.1)) (K.mul q.2 p.2) := by lib_ring
    rw [e1, e2]
  one_mul := fun p => by
    show (K.mul K.one p.1, K.add (K.add (K.mul K.one p.2) (K.mul K.zero p.1)) (K.mul K.zero p.2)) = p
    have e1 : K.mul K.one p.1 = p.1 := by lib_ring
    have e2 : K.add (K.add (K.mul K.one p.2) (K.mul K.zero p.1)) (K.mul K.zero p.2) = p.2 := by lib_ring
    rw [e1, e2]
  distrib := fun p q r => by
    show (K.mul p.1 (K.add q.1 r.1),
        K.add (K.add (K.mul p.1 (K.add q.2 r.2)) (K.mul p.2 (K.add q.1 r.1))) (K.mul p.2 (K.add q.2 r.2)))
      = (K.add (K.mul p.1 q.1) (K.mul p.1 r.1),
        K.add (K.add (K.add (K.mul p.1 q.2) (K.mul p.2 q.1)) (K.mul p.2 q.2))
          (K.add (K.add (K.mul p.1 r.2) (K.mul p.2 r.1)) (K.mul p.2 r.2)))
    have e1 : K.mul p.1 (K.add q.1 r.1) = K.add (K.mul p.1 q.1) (K.mul p.1 r.1) := by lib_ring
    have e2 : K.add (K.add (K.mul p.1 (K.add q.2 r.2)) (K.mul p.2 (K.add q.1 r.1))) (K.mul p.2 (K.add q.2 r.2))
        = K.add (K.add (K.add (K.mul p.1 q.2) (K.mul p.2 q.1)) (K.mul p.2 q.2))
          (K.add (K.add (K.mul p.1 r.2) (K.mul p.2 r.1)) (K.mul p.2 r.2)) := by lib_ring
    rw [e1, e2]

end Pair

variable {R : Type}

/-- The ring of multilinear functions on the n-cube. -/
def sq1R (K : CRing R) : (n : Nat) → CRing (Sq R n)
  | 0 => K
  | n + 1 => pair1Ring (sq1R K n)

theorem beq_lt : ∀ a b : Nat, a < b → Nat.beq a b = false
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | a + 1, b + 1, h => beq_lt a b (Nat.lt_of_succ_lt_succ h)

/-- Evaluation at a point p of the cube. -/
def ev (K : CRing R) : (n : Nat) → Sq R n → (Nat → Bool) → R
  | 0, c, _ => c
  | n + 1, f, p => K.add (ev K n f.1 p) (cond (p n) (ev K n f.2 p) K.zero)

theorem ev_zero (K : CRing R) : ∀ n p, ev K n (sq1R K n).zero p = K.zero
  | 0, _ => rfl
  | n + 1, p => by
    show K.add (ev K n (sq1R K n).zero p) (cond (p n) (ev K n (sq1R K n).zero p) K.zero) = K.zero
    rw [ev_zero K n p]
    cases p n
    · show K.add K.zero K.zero = K.zero; rw [K.zero_add]
    · show K.add K.zero K.zero = K.zero; rw [K.zero_add]

theorem ev_add (K : CRing R) : ∀ n (f g : Sq R n) p, ev K n ((sq1R K n).add f g) p = K.add (ev K n f p) (ev K n g p)
  | 0, _, _, _ => rfl
  | n + 1, f, g, p => by
    show K.add (ev K n ((sq1R K n).add f.1 g.1) p) (cond (p n) (ev K n ((sq1R K n).add f.2 g.2) p) K.zero)
      = K.add (K.add (ev K n f.1 p) (cond (p n) (ev K n f.2 p) K.zero)) (K.add (ev K n g.1 p) (cond (p n) (ev K n g.2 p) K.zero))
    rw [ev_add K n f.1 g.1 p, ev_add K n f.2 g.2 p]
    cases p n
    · show K.add (K.add (ev K n f.1 p) (ev K n g.1 p)) K.zero = K.add (K.add (ev K n f.1 p) K.zero) (K.add (ev K n g.1 p) K.zero)
      lib_ring
    · show K.add (K.add (ev K n f.1 p) (ev K n g.1 p)) (K.add (ev K n f.2 p) (ev K n g.2 p))
        = K.add (K.add (ev K n f.1 p) (ev K n f.2 p)) (K.add (ev K n g.1 p) (ev K n g.2 p))
      lib_ring

/-- **Evaluation is multiplicative.** -/
theorem ev_mul (K : CRing R) : ∀ n (f g : Sq R n) p, ev K n ((sq1R K n).mul f g) p = K.mul (ev K n f p) (ev K n g p)
  | 0, _, _, _ => rfl
  | n + 1, f, g, p => by
    let A := sq1R K n
    show K.add (ev K n (A.mul f.1 g.1) p)
        (cond (p n) (ev K n (A.add (A.add (A.mul f.1 g.2) (A.mul f.2 g.1)) (A.mul f.2 g.2)) p) K.zero)
      = K.mul (K.add (ev K n f.1 p) (cond (p n) (ev K n f.2 p) K.zero)) (K.add (ev K n g.1 p) (cond (p n) (ev K n g.2 p) K.zero))
    rw [ev_mul K n f.1 g.1 p, ev_add, ev_add, ev_mul K n f.1 g.2 p, ev_mul K n f.2 g.1 p, ev_mul K n f.2 g.2 p]
    cases p n
    · show K.add (K.mul (ev K n f.1 p) (ev K n g.1 p)) K.zero
        = K.mul (K.add (ev K n f.1 p) K.zero) (K.add (ev K n g.1 p) K.zero)
      lib_ring
    · show K.add (K.mul (ev K n f.1 p) (ev K n g.1 p))
          (K.add (K.add (K.mul (ev K n f.1 p) (ev K n g.2 p)) (K.mul (ev K n f.2 p) (ev K n g.1 p))) (K.mul (ev K n f.2 p) (ev K n g.2 p)))
        = K.mul (K.add (ev K n f.1 p) (ev K n f.2 p)) (K.add (ev K n g.1 p) (ev K n g.2 p))
      lib_ring

theorem ev_congr (K : CRing R) : ∀ n (f : Sq R n) (p q : Nat → Bool), (∀ j, j < n → p j = q j) → ev K n f p = ev K n f q
  | 0, _, _, _, _ => rfl
  | n + 1, f, p, q, h => by
    show K.add (ev K n f.1 p) (cond (p n) (ev K n f.2 p) K.zero) = K.add (ev K n f.1 q) (cond (q n) (ev K n f.2 q) K.zero)
    have h' : ∀ j, j < n → p j = q j := fun j hj => h j (Nat.lt_succ_of_lt hj)
    rw [ev_congr K n f.1 p q h', ev_congr K n f.2 p q h', h n (Nat.lt_succ_self n)]

/-- Zero test from a decidable equality on coefficients. -/
def isZ (K : CRing R) (dz : R → Bool) : (n : Nat) → Sq R n → Bool
  | 0, c => dz c
  | n + 1, f => isZ K dz n f.1 && isZ K dz n f.2

theorem isZ_zero (K : CRing R) (dz : R → Bool) (hz : ∀ c, dz c = true → c = K.zero) :
    ∀ n (f : Sq R n), isZ K dz n f = true → f = (sq1R K n).zero
  | 0, c, h => hz c h
  | n + 1, f, h => by
    have h' : (isZ K dz n f.1 && isZ K dz n f.2) = true := h
    have a1 : isZ K dz n f.1 = true := by revert h'; cases isZ K dz n f.1 <;> intro q <;> first | rfl | exact Bool.noConfusion q
    have a2 : isZ K dz n f.2 = true := by rw [a1] at h'; exact h'
    have e1 := isZ_zero K dz hz n f.1 a1
    have e2 := isZ_zero K dz hz n f.2 a2
    show f = ((sq1R K n).zero, (sq1R K n).zero)
    exact Eq.trans (show f = (f.1, f.2) from rfl) (by rw [e1, e2])

/-- **A nonzero multilinear function does not vanish somewhere on the cube.** -/
theorem nonzero_point (K : CRing R) (dz : R → Bool) (hz : ∀ c, dz c = true → c = K.zero)
    (hnz : ∀ c, dz c = false → c ≠ K.zero) :
    ∀ n (f : Sq R n), isZ K dz n f = false → ∃ p : Nat → Bool, ev K n f p ≠ K.zero
  | 0, c, h => ⟨fun _ => false, hnz c h⟩
  | n + 1, f, h => by
    cases a : isZ K dz n f.1
    · obtain ⟨p, hp⟩ := nonzero_point K dz hz hnz n f.1 a
      refine ⟨fun j => cond (Nat.beq j n) false (p j), ?_⟩
      show K.add (ev K n f.1 _) (cond (cond (Nat.beq n n) false (p n)) (ev K n f.2 _) K.zero) ≠ K.zero
      rw [LibAccSqZero.beq_self' n]
      show K.add (ev K n f.1 _) K.zero ≠ K.zero
      have e : ev K n f.1 (fun j => cond (Nat.beq j n) false (p j)) = ev K n f.1 p :=
        ev_congr K n f.1 _ p (fun j hj => by rw [beq_lt j n hj]; rfl)
      rw [e]
      intro q
      apply hp
      rw [← q]; exact (K.add_comm _ _).trans (K.zero_add _) |>.symm
    · have h' : (isZ K dz n f.1 && isZ K dz n f.2) = false := h
      rw [a, Bool.true_and] at h'
      obtain ⟨p, hp⟩ := nonzero_point K dz hz hnz n f.2 h'
      refine ⟨fun j => cond (Nat.beq j n) true (p j), ?_⟩
      show K.add (ev K n f.1 _) (cond (cond (Nat.beq n n) true (p n)) (ev K n f.2 _) K.zero) ≠ K.zero
      rw [LibAccSqZero.beq_self' n, isZ_zero K dz hz n f.1 a, ev_zero]
      show K.add K.zero (ev K n f.2 _) ≠ K.zero
      rw [K.zero_add]
      have e : ev K n f.2 (fun j => cond (Nat.beq j n) true (p j)) = ev K n f.2 p :=
        ev_congr K n f.2 _ p (fun j hj => by rw [beq_lt j n hj]; rfl)
      rw [e]; exact hp

end LibAccCube1

#print axioms LibAccCube1.pair1Ring
#print axioms LibAccCube1.sq1R
#print axioms LibAccCube1.ev
#print axioms LibAccCube1.ev_zero
#print axioms LibAccCube1.ev_add
#print axioms LibAccCube1.ev_mul
#print axioms LibAccCube1.ev_congr
#print axioms LibAccCube1.isZ
#print axioms LibAccCube1.isZ_zero
#print axioms LibAccCube1.nonzero_point
#print axioms LibAccCube1.beq_lt
