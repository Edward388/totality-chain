/-
  lib/PowerLogConvex.lean — T46 shared library (G1066): log-convexity of power sums.

    qa a k l          Σ x^a x^k   (k = 0, 1, 2; = Σ x^{a+k}, qa_eq)
    lc_id             (Σx^a)(Σx^{a+2}) − (Σx^{a+1})² = Σ_{i<j} x_i^a x_j^a (x_i − x_j)²
    p_logconvex       all x ≥ 0 ⇒ (Σ x^{a+1})² ≤ (Σ x^a)(Σ x^{a+2})        (every a)
  Ordered commutative ring (YMChain.ORing). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ChebPow
import lib.ORingSOS

namespace LibPowerLogConvex
open DetChain LibRing LibCS LibGron YMChain LibPascalLC LibChebPow

variable {R : Type} (K : CRing R)

def q0 (a : Nat) : List R → R
  | [] => K.zero
  | x :: l => K.add (pw K x a) (q0 a l)
def q1 (a : Nat) : List R → R
  | [] => K.zero
  | x :: l => K.add (K.mul (pw K x a) x) (q1 a l)
def q2' (a : Nat) : List R → R
  | [] => K.zero
  | x :: l => K.add (K.mul (pw K x a) (K.mul x x)) (q2' a l)

def li (a : Nat) (x : R) : List R → R
  | [] => K.zero
  | y :: l => K.add (K.mul (K.mul (pw K x a) (pw K y a)) (K.mul (sub K x y) (sub K x y))) (li a x l)
def ld (a : Nat) : List R → R
  | [] => K.zero
  | x :: l => K.add (li K a x l) (ld a l)

theorem li_eq (a : Nat) (x : R) : ∀ l : List R, li K a x l
    = K.add (K.add (K.mul (K.mul (pw K x a) (K.mul x x)) (q0 K a l)) (K.neg (K.mul (K.mul (castN K 2) (K.mul (pw K x a) x)) (q1 K a l))))
        (K.mul (pw K x a) (q2' K a l))
  | [] => by
    show K.zero = K.add (K.add (K.mul (K.mul (pw K x a) (K.mul x x)) K.zero) (K.neg (K.mul (K.mul (castN K 2) (K.mul (pw K x a) x)) K.zero)))
        (K.mul (pw K x a) K.zero)
    lib_ring
  | y :: l => by
    show K.add (K.mul (K.mul (pw K x a) (pw K y a)) (K.mul (sub K x y) (sub K x y))) (li K a x l)
      = K.add (K.add (K.mul (K.mul (pw K x a) (K.mul x x)) (K.add (pw K y a) (q0 K a l)))
          (K.neg (K.mul (K.mul (castN K 2) (K.mul (pw K x a) x)) (K.add (K.mul (pw K y a) y) (q1 K a l)))))
        (K.mul (pw K x a) (K.add (K.mul (pw K y a) (K.mul y y)) (q2' K a l)))
    rw [li_eq a x l]; lib_ring

theorem lc_id (a : Nat) : ∀ l : List R,
    K.add (K.mul (q0 K a l) (q2' K a l)) (K.neg (K.mul (q1 K a l) (q1 K a l))) = ld K a l
  | [] => by show K.add (K.mul K.zero K.zero) (K.neg (K.mul K.zero K.zero)) = K.zero; lib_ring
  | x :: l => by
    show K.add (K.mul (K.add (pw K x a) (q0 K a l)) (K.add (K.mul (pw K x a) (K.mul x x)) (q2' K a l)))
        (K.neg (K.mul (K.add (K.mul (pw K x a) x) (q1 K a l)) (K.add (K.mul (pw K x a) x) (q1 K a l))))
      = K.add (li K a x l) (ld K a l)
    rw [← lc_id a l, li_eq]; lib_ring

theorem q0_eq (a : Nat) : ∀ l : List R, q0 K a l = ps K a l
  | [] => rfl
  | x :: l => by show K.add (pw K x a) (q0 K a l) = K.add (pw K x a) (ps K a l); rw [q0_eq a l]
theorem q1_eq (a : Nat) : ∀ l : List R, q1 K a l = ps K (a + 1) l
  | [] => rfl
  | x :: l => by show K.add (K.mul (pw K x a) x) (q1 K a l) = K.add (K.mul (pw K x a) x) (ps K (a + 1) l); rw [q1_eq a l]
theorem q2_eq (a : Nat) : ∀ l : List R, q2' K a l = ps K (a + 2) l
  | [] => rfl
  | x :: l => by
    show K.add (K.mul (pw K x a) (K.mul x x)) (q2' K a l) = K.add (K.mul (K.mul (pw K x a) x) x) (ps K (a + 2) l)
    rw [q2_eq a l]; lib_ring

variable (O : ORing K)

theorem li_nonneg (a : Nat) (x : R) (hx : O.le K.zero x) : ∀ l : List R, (∀ y, y ∈ l → O.le K.zero y) → O.le K.zero (li K a x l)
  | [], _ => O.le_refl _
  | y :: l, h => nn_add0 K O (O.mul_nonneg _ _ (O.mul_nonneg _ _ (pw_nonneg K O x hx a) (pw_nonneg K O y (h y (List.Mem.head _)) a))
        (by lib_o_sos K O [sub K x y] [] : O.le K.zero (K.mul (sub K x y) (sub K x y))))
      (li_nonneg a x hx l (fun z hz => h z (List.Mem.tail _ hz)))

theorem ld_nonneg (a : Nat) : ∀ l : List R, (∀ y, y ∈ l → O.le K.zero y) → O.le K.zero (ld K a l)
  | [], _ => O.le_refl _
  | x :: l, h => nn_add0 K O (li_nonneg K O a x (h x (List.Mem.head _)) l (fun z hz => h z (List.Mem.tail _ hz)))
      (ld_nonneg a l (fun z hz => h z (List.Mem.tail _ hz)))

/-- **Power sums are log-convex**: (Σx^{a+1})² ≤ (Σx^a)(Σx^{a+2}) for nonnegative entries. -/
theorem p_logconvex (a : Nat) (l : List R) (h : ∀ y, y ∈ l → O.le K.zero y) :
    O.le (K.mul (ps K (a + 1) l) (ps K (a + 1) l)) (K.mul (ps K a l) (ps K (a + 2) l)) := by
  have hd := ld_nonneg K O a l h
  rw [← lc_id, q0_eq, q1_eq, q2_eq] at hd
  exact congr_le K O (by lib_ring) (by lib_ring) (O.add_le_add _ _ _ _ hd (O.le_refl (K.mul (ps K (a + 1) l) (ps K (a + 1) l))))

end LibPowerLogConvex

#print axioms LibPowerLogConvex.lc_id
#print axioms LibPowerLogConvex.p_logconvex

#print axioms LibPowerLogConvex.li_eq
#print axioms LibPowerLogConvex.q0_eq
#print axioms LibPowerLogConvex.q1_eq
#print axioms LibPowerLogConvex.q2_eq
#print axioms LibPowerLogConvex.li_nonneg
#print axioms LibPowerLogConvex.ld_nonneg
