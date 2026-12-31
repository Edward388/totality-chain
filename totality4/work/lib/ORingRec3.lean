/-
  lib/ORingRec3.lean — T46 shared library: two-sided bounds for three-term recurrences in an ordered commutative ring,
  applied to SU(2)/GL2 characters chi_n(t, d) (lib/SU2Char).
    mp, maj       majorant y_0, y_1, y_(n+2) = A y_(n+1) + B y_n (pair recursion; maj_rec is rfl)
    rec_bnd       x_(n+2) = a x_(n+1) + b x_n, |a| ≤ A, |b| ≤ B, |x_0| ≤ y_0, |x_1| ≤ y_1  ⇒  |x_n| ≤ maj n
    maj_nn        A, B, y_0, y_1 ≥ 0  ⇒  maj n ≥ 0
    chi_bnd       |t| ≤ T, |d| ≤ D  ⇒  |chi_n(t, d)| ≤ maj T D 1 T n
    qchi_bnd      the same over the rationals
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ORingBnd2
import lib.SU2Char
import lib.QBnd

namespace LibORingRec3
open DetChain YMChain LibORingBnd LibORingBnd2 LibRing

section
variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- pair recursion for the majorant. -/
def mp (A B y0 y1 : R) : Nat → R × R
  | 0 => (y0, y1)
  | n + 1 => ((mp A B y0 y1 n).2, K.add (K.mul A (mp A B y0 y1 n).2) (K.mul B (mp A B y0 y1 n).1))

def maj (A B y0 y1 : R) (n : Nat) : R := (mp K A B y0 y1 n).1

theorem maj_zero (A B y0 y1 : R) : maj K A B y0 y1 0 = y0 := rfl
theorem maj_one (A B y0 y1 : R) : maj K A B y0 y1 1 = y1 := rfl
theorem maj_rec (A B y0 y1 : R) (n : Nat) :
    maj K A B y0 y1 (n + 2) = K.add (K.mul A (maj K A B y0 y1 (n + 1))) (K.mul B (maj K A B y0 y1 n)) := rfl

theorem rec_bnd2 (A B y0 y1 : R) (a b : R) (x : Nat → R) (ha : Bnd K O A a) (hb : Bnd K O B b)
    (h0 : Bnd K O y0 (x 0)) (h1 : Bnd K O y1 (x 1))
    (hx : ∀ n, x (n + 2) = K.add (K.mul a (x (n + 1))) (K.mul b (x n))) :
    ∀ n, And (Bnd K O (maj K A B y0 y1 n) (x n)) (Bnd K O (maj K A B y0 y1 (n + 1)) (x (n + 1)))
  | 0 => ⟨h0, h1⟩
  | n + 1 => by
    have ih := rec_bnd2 A B y0 y1 a b x ha hb h0 h1 hx n
    refine ⟨ih.2, ?_⟩
    show Bnd K O (maj K A B y0 y1 (n + 2)) (x (n + 2))
    rw [maj_rec, hx]
    exact bnd_add K O (bnd_mul K O ha ih.2) (bnd_mul K O hb ih.1)

/-- **Bounds for three-term recurrences.** -/
theorem rec_bnd (A B y0 y1 : R) (a b : R) (x : Nat → R) (ha : Bnd K O A a) (hb : Bnd K O B b)
    (h0 : Bnd K O y0 (x 0)) (h1 : Bnd K O y1 (x 1))
    (hx : ∀ n, x (n + 2) = K.add (K.mul a (x (n + 1))) (K.mul b (x n))) (n : Nat) :
    Bnd K O (maj K A B y0 y1 n) (x n) :=
  (rec_bnd2 K O A B y0 y1 a b x ha hb h0 h1 hx n).1

theorem maj_nn2 (A B y0 y1 : R) (hA : O.le K.zero A) (hB : O.le K.zero B) (h0 : O.le K.zero y0) (h1 : O.le K.zero y1) :
    ∀ n, And (O.le K.zero (maj K A B y0 y1 n)) (O.le K.zero (maj K A B y0 y1 (n + 1)))
  | 0 => ⟨h0, h1⟩
  | n + 1 => by
    have ih := maj_nn2 A B y0 y1 hA hB h0 h1 n
    refine ⟨ih.2, ?_⟩
    show O.le K.zero (maj K A B y0 y1 (n + 2))
    rw [maj_rec]
    have z : K.add K.zero K.zero = K.zero := by lib_ring
    exact le_congr K O z rfl (O.add_le_add _ _ _ _ (O.mul_nonneg _ _ hA ih.2) (O.mul_nonneg _ _ hB ih.1))

theorem maj_nn (A B y0 y1 : R) (hA : O.le K.zero A) (hB : O.le K.zero B) (h0 : O.le K.zero y0) (h1 : O.le K.zero y1)
    (n : Nat) : O.le K.zero (maj K A B y0 y1 n) :=
  (maj_nn2 K O A B y0 y1 hA hB h0 h1 n).1

/-- **Size of SU(2)/GL2 characters.** -/
theorem chi_bnd (T D t d : R) (ht : Bnd K O T t) (hd : Bnd K O D d) (h01 : O.le K.zero K.one) (n : Nat) :
    Bnd K O (maj K T D K.one T n) (LibSU2Char.chi K t d n) :=
  rec_bnd K O T D K.one T t (K.neg d) (LibSU2Char.chi K t d) ht (bnd_neg K O hd) (bnd_one K O h01)
    (by have e : LibSU2Char.chi K t d 1 = t := by
          show K.add (K.mul t K.one) (K.neg (K.mul d K.zero)) = t; lib_ring
        rw [e]; exact ht)
    (fun m => by rw [LibSU2Char.chi_rec]; generalize LibSU2Char.chi K t d (m + 1) = u; generalize LibSU2Char.chi K t d m = v; lib_ring) n
end

open LibRat LibRatORing in
theorem qchi_bnd (T D t d : Q) (ht : Bnd ratR ratO T t) (hd : Bnd ratR ratO D d) (n : Nat) :
    Bnd ratR ratO (maj ratR T D ratR.one T n) (LibSU2Char.chi ratR t d n) :=
  chi_bnd ratR ratO T D t d ht hd LibQBnd.q01 n

end LibORingRec3

#print axioms LibORingRec3.maj_rec
#print axioms LibORingRec3.rec_bnd2
#print axioms LibORingRec3.rec_bnd
#print axioms LibORingRec3.maj_nn2
#print axioms LibORingRec3.maj_nn
#print axioms LibORingRec3.chi_bnd
#print axioms LibORingRec3.qchi_bnd

#print axioms LibORingRec3.maj_zero
#print axioms LibORingRec3.maj_one
