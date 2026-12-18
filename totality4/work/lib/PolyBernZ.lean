/-
  lib/PolyBernZ.lean — T46 shared library: Bernstein certificates with degree elevation. The identity between the
  Bernstein combination and p is checked up to trailing zero coefficients, so the certificate degree n may exceed
  the degree of p (Bernstein coefficients of positive polynomials become nonnegative after enough elevation).
    eqZ, eqZ_ev, zeroL_ev    Boolean equality up to trailing zeros over Q  ⇒  equal values
    bchkLHZ, bernLHZ_sound   certificate on [l, h] of any degree n
    eqZZ, eqZZ_ev2, bchk2Z, bern2Z_sound   the same on rectangles
    BernTreeZ, btchkZ, btchkZ_sound   bisection trees with elevated leaves
    ex_elev        1 − 3x + 3x^2 ≥ 0 on [0, 1]: degree 2 coefficients (1, −1/2, 1) fail, degree 4 (1, 1, 0, 1, 1) pass
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PolyBern2T

namespace LibPolyBernZ
open DetChain YMChain LibORingBnd LibRing LibPolyShift LibPolyShift2 LibPolyArith LibPolyBern LibPolyBernLH LibPolyBern2
open LibRat LibRatORing LibLDLCheck LibPolyCells

/-- c = 0 (both signs). -/
def isZ (c : Q) : Bool := nnQ c && nnQ (ratR.neg c)

theorem isZ_eq (c : Q) (h : isZ c = true) : c = ratR.zero :=
  ratO.le_antisymm _ _ (le_of_sub_nn ratR ratO (le_congr ratR ratO rfl (by lib_ring) (nnQ_sound _ (andr _ _ h))))
    (nnQ_sound _ (andl _ _ h))

def zeroL : List Q → Bool
  | [] => true
  | c :: cs => isZ c && zeroL cs

theorem zeroL_ev (x : Q) : ∀ p, zeroL p = true → ev ratR p x = ratR.zero
  | [], _ => rfl
  | c :: cs, h => by
    show ratR.add c (ratR.mul x (ev ratR cs x)) = ratR.zero
    rw [isZ_eq c (andl _ _ h), zeroL_ev x cs (andr _ _ h)]; lib_ring

/-- equality up to trailing zeros. -/
def eqZ : List Q → List Q → Bool
  | [], q => zeroL q
  | a :: p, [] => zeroL (a :: p)
  | a :: p, b :: q => nnQ (ratR.add a (ratR.neg b)) && nnQ (ratR.add b (ratR.neg a)) && eqZ p q

theorem eqZ_ev (x : Q) : ∀ p q, eqZ p q = true → ev ratR p x = ev ratR q x
  | [], q, h => (zeroL_ev x q h).symm
  | a :: p, [], h => zeroL_ev x (a :: p) h
  | a :: p, b :: q, h => by
    have hab : a = b := ratO.le_antisymm _ _ (le_of_sub_nn ratR ratO (nnQ_sound _ (andr _ _ (andl _ _ h))))
      (le_of_sub_nn ratR ratO (nnQ_sound _ (andl _ _ (andl _ _ h))))
    show ratR.add a (ratR.mul x (ev ratR p x)) = ratR.add b (ratR.mul x (ev ratR q x))
    rw [hab, eqZ_ev x p q (andr _ _ h)]

def bchkLHZ (p b : List Q) (n : Nat) (l h : Q) : Bool := allnn b && eqZ (sumLH ratR l h n b 0) p

/-- **Elevated Bernstein certificate on [l, h].** -/
theorem bernLHZ_sound (p b : List Q) (n : Nat) (l h : Q) (hc : bchkLHZ p b n l h = true) :
    ∀ x, ratO.le l x → ratO.le x h → ratO.le ratR.zero (ev ratR p x) := fun x h0 h1 => by
  rw [← eqZ_ev x _ _ (andr _ _ hc)]
  exact sumLH_nn ratR ratO LibQBnd.q01 h0 h1 n b 0 (allnn_sound b (andl _ _ hc))

def zeroLL : List (List Q) → Bool
  | [] => true
  | c :: cs => zeroL c && zeroLL cs

theorem zeroLL_ev2 (x y : Q) : ∀ P, zeroLL P = true → ev2 ratR P x y = ratR.zero
  | [], _ => rfl
  | c :: cs, h => by
    show ratR.add (ev ratR c y) (ratR.mul x (ev2 ratR cs x y)) = ratR.zero
    rw [zeroL_ev y c (andl _ _ h), zeroLL_ev2 x y cs (andr _ _ h)]; lib_ring

def eqZZ : List (List Q) → List (List Q) → Bool
  | [], q => zeroLL q
  | a :: p, [] => zeroLL (a :: p)
  | a :: p, b :: q => eqZ a b && eqZZ p q

theorem eqZZ_ev2 (x y : Q) : ∀ p q, eqZZ p q = true → ev2 ratR p x y = ev2 ratR q x y
  | [], q, h => (zeroLL_ev2 x y q h).symm
  | a :: p, [], h => zeroLL_ev2 x y (a :: p) h
  | a :: p, b :: q, h => by
    show ratR.add (ev ratR a y) (ratR.mul x (ev2 ratR p x y)) = ratR.add (ev ratR b y) (ratR.mul x (ev2 ratR q x y))
    rw [eqZ_ev y a b (andl _ _ h), eqZZ_ev2 x y p q (andr _ _ h)]

def bchk2Z (p b : List (List Q)) (n m : Nat) (l1 h1 l2 h2 : Q) : Bool :=
  LibPolyShift2.allnn2 b && eqZZ (sum2 ratR l1 h1 l2 h2 n m b 0) p

/-- **Elevated Bernstein certificate on a rectangle.** -/
theorem bern2Z_sound (p b : List (List Q)) (n m : Nat) (l1 h1 l2 h2 : Q) (hc : bchk2Z p b n m l1 h1 l2 h2 = true) :
    ∀ x y, ratO.le l1 x → ratO.le x h1 → ratO.le l2 y → ratO.le y h2 → ratO.le ratR.zero (ev2 ratR p x y) :=
  fun x y hx0 hx1 hy0 hy1 => by
    rw [← eqZZ_ev2 x y _ _ (andr _ _ hc)]
    exact sum2_nn ratR ratO LibQBnd.q01 hx0 hx1 hy0 hy1 n m b 0 (LibPolyShift2.allnn2_sound b (andl _ _ hc))

/-- bisection trees whose leaves carry a degree and coefficients. -/
inductive BernTreeZ where
  | leaf : Nat → List Q → BernTreeZ
  | node : Q → BernTreeZ → BernTreeZ → BernTreeZ

def btchkZ (p : List Q) : BernTreeZ → Q → Q → Bool
  | BernTreeZ.leaf n b, l, h => bchkLHZ p b n l h
  | BernTreeZ.node m L Rt, l, h => btchkZ p L l m && btchkZ p Rt m h

/-- **Tree of elevated Bernstein certificates.** -/
theorem btchkZ_sound (p : List Q) : ∀ t l h, btchkZ p t l h = true →
    ∀ x, ratO.le l x → ratO.le x h → ratO.le ratR.zero (ev ratR p x)
  | BernTreeZ.leaf n b, l, h, hc, x, h0, h1 => bernLHZ_sound p b n l h hc x h0 h1
  | BernTreeZ.node m L Rt, l, h, hc, x, h0, h1 =>
    match ratO.le_total x m with
    | Or.inl hx => btchkZ_sound p L l m (andl _ _ hc) x h0 hx
    | Or.inr hx => btchkZ_sound p Rt m h (andr _ _ hc) x hx h1

/-- **Example: 1 − 3x + 3x^2 ≥ 0 on [0, 1] by degree elevation to 4.** -/
theorem ex_elev : ∀ x, ratO.le ratR.zero x → ratO.le x ratR.one →
    ratO.le ratR.zero (ev ratR [ratR.one, mkQ (-3) 0, mkQ 3 0] x) :=
  bernLHZ_sound _ [ratR.one, ratR.one, ratR.zero, ratR.one, ratR.one] 4 _ _ rfl

/-- the degree 2 test fails on the same polynomial. -/
theorem ex_elev_fail : bchkLHZ [ratR.one, mkQ (-3) 0, mkQ 3 0] [ratR.one, mkQ (-1) 0, ratR.one] 2 ratR.zero ratR.one = false := rfl

end LibPolyBernZ

#print axioms LibPolyBernZ.isZ_eq
#print axioms LibPolyBernZ.zeroL_ev
#print axioms LibPolyBernZ.eqZ_ev
#print axioms LibPolyBernZ.bernLHZ_sound
#print axioms LibPolyBernZ.zeroLL_ev2
#print axioms LibPolyBernZ.eqZZ_ev2
#print axioms LibPolyBernZ.bern2Z_sound
#print axioms LibPolyBernZ.btchkZ_sound
#print axioms LibPolyBernZ.ex_elev
#print axioms LibPolyBernZ.ex_elev_fail
