/-
  T333 piece Mot61. found/Mot61 -- polynomial rings can be iterated, evaluation is a ring map, and
  the resultant of two polynomials in x with coefficients in K[y] is a polynomial in y vanishing
  at the y-coordinate of every common zero (elimination of x, Mot56, with polynomial coefficients).

  polZ: a polynomial is zero iff its trimmed coefficient list is empty, a sound zero test on
  PolT, so PolT (polRing K Z) (polZ K Z) is K[y][x] (and so on). Horner evaluation at b commutes
  with sums, negatives, scalar multiples, products and trimming (ev_add, ev_neg, ev_scal, ev_mul,
  ev_cz, ev_trim), so evaluation at b is a ring map K[y] -> K (evH). With Mot56 elim: if f, g have
  coefficients in F[y] (F a field) and the specialised f(b, x), g(b, x) have a common root a,
  then the resultant Res_x(f, g), an element of F[y], vanishes at b (elim_poly).
    * isZP, polZ, evH; ev_add, ev_neg, ev_scal, ev_mul, ev_cz, ev_trim, ev_one, elim_poly.
  Written with ASCII forms only. CIC dependence: definitional proof irrelevance (through Mot60).
-/
import found.Mot60

namespace Found.Mot61

open DetChain (CRing add_zero' mul_zero zero_mul' right_distrib add_mid4)
open Found.Mot1 (Fld)
open Found.Mot53 (evalU res)
open Found.Mot55 (RHom)
open Found.Mot57 (cz trim)
open Found.Mot58 (addR negR scal mulR)
open Found.Mot60 (ZTest PolT mk pAdd pNeg pMul pZero pOne polRing)

section
variable {R : Type} (K : CRing R) (Z : ZTest K)

def isZP (p : PolT K Z) : Bool := match p.1 with
  | [] => true
  | _ :: _ => false

/-- The zero test on polynomials: iterate polynomial rings. -/
def polZ : ZTest (polRing K Z) where
  isZ := isZP K Z
  sound := fun p hp => by
    cases p with
    | mk l h =>
      cases l with
      | nil => exact Subtype.ext rfl
      | cons c t => nomatch hp
  zero := rfl

theorem ev_add (b : R) : forall p q : List R, evalU K b (addR K p q) = K.add (evalU K b p) (evalU K b q)
  | [], q => (K.zero_add _).symm
  | _ :: _, [] => (add_zero' K _).symm
  | c :: p, d :: q => by
    show K.add (K.add c d) (K.mul b (evalU K b (addR K p q))) =
      K.add (K.add c (K.mul b (evalU K b p))) (K.add d (K.mul b (evalU K b q)))
    rw [ev_add b p q, K.distrib]
    exact add_mid4 K _ _ _ _

theorem ev_neg (b : R) : forall l : List R, evalU K b (negR K l) = K.neg (evalU K b l)
  | [] => (DetN.neg_zero' K).symm
  | c :: l => by
    show K.add (K.neg c) (K.mul b (evalU K b (negR K l))) = K.neg (K.add c (K.mul b (evalU K b l)))
    rw [ev_neg b l, DetN.mul_neg', DetN.neg_add']

theorem ev_scal (b c : R) : forall l : List R, evalU K b (scal K c l) = K.mul c (evalU K b l)
  | [] => (mul_zero K c).symm
  | d :: l => by
    show K.add (K.mul c d) (K.mul b (evalU K b (scal K c l))) = K.mul c (K.add d (K.mul b (evalU K b l)))
    rw [ev_scal b c l, K.distrib, <- K.mul_assoc b c, K.mul_comm b c, K.mul_assoc]

theorem ev_mul (b : R) (q : List R) : forall p : List R, evalU K b (mulR K p q) = K.mul (evalU K b p) (evalU K b q)
  | [] => (zero_mul' K _).symm
  | a :: p => by
    show evalU K b (addR K (scal K a q) (K.zero :: mulR K p q)) = K.mul (K.add a (K.mul b (evalU K b p))) (evalU K b q)
    rw [ev_add, ev_scal]
    show K.add (K.mul a (evalU K b q)) (K.add K.zero (K.mul b (evalU K b (mulR K p q)))) =
      K.mul (K.add a (K.mul b (evalU K b p))) (evalU K b q)
    rw [K.zero_add, ev_mul b q p, right_distrib, K.mul_assoc]

theorem ev_cz (b a : R) : forall l : List R, evalU K b (cz Z.isZ a l) = evalU K b (a :: l)
  | [] => by
    cases e : Z.isZ a with
    | true =>
      have t : cz Z.isZ a [] = [] := by
        show (match Z.isZ a with | true => [] | false => [a]) = []
        rw [e]
      rw [t, Z.sound a e]
      show K.zero = K.add K.zero (K.mul b K.zero)
      rw [mul_zero, K.zero_add]
    | false =>
      have t : cz Z.isZ a [] = [a] := by
        show (match Z.isZ a with | true => [] | false => [a]) = [a]
        rw [e]
      rw [t]
  | _ :: _ => rfl

theorem ev_trim (b : R) : forall l : List R, evalU K b (trim Z.isZ l) = evalU K b l
  | [] => rfl
  | a :: l => by
    show evalU K b (cz Z.isZ a (trim Z.isZ l)) = K.add a (K.mul b (evalU K b l))
    rw [ev_cz K Z b a (trim Z.isZ l)]
    show K.add a (K.mul b (evalU K b (trim Z.isZ l))) = K.add a (K.mul b (evalU K b l))
    rw [ev_trim b l]

theorem ev_one (b : R) : evalU K b (trim Z.isZ [K.one]) = K.one := by
  rw [ev_trim K Z b [K.one]]
  show K.add K.one (K.mul b K.zero) = K.one
  rw [mul_zero, add_zero']

/-- Evaluation at b: a ring map K[y] -> K. -/
def evH (b : R) : RHom (polRing K Z) K where
  f := fun p => evalU K b p.1
  add := fun p q => (ev_trim K Z b _).trans (ev_add K b p.1 q.1)
  mul := fun p q => (ev_trim K Z b _).trans (ev_mul K b q.1 p.1)
  neg := fun p => (ev_trim K Z b _).trans (ev_neg K b p.1)
  zero := rfl
  one := ev_one K Z b

end

/-- Elimination with polynomial coefficients: the resultant in F[y] vanishes at b whenever
    f(b, x) and g(b, x) have a common root. -/
theorem elim_poly {S : Type} (F : Fld S) (Z : ZTest F.toCRing) (b a : S) (f g : List (PolT F.toCRing Z))
    (n m : Nat) (hf : f.length = m + 2) (hgl : g.length = n + 1)
    (ef : evalU F.toCRing a (f.map (evH F.toCRing Z b).f) = F.zero)
    (eg : evalU F.toCRing a (g.map (evH F.toCRing Z b).f) = F.zero) :
    evalU F.toCRing b (res (polRing F.toCRing Z) f g n (n + (m + 1))).1 = F.zero :=
  Found.Mot56.elim (polRing F.toCRing Z) F (evH F.toCRing Z b) a f g n m hf hgl ef eg

end Found.Mot61

#print axioms Found.Mot61.polZ
#print axioms Found.Mot61.ev_add
#print axioms Found.Mot61.ev_neg
#print axioms Found.Mot61.ev_scal
#print axioms Found.Mot61.ev_mul
#print axioms Found.Mot61.ev_cz
#print axioms Found.Mot61.ev_trim
#print axioms Found.Mot61.ev_one
#print axioms Found.Mot61.evH
#print axioms Found.Mot61.elim_poly
