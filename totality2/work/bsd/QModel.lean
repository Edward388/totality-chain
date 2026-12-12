/-
  bsd/QModel.lean — T39 (goal G289e-6c): rational points of E_n : y² = x(x − n)(x + n), n = 42486, over lib/Rat's Q.
    OnE x y          y² = f(x) with f = (x − 0)(x − n)(x + n) (DescentHomFull.f over ratR)
    eq_int           OnE x y  ⇒  r²·q³ = s²·p(p² − n²q²)   for x = p/q, y = r/s in lowest terms
    q_model          OnE x y  ⇒  x.den = t² and p(p² − n²t⁴) = Y²     (bsd/IntModel)
  Lean 4 core plus lib/RatField, bsd/DescentHomFull, bsd/IntModel.
-/
import bsd.IntModel
import bsd.DescentHomFull
import lib.RatField

namespace QModel
open LibRat LibInt

def nQ : Q := normQ 42486 1 (Nat.succ_pos 0)

/-- the curve y² = x(x − n)(x + n) over Q -/
def OnE (x y : Q) : Prop := ratR.mul y y = DescentHomFull.f ratR zeroQ nQ (negQ nQ) x

theorem rmul (a c : Int) (b d : Nat) (hb : 0 < b) (hd : 0 < d) :
    ratR.mul (normQ a b hb) (normQ c d hd) = normQ (a * c) (b * d) (mul_pos' hb hd) := mul_nn a c b d hb hd

theorem radd (a c : Int) (b d : Nat) (hb : 0 < b) (hd : 0 < d) :
    ratR.add (normQ a b hb) (normQ c d hd) = normQ (a * Int.ofNat d + c * Int.ofNat b) (b * d) (mul_pos' hb hd) :=
  add_nn a c b d hb hd

theorem rneg (a : Int) (b : Nat) (hb : 0 < b) : ratR.neg (normQ a b hb) = normQ (-a) b hb := neg_n a b hb

theorem negQ_r (x : Q) : negQ x = ratR.neg x := rfl
theorem zero_r : zeroQ = normQ 0 1 (Nat.succ_le_succ (Nat.zero_le 0)) := rfl

theorem one_pos' : 0 < 1 := Nat.succ_pos 0

theorem e_zero (x : Q) : LibRing.sub ratR x zeroQ
    = normQ (x.num * Int.ofNat 1 + -0 * Int.ofNat x.den) (x.den * 1) (mul_pos' x.den_pos one_pos') :=
  calc LibRing.sub ratR x zeroQ = ratR.add x (ratR.neg (normQ 0 1 one_pos')) := rfl
    _ = ratR.add (normQ x.num x.den x.den_pos) (ratR.neg (normQ 0 1 one_pos')) := congrArg (fun t => ratR.add t _) (self_norm x)
    _ = ratR.add (normQ x.num x.den x.den_pos) (normQ (-0) 1 one_pos') := congrArg (ratR.add _) (rneg 0 1 one_pos')
    _ = _ := radd x.num (-0) x.den 1 x.den_pos one_pos'

/-- x − N for a symbolic integer N -/
theorem e_N (x : Q) (N : Int) : LibRing.sub ratR x (normQ N 1 one_pos')
    = normQ (x.num * Int.ofNat 1 + -N * Int.ofNat x.den) (x.den * 1) (mul_pos' x.den_pos one_pos') :=
  calc LibRing.sub ratR x (normQ N 1 one_pos') = ratR.add x (ratR.neg (normQ N 1 one_pos')) := rfl
    _ = ratR.add (normQ x.num x.den x.den_pos) (ratR.neg (normQ N 1 one_pos')) := congrArg (fun t => ratR.add t _) (self_norm x)
    _ = ratR.add (normQ x.num x.den x.den_pos) (normQ (-N) 1 one_pos') := congrArg (ratR.add _) (rneg N 1 one_pos')
    _ = _ := radd x.num (-N) x.den 1 x.den_pos one_pos'

theorem e_n (x : Q) : LibRing.sub ratR x nQ
    = normQ (x.num * Int.ofNat 1 + -42486 * Int.ofNat x.den) (x.den * 1) (mul_pos' x.den_pos one_pos') :=
  e_N x 42486

theorem negQ_nQ : negQ nQ = normQ (-42486) 1 one_pos' := rneg 42486 1 one_pos'

theorem e_mn (x : Q) : LibRing.sub ratR x (negQ nQ)
    = normQ (x.num * Int.ofNat 1 + - -42486 * Int.ofNat x.den) (x.den * 1) (mul_pos' x.den_pos one_pos') :=
  (congrArg (LibRing.sub ratR x) negQ_nQ).trans (e_N x (-42486))

theorem e_yy (y : Q) : ratR.mul y y = normQ (y.num * y.num) (y.den * y.den) (mul_pos' y.den_pos y.den_pos) :=
  calc ratR.mul y y = ratR.mul (normQ y.num y.den y.den_pos) (normQ y.num y.den y.den_pos) :=
        congr (congrArg ratR.mul (self_norm y)) (self_norm y)
    _ = _ := rmul y.num y.num y.den y.den y.den_pos y.den_pos

/-- the integer identity with a symbolic N (lib_int never sees a large coefficient) -/
theorem int_id (N p q r s P Q' : Int)
    (h3 : r * r * Q' = (p * 1 + -0 * q) * (p * 1 + -N * q) * (p * 1 + - -N * q) * P)
    (hQ : Q' = q * 1 * (q * 1) * (q * 1)) (hP : P = s * s) :
    r * r * (q * q * q) = s * s * (p * (p * p - N * N * (q * q))) := by
  rw [hQ, hP] at h3
  exact of_lin h3 (c := 1) (by lib_int)

theorem eq_int (x y : Q) (h : OnE x y) :
    y.num * y.num * (Int.ofNat x.den * Int.ofNat x.den * Int.ofNat x.den)
      = Int.ofNat y.den * Int.ofNat y.den
        * (x.num * (x.num * x.num - 42486 * 42486 * (Int.ofNat x.den * Int.ofNat x.den))) := by
  have h1 : ratR.mul y y = ratR.mul (ratR.mul (LibRing.sub ratR x zeroQ) (LibRing.sub ratR x nQ))
      (LibRing.sub ratR x (negQ nQ)) := h
  have h2 := ((e_yy y).symm.trans h1).trans
    ((congr (congrArg ratR.mul (congr (congrArg ratR.mul (e_zero x)) (e_n x))) (e_mn x)).trans
      ((congrArg (fun t => ratR.mul t _) (rmul _ _ _ _ _ _)).trans (rmul _ _ _ _ _ _)))
  have h3 := (normQ_eq_iff _ _ _ _ _ _).1 h2
  exact int_id 42486 x.num (Int.ofNat x.den) y.num (Int.ofNat y.den) _ _ h3 (by lib_int) (by lib_int)

/-- **The coprime integral model of a rational point.** -/
theorem q_model (x y : Q) (h : OnE x y) :
    ∃ t : Nat, ∃ Y : Int, x.den = t * t ∧
      Y * Y = x.num * (x.num * x.num - 42486 * 42486 * (Int.ofNat (t * t) * Int.ofNat (t * t))) :=
  IntModel.int_model (42486 * 42486) x.num y.num x.den y.den x.den_pos y.den_pos x.red (eq_int x y h)

end QModel

#print axioms QModel.rmul
#print axioms QModel.radd
#print axioms QModel.rneg
#print axioms QModel.negQ_r
#print axioms QModel.zero_r
#print axioms QModel.one_pos'
#print axioms QModel.e_zero
#print axioms QModel.e_N
#print axioms QModel.e_n
#print axioms QModel.negQ_nQ
#print axioms QModel.e_mn
#print axioms QModel.e_yy
#print axioms QModel.int_id
#print axioms QModel.eq_int
#print axioms QModel.q_model
