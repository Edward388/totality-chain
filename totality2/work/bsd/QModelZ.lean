/-
  bsd/QModelZ.lean — T39 (goal G289f-4h-5a): the coprime integral model of a rational point of E_n for an integer
  parameter N (n = N/1); bsd/QModel is the case N = 42486.
    nz N               the rational number N/1
    e_nz, e_mnz        x − n and x + n as normalised fractions
    eq_intZ            OnEn (nz N) x y  ⇒  r²·q³ = s²·p(p² − N²q²)   for x = p/q, y = r/s in lowest terms
    q_modelZ           OnEn (nz N) x y  ⇒  x.den = t² and p(p² − N²t⁴) = Y²     (bsd/IntModel)
  Lean 4 core plus bsd/QModel, bsd/QModelN.
-/
import bsd.QModel
import bsd.QModelN

namespace QModelZ
open LibRat LibInt QModel QModelN

/-- the integer N as a rational number -/
def nz (N : Int) : Q := normQ N 1 one_pos'

theorem e_nz (x : Q) (N : Int) : LibRing.sub ratR x (nz N)
    = normQ (x.num * Int.ofNat 1 + -N * Int.ofNat x.den) (x.den * 1) (mul_pos' x.den_pos one_pos') :=
  e_N x N

theorem negQ_nz (N : Int) : negQ (nz N) = normQ (-N) 1 one_pos' := rneg N 1 one_pos'

theorem e_mnz (x : Q) (N : Int) : LibRing.sub ratR x (negQ (nz N))
    = normQ (x.num * Int.ofNat 1 + - -N * Int.ofNat x.den) (x.den * 1) (mul_pos' x.den_pos one_pos') :=
  (congrArg (LibRing.sub ratR x) (negQ_nz N)).trans (e_N x (-N))

theorem eq_intZ (N : Int) (x y : Q) (h : OnEn (nz N) x y) :
    y.num * y.num * (Int.ofNat x.den * Int.ofNat x.den * Int.ofNat x.den)
      = Int.ofNat y.den * Int.ofNat y.den
        * (x.num * (x.num * x.num - N * N * (Int.ofNat x.den * Int.ofNat x.den))) := by
  have h1 : ratR.mul y y = ratR.mul (ratR.mul (LibRing.sub ratR x zeroQ) (LibRing.sub ratR x (nz N)))
      (LibRing.sub ratR x (negQ (nz N))) := h
  have h2 := ((e_yy y).symm.trans h1).trans
    ((congr (congrArg ratR.mul (congr (congrArg ratR.mul (e_zero x)) (e_nz x N))) (e_mnz x N)).trans
      ((congrArg (fun t => ratR.mul t _) (rmul _ _ _ _ _ _)).trans (rmul _ _ _ _ _ _)))
  have h3 := (normQ_eq_iff _ _ _ _ _ _).1 h2
  exact int_id N x.num (Int.ofNat x.den) y.num (Int.ofNat y.den) _ _ h3 (by lib_int) (by lib_int)

/-- **The coprime integral model of a rational point of E_N.** -/
theorem q_modelZ (N : Int) (x y : Q) (h : OnEn (nz N) x y) :
    ∃ t : Nat, ∃ Y : Int, x.den = t * t ∧
      Y * Y = x.num * (x.num * x.num - N * N * (Int.ofNat (t * t) * Int.ofNat (t * t))) :=
  IntModel.int_model (N * N) x.num y.num x.den y.den x.den_pos y.den_pos x.red (eq_intZ N x y h)

end QModelZ

#print axioms QModelZ.e_nz
#print axioms QModelZ.negQ_nz
#print axioms QModelZ.e_mnz
#print axioms QModelZ.eq_intZ
#print axioms QModelZ.q_modelZ
