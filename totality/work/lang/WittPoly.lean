/-
  lang/WittPoly — p-typical Witt vectors (item P2d-2 of the LGL model table: W(O♭) is the first step towards B_dR).
  The Witt polynomials S_n (sum), P_n (product), N_n (negative) have integer coefficients and are determined by the
  ghost components w_n(X) = Σ_(i≤n) p^i X_i^(p^(n−i)):
      w_n(S) = w_n(X) + w_n(Y),   w_n(P) = w_n(X) · w_n(Y),   w_n(N) = − w_n(X),
  so S_n = (w_n(X) + w_n(Y) − Σ_(i<n) p^i S_i^(p^(n−i))) / p^n (exact division in ℤ[X, Y]), and likewise P_n, N_n.
  Checked first with std-lib Python: the division is exact for p = 2 (n ≤ 3) and p = 3 (n ≤ 2), sum and product.
  Polynomials are normalised lists of (exponent list, integer) with variables X_i = index 2i, Y_i = index 2i + 1.
    PolW, normW, addW, mulW, scW, powW, varW     normalised integer polynomials
    ghost p n V                                   w_n in the variables V 0, V 1, …
    wittList p num N                              [Q_0, …, Q_N] with Q_n = (num n − Σ_(i<n) p^i Q_i^(p^(n−i))) / p^n
    wittAdd, wittMul, wittNeg p n                 S_n, P_n, N_n
    evalW K x f                                   f evaluated in a commutative ring K at X_i = x i, Y_i = y i
    wAdd, wMul, wNeg, teich                       the ring operations of W(R) on sequences, Teichmüller [r]
    coeffW                                        the coefficient of a monomial
  Lean 4 core plus DetChain; definitions and small checks by rfl, no axioms.
-/
import DetChain

namespace WittPoly

open DetChain

/-- exponent lists (trailing zeros trimmed in normal form). -/
abbrev MonW := List Nat

/-- integer polynomials as lists of (monomial, coefficient). -/
abbrev PolW := List (MonW × Int)

/-- equality of exponent lists. -/
def monEq : MonW → MonW → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | a :: s, b :: t => a == b && monEq s t

/-- drop trailing zeros. -/
def trimM (m : MonW) : MonW := (m.reverse.dropWhile (fun a => a == 0)).reverse

/-- the integer is zero (by its constructors). -/
def isZeroI : Int → Bool
  | Int.ofNat 0 => true
  | Int.ofNat (_ + 1) => false
  | Int.negSucc _ => false

/-- add one term to a normalised polynomial. -/
def insertT (t : MonW × Int) : PolW → PolW
  | [] => if isZeroI t.2 then [] else [t]
  | s :: rest =>
    if monEq s.1 t.1 then (if isZeroI (s.2 + t.2) then rest else (s.1, s.2 + t.2) :: rest)
    else s :: insertT t rest

/-- normal form: trimmed monomials, merged, no zero coefficients. -/
def normW (p : PolW) : PolW := p.foldl (fun acc t => insertT (trimM t.1, t.2) acc) []

def addW (p q : PolW) : PolW := normW (p ++ q)

/-- pointwise sum of exponent lists. -/
def addM : MonW → MonW → MonW
  | [], b => b
  | a :: s, [] => a :: s
  | a :: s, b :: t => (a + b) :: addM s t

def mulW (p q : PolW) : PolW := normW (p.flatMap (fun s => q.map (fun t => (addM s.1 t.1, s.2 * t.2))))

def scW (c : Int) (p : PolW) : PolW := normW (p.map (fun t => (t.1, c * t.2)))

def powW (p : PolW) : Nat → PolW
  | 0 => [([], 1)]
  | e + 1 => mulW (powW p e) p

/-- the variable with index k. -/
def varW (k : Nat) : PolW := [(List.replicate k 0 ++ [1], 1)]

def xW (i : Nat) : PolW := varW (2 * i)
def yW (i : Nat) : PolW := varW (2 * i + 1)

/-- the ghost component w_n = Σ_(i≤n) p^i V_i^(p^(n−i)). -/
def ghost (p n : Nat) (V : Nat → PolW) : PolW :=
  (List.range (n + 1)).foldl (fun acc i => addW acc (scW (Int.ofNat (p ^ i)) (powW (V i) (p ^ (n - i))))) []

/-- coefficientwise division by m (exact for the Witt recursion). -/
def divW (m : Int) (p : PolW) : PolW := p.map (fun t => (t.1, t.2 / m))

/-- the entry i of a list of polynomials. -/
def nthW : List PolW → Nat → PolW
  | [], _ => []
  | x :: _, 0 => x
  | _ :: l, i + 1 => nthW l i

/-- [Q_0, …, Q_N], Q_n = (num n − Σ_(i<n) p^i Q_i^(p^(n−i))) / p^n. -/
def wittList (p : Nat) (num : Nat → PolW) : Nat → List PolW
  | 0 => [num 0]
  | n + 1 =>
    let S := wittList p num n
    S ++ [divW (Int.ofNat (p ^ (n + 1)))
      ((List.range (n + 1)).foldl (fun acc i =>
        addW acc (scW (-(Int.ofNat (p ^ i))) (powW (nthW S i) (p ^ (n + 1 - i))))) (num (n + 1)))]

/-- the Witt sum polynomial S_n. -/
def wittAdd (p n : Nat) : PolW := nthW (wittList p (fun k => addW (ghost p k xW) (ghost p k yW)) n) n

/-- the Witt product polynomial P_n. -/
def wittMul (p n : Nat) : PolW := nthW (wittList p (fun k => mulW (ghost p k xW) (ghost p k yW)) n) n

/-- the Witt negation polynomial N_n (in the X variables). -/
def wittNeg (p n : Nat) : PolW := nthW (wittList p (fun k => scW (-1) (ghost p k xW)) n) n

/-- the coefficient of the monomial e. -/
def coeffW (e : MonW) : PolW → Int
  | [] => 0
  | t :: l => (if monEq t.1 e then t.2 else 0) + coeffW e l

/-! ### evaluation and the ring operations of W(R) -/

section
variable {R : Type} (K : CRing R)

/-- n as an element of K. -/
def natK : Nat → R
  | 0 => K.zero
  | n + 1 => K.add (natK n) K.one

/-- an integer as an element of K. -/
def intK : Int → R
  | Int.ofNat n => natK K n
  | Int.negSucc n => K.neg (natK K (n + 1))

def powK (r : R) : Nat → R
  | 0 => K.one
  | e + 1 => K.mul (powK r e) r

/-- Π_k x_k^(e_k) from index k on. -/
def monK (x : Nat → R) : MonW → Nat → R
  | [], _ => K.one
  | e :: es, k => K.mul (powK K (x k) e) (monK x es (k + 1))

/-- f evaluated at the variables x. -/
def evalW (x : Nat → R) : PolW → R
  | [] => K.zero
  | t :: l => K.add (K.mul (intK K t.2) (monK K x t.1 0)) (evalW x l)

/-- interleave a, b as X_i = a i, Y_i = b i. -/
def inter (a b : Nat → R) : Nat → R := fun k => if k % 2 == 0 then a (k / 2) else b (k / 2)

/-- the sum of Witt vectors. -/
def wAdd (p : Nat) (a b : Nat → R) : Nat → R := fun n => evalW K (inter a b) (wittAdd p n)

/-- the product of Witt vectors. -/
def wMul (p : Nat) (a b : Nat → R) : Nat → R := fun n => evalW K (inter a b) (wittMul p n)

/-- the negative of a Witt vector. -/
def wNeg (p : Nat) (a : Nat → R) : Nat → R := fun n => evalW K (inter a a) (wittNeg p n)

/-- the Teichmüller representative [r] = (r, 0, 0, …). -/
def teich (r : R) : Nat → R := fun n => if n == 0 then r else K.zero

end

/-! ### small checks (p = 2): S_0 = X_0 + Y_0, S_1 = X_1 + Y_1 − X_0 Y_0, P_1 = X_0² Y_1 + X_1 Y_0² + 2 X_1 Y_1 -/

theorem s0_x : coeffW [1] (wittAdd 2 0) = 1 := rfl
theorem s0_y : coeffW [0, 1] (wittAdd 2 0) = 1 := rfl
theorem s1_xy : coeffW [1, 1] (wittAdd 2 1) = -1 := rfl
theorem s1_x1 : coeffW [0, 0, 1] (wittAdd 2 1) = 1 := rfl
theorem s1_y1 : coeffW [0, 0, 0, 1] (wittAdd 2 1) = 1 := rfl
theorem s1_len : (wittAdd 2 1).length = 3 := rfl
theorem p1_x1y1 : coeffW [0, 0, 1, 1] (wittMul 2 1) = 2 := rfl
theorem p1_len : (wittMul 2 1).length = 3 := rfl

end WittPoly

#print axioms WittPoly.monEq
#print axioms WittPoly.trimM
#print axioms WittPoly.isZeroI
#print axioms WittPoly.insertT
#print axioms WittPoly.normW
#print axioms WittPoly.addW
#print axioms WittPoly.addM
#print axioms WittPoly.mulW
#print axioms WittPoly.scW
#print axioms WittPoly.powW
#print axioms WittPoly.varW
#print axioms WittPoly.xW
#print axioms WittPoly.yW
#print axioms WittPoly.ghost
#print axioms WittPoly.divW
#print axioms WittPoly.nthW
#print axioms WittPoly.wittList
#print axioms WittPoly.wittAdd
#print axioms WittPoly.wittMul
#print axioms WittPoly.wittNeg
#print axioms WittPoly.coeffW
#print axioms WittPoly.natK
#print axioms WittPoly.intK
#print axioms WittPoly.powK
#print axioms WittPoly.monK
#print axioms WittPoly.evalW
#print axioms WittPoly.inter
#print axioms WittPoly.wAdd
#print axioms WittPoly.wMul
#print axioms WittPoly.wNeg
#print axioms WittPoly.teich
#print axioms WittPoly.s0_x
#print axioms WittPoly.s0_y
#print axioms WittPoly.s1_xy
#print axioms WittPoly.s1_x1
#print axioms WittPoly.s1_y1
#print axioms WittPoly.s1_len
#print axioms WittPoly.p1_x1y1
#print axioms WittPoly.p1_len
