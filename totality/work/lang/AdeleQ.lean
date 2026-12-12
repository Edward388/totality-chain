/-
  lang/AdeleQ — the adele ring of ℚ and of a number field F = ℚ[x]/(f) (base of rung L4 of the LGL statement).
  Everything is a concrete sequence; equalities are the natural equivalences (no quotient types).
    IsZhat x            Ẑ = lim ℤ/N: x N' is a residue modulo N = N' + 1, with x N' ≡ x M' (mod M) when M | N
    ZhatEq              equality in Ẑ: x N' ≡ y N' (mod N) for every N
    Afin = Nat × (Nat → Int)
                        a finite adele x/D (D = d + 1, x ∈ Ẑ): A_fin = Ẑ ⊗ ℚ;  x/D = x'/D' iff D' x = D x' in Ẑ
    Real                a real number: a Cauchy sequence of rationals (lib/CReal: LibCReal.CR over LibRat)
    AdQ = Real × Afin   A_ℚ = ℝ × A_fin, with componentwise add, mul, neg, the embedding of ℚ, and equality
    AdF F               A_F = F ⊗_ℚ A_ℚ: coordinate lists (a_0, …, a_(d−1)) in the basis 1, x, …, x^(d−1),
                        multiplied with the structure constants of F (x^i x^j reduced mod f)
    GLn F n             n × n matrices over A_F with a two-sided inverse (up to equality in A_F)
  Lean 4 core only; definitions, no axioms.
-/
import lib.CReal
import lang.NumField

namespace AdeleQ

open DetChain NumField

/-! ### Ẑ and the finite adeles -/

/-- an element of Ẑ: x N' is its residue modulo N' + 1, compatible under divisibility. -/
def IsZhat (x : Nat → Int) : Prop :=
  ∀ m n k : Nat, n + 1 = (m + 1) * k → Exists fun c : Int => x n - x m = Int.ofNat (m + 1) * c

/-- equality in Ẑ. -/
def ZhatEq (x y : Nat → Int) : Prop := ∀ n : Nat, Exists fun c : Int => x n - y n = Int.ofNat (n + 1) * c

/-- a finite adele x / (d + 1). -/
abbrev Afin := Nat × (Nat → Int)

def IsAfin (a : Afin) : Prop := IsZhat a.2

/-- x/D = x'/D' in A_fin. -/
def AfinEq (a b : Afin) : Prop :=
  ZhatEq (fun n => Int.ofNat (b.1 + 1) * a.2 n) (fun n => Int.ofNat (a.1 + 1) * b.2 n)

def afAdd (a b : Afin) : Afin :=
  (a.1 * b.1 + a.1 + b.1, fun n => Int.ofNat (b.1 + 1) * a.2 n + Int.ofNat (a.1 + 1) * b.2 n)

def afMul (a b : Afin) : Afin := (a.1 * b.1 + a.1 + b.1, fun n => a.2 n * b.2 n)

def afNeg (a : Afin) : Afin := (a.1, fun n => - a.2 n)

/-- the rational number c / (d + 1) as a finite adele. -/
def afQ (c : Int) (d : Nat) : Afin := (d, fun _ => c)

/-! ### the real place -/

/-- the real numbers: Cauchy sequences of rationals. -/
abbrev Real := Nat → LibRat.Q

def IsReal (s : Real) : Prop := LibCauchy.Cauchy LibRat.ratR LibRat.ratPos s

def RealEq (s t : Real) : Prop := LibCauchy.Eqv LibRat.ratR LibRat.ratPos s t

/-- the natural number n in any commutative ring. -/
def natR {R : Type} (K : CRing R) : Nat → R
  | 0 => K.zero
  | n + 1 => K.add (natR K n) K.one

/-- the integer c in any commutative ring. -/
def intR {R : Type} (K : CRing R) : Int → R
  | .ofNat n => natR K n
  | .negSucc n => K.neg (natR K (n + 1))

/-- a rational number as a constant real sequence. -/
def realQ (q : LibRat.Q) : Real := LibCauchy.constS q

/-! ### the adeles of ℚ -/

abbrev AdQ := Real × Afin

def IsAdQ (a : AdQ) : Prop := IsReal a.1 ∧ IsAfin a.2

def AdQEq (a b : AdQ) : Prop := RealEq a.1 b.1 ∧ AfinEq a.2 b.2

def adAdd (a b : AdQ) : AdQ := (LibCauchy.addS LibRat.ratR a.1 b.1, afAdd a.2 b.2)

def adMul (a b : AdQ) : AdQ := (LibCauchy.mulS LibRat.ratR a.1 b.1, afMul a.2 b.2)

def adNeg (a : AdQ) : AdQ := (LibCauchy.negS LibRat.ratR a.1, afNeg a.2)

/-- the integer c, diagonally. -/
def adInt (c : Int) : AdQ := (LibCauchy.constS (intR LibRat.ratR c), afQ c 0)

def adZero : AdQ := adInt 0

/-! ### the adeles of F = ℚ[x]/(f) -/

/-- an element of A_F: coordinates in the basis 1, x, …, x^(d−1). -/
abbrev AdF := List AdQ

/-- the coefficient of x^k in x^i reduced modulo f (f monic, so the remainder has integer coefficients). -/
def sc (F : NF) (i k : Nat) : Int := cf (reduce F.f ((List.replicate i 0) ++ [1])) k

/-- the coordinate list of length d. -/
def IsAdF (F : NF) (a : AdF) : Prop := a.length = degZ F.f ∧ ∀ c, c ∈ a → IsAdQ c

def AdFEq (a b : AdF) : Prop := a.length = b.length ∧ ∀ c, c ∈ a.zip b → AdQEq c.1 c.2

/-- the coordinate i (0 past the end). -/
def coord : AdF → Nat → AdQ
  | [], _ => adZero
  | c :: _, 0 => c
  | _ :: a, i + 1 => coord a i

/-- Σ over a list of adeles. -/
def adSum : List AdQ → AdQ
  | [] => adZero
  | c :: l => adAdd c (adSum l)

/-- the product in A_F: (a b)_k = Σ_(i, j < d) a_i b_j sc(i + j, k). -/
def afMulF (F : NF) (a b : AdF) : AdF :=
  let d := degZ F.f
  (List.range d).map (fun k =>
    adSum ((List.range d).flatMap (fun i => (List.range d).map (fun j =>
      adMul (adInt (sc F (i + j) k)) (adMul (coord a i) (coord b j))))))

def afAddF (a b : AdF) : AdF := (a.zip b).map (fun c => adAdd c.1 c.2)

/-- the element 1 of A_F. -/
def afOneF (F : NF) : AdF := (List.range (degZ F.f)).map (fun i => if i == 0 then adInt 1 else adZero)

def afZeroF (F : NF) : AdF := (List.range (degZ F.f)).map (fun _ => adZero)

/-! ### GL_n(A_F) -/

/-- matrices over A_F. -/
abbrev MatA := List (List AdF)

def entA (F : NF) (A : MatA) (i j : Nat) : AdF :=
  match A.drop i with
  | [] => afZeroF F
  | r :: _ => (match r.drop j with
    | [] => afZeroF F
    | x :: _ => x)

def sumF (F : NF) : List AdF → AdF
  | [] => afZeroF F
  | x :: l => afAddF x (sumF F l)

def mmA (F : NF) (n : Nat) (A B : MatA) : MatA :=
  (List.range n).map (fun i => (List.range n).map (fun j =>
    sumF F ((List.range n).map (fun k => afMulF F (entA F A i k) (entA F B k j)))))

def idA (F : NF) (n : Nat) : MatA :=
  (List.range n).map (fun i => (List.range n).map (fun j => if i == j then afOneF F else afZeroF F))

def MatAEq (F : NF) (n : Nat) (A B : MatA) : Prop :=
  ∀ i j : Nat, i < n → j < n → AdFEq (entA F A i j) (entA F B i j)

/-- **g ∈ GL_n(A_F)**: entries in A_F and a two-sided inverse. -/
def InGL (F : NF) (n : Nat) (g : MatA) : Prop :=
  (∀ i j : Nat, i < n → j < n → IsAdF F (entA F g i j)) ∧
    Exists fun h : MatA => (∀ i j : Nat, i < n → j < n → IsAdF F (entA F h i j)) ∧
      MatAEq F n (mmA F n g h) (idA F n) ∧ MatAEq F n (mmA F n h g) (idA F n)

end AdeleQ

#print axioms AdeleQ.IsZhat
#print axioms AdeleQ.ZhatEq
#print axioms AdeleQ.IsAfin
#print axioms AdeleQ.AfinEq
#print axioms AdeleQ.afAdd
#print axioms AdeleQ.afMul
#print axioms AdeleQ.afNeg
#print axioms AdeleQ.afQ
#print axioms AdeleQ.IsReal
#print axioms AdeleQ.RealEq
#print axioms AdeleQ.natR
#print axioms AdeleQ.intR
#print axioms AdeleQ.realQ
#print axioms AdeleQ.IsAdQ
#print axioms AdeleQ.AdQEq
#print axioms AdeleQ.adAdd
#print axioms AdeleQ.adMul
#print axioms AdeleQ.adNeg
#print axioms AdeleQ.adInt
#print axioms AdeleQ.adZero
#print axioms AdeleQ.sc
#print axioms AdeleQ.IsAdF
#print axioms AdeleQ.AdFEq
#print axioms AdeleQ.coord
#print axioms AdeleQ.adSum
#print axioms AdeleQ.afMulF
#print axioms AdeleQ.afAddF
#print axioms AdeleQ.afOneF
#print axioms AdeleQ.afZeroF
#print axioms AdeleQ.entA
#print axioms AdeleQ.sumF
#print axioms AdeleQ.mmA
#print axioms AdeleQ.idA
#print axioms AdeleQ.MatAEq
#print axioms AdeleQ.InGL
