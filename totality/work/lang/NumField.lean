/-
  lang/NumField — number fields and their places away from a finite set (first rung of the LGL statement).
  A number field is F = ℚ[x]/(f) for a monic integer polynomial f of degree ≥ 1 that is irreducible over ℚ (by Gauss's
  lemma: no factorization f = g h into monic integer polynomials of positive degree). Its elements are represented in
  the order ℤ[α] = ℤ[x]/(f) (α = x mod f) with a common denominator. A prime p is good for f when f is squarefree mod p
  (u f + v f' ≡ 1 mod p for some integer polynomials u, v; equivalently p ∤ disc f). At a good prime, which is also
  prime to the index [O_F : ℤ[α]] (a divisor of disc f), the primes of O_F over p correspond to the monic irreducible
  factors g of f mod p (Dedekind–Kummer); the place v = (p, g) has norm p^(deg g). The LGL statement only speaks of
  almost all places, so these places suffice.
    ZP, isZ, cf, PEq, PEqMod      integer polynomials (lowest degree first), coefficients, equality, congruence mod p
    addZ, negZ, mulZ, scZ, derZ   sum, negative, product, scalar multiple, derivative
    trimZ, degZ, Monic            the polynomial without top zero coefficients, degree, monic
    IrrQ, NF                      irreducible over ℚ (Gauss form); a number field (f monic, deg ≥ 1, IrrQ)
    PrimeN, SqfreeMod, IrrMod, DvdMod
                                  prime number; squarefree mod p; monic irreducible mod p; divisibility mod p
    Place, normP                  a place (p, g) of F at a good prime; its norm p^(deg g)
    reduce, Elt                   remainder modulo a monic polynomial; an element (a(α), d) = a(α)/d of F
  Lean 4 core only; definitions by structural recursion, no axioms.
-/

namespace NumField

/-- integer polynomials, lowest degree first. -/
abbrev ZP := List Int

/-- x = 0 by constructor matching (Int equality tests pull no axioms this way). -/
def isZ : Int → Bool
  | .ofNat n => (match n with
    | 0 => true
    | _ + 1 => false)
  | .negSucc _ => false

/-- the coefficient of x^i. -/
def cf : ZP → Nat → Int
  | [], _ => 0
  | c :: _, 0 => c
  | _ :: p, i + 1 => cf p i

/-- equal as polynomials (all coefficients agree). -/
def PEq (p q : ZP) : Prop := ∀ i, cf p i = cf q i

/-- congruent modulo the integer m (all coefficients). -/
def PEqMod (m : Int) (p q : ZP) : Prop := ∀ i, Exists fun k : Int => cf p i - cf q i = m * k

def addZ : ZP → ZP → ZP
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: addZ p q

def negZ (p : ZP) : ZP := p.map (fun a => -a)

def scZ (c : Int) (p : ZP) : ZP := p.map (fun a => c * a)

def mulZ : ZP → ZP → ZP
  | [], _ => []
  | a :: p, q => addZ (scZ a q) (0 :: mulZ p q)

/-- the derivative (index i: coefficient a_(i+1) (i + 1)). -/
def derAux : Nat → ZP → ZP
  | _, [] => []
  | k, a :: p => (Int.ofNat k * a) :: derAux (k + 1) p

def derZ : ZP → ZP
  | [] => []
  | _ :: p => derAux 1 p

/-- drop the top zero coefficients. -/
def trimZ : ZP → ZP
  | [] => []
  | a :: p =>
    match trimZ p with
    | [] => if isZ a then [] else [a]
    | b :: q => a :: b :: q

/-- the degree (0 for the zero polynomial). -/
def degZ (p : ZP) : Nat := (trimZ p).length - 1

/-- the top coefficient. -/
def lead (p : ZP) : Int := (trimZ p).getLastD 0

/-- monic: the top coefficient is 1. -/
def Monic (p : ZP) : Prop := lead p = 1

/-- irreducible over ℚ, for monic integer f (Gauss's lemma): no factorization into monic integer polynomials of
  positive degree. -/
def IrrQ (f : ZP) : Prop := ∀ g h : ZP, Monic g → Monic h → PEq (mulZ g h) f → degZ g = 0 ∨ degZ h = 0

/-- **a number field** ℚ[x]/(f). -/
structure NF where
  f : ZP
  monic : Monic f
  pos : 1 ≤ degZ f
  irr : IrrQ f

/-- p is a prime number. -/
def PrimeN (p : Nat) : Prop := 2 ≤ p ∧ ∀ a b : Nat, a * b = p → a = 1 ∨ b = 1

/-- f is squarefree mod p: u f + v f' ≡ 1 (mod p). -/
def SqfreeMod (p : Nat) (f : ZP) : Prop :=
  Exists fun u : ZP => Exists fun v : ZP => PEqMod (Int.ofNat p) (addZ (mulZ u f) (mulZ v (derZ f))) [1]

/-- g is monic mod p of positive degree (top coefficient 1, written monic over ℤ) and irreducible mod p. -/
def IrrMod (p : Nat) (g : ZP) : Prop :=
  Monic g ∧ 1 ≤ degZ g ∧
    ∀ a b : ZP, Monic a → Monic b → PEqMod (Int.ofNat p) (mulZ a b) g → degZ a = 0 ∨ degZ b = 0

/-- g divides f mod p. -/
def DvdMod (p : Nat) (g f : ZP) : Prop := Exists fun q : ZP => PEqMod (Int.ofNat p) (mulZ g q) f

/-- a place of F at a good prime: p prime, f squarefree mod p, g a monic irreducible factor of f mod p. -/
structure Place (F : NF) where
  p : Nat
  g : ZP
  prime : PrimeN p
  good : SqfreeMod p F.f
  irr : IrrMod p g
  dvd : DvdMod p g F.f

/-- two places are the same when the primes agree and the factors are congruent mod p. -/
def SamePlace {F : NF} (v w : Place F) : Prop := v.p = w.p ∧ PEqMod (Int.ofNat v.p) v.g w.g

/-- the norm of the place: p^(deg g). -/
def normP {F : NF} (v : Place F) : Nat := v.p ^ degZ v.g

/-- one step of division by a monic g of degree n: remove the top coefficient of p (length m + 1 > n). -/
def redStep (g : ZP) (p : ZP) : ZP :=
  let m := p.length - 1
  let c := cf p m
  trimZ ((addZ p (negZ (List.replicate (m - degZ g) 0 ++ scZ c (trimZ g)))).take m)

/-- the remainder of p modulo a monic g (fuel: the length of p). -/
def reduceF : Nat → ZP → ZP → ZP
  | 0, _, p => p
  | k + 1, g, p => if degZ g < (trimZ p).length then reduceF k g (redStep g (trimZ p)) else trimZ p

def reduce (g p : ZP) : ZP := reduceF p.length g p

/-- an element a(α)/d of F (d ≥ 1). -/
structure Elt (F : NF) where
  a : ZP
  d : Nat
  pos : 1 ≤ d

/-- equality of elements: a d' ≡ a' d modulo f. -/
def EltEq {F : NF} (x y : Elt F) : Prop :=
  PEq (reduce F.f (addZ (scZ (Int.ofNat y.d) x.a) (negZ (scZ (Int.ofNat x.d) y.a)))) []

/-- x³ ≡ 2x modulo x² − 2 (evaluation). -/
theorem reduce_ex : reduce [-2, 0, 1] [0, 0, 0, 1] = [0, 2] := rfl

/-- (x + 1)² = x² + 2x + 1 and its derivative 2x + 2 (evaluation). -/
theorem mul_der_ex : derZ (mulZ [1, 1] [1, 1]) = [2, 2] := rfl

end NumField

#print axioms NumField.isZ
#print axioms NumField.cf
#print axioms NumField.PEq
#print axioms NumField.PEqMod
#print axioms NumField.addZ
#print axioms NumField.negZ
#print axioms NumField.scZ
#print axioms NumField.mulZ
#print axioms NumField.derAux
#print axioms NumField.derZ
#print axioms NumField.trimZ
#print axioms NumField.degZ
#print axioms NumField.lead
#print axioms NumField.Monic
#print axioms NumField.IrrQ
#print axioms NumField.NF
#print axioms NumField.PrimeN
#print axioms NumField.SqfreeMod
#print axioms NumField.IrrMod
#print axioms NumField.DvdMod
#print axioms NumField.Place
#print axioms NumField.SamePlace
#print axioms NumField.normP
#print axioms NumField.redStep
#print axioms NumField.reduceF
#print axioms NumField.reduce
#print axioms NumField.Elt
#print axioms NumField.EltEq
#print axioms NumField.reduce_ex
#print axioms NumField.mul_der_ex
