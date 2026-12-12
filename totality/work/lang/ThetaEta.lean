/-
  lang/ThetaEta — T43, cycle 273: Hecke theta series = η-products, coefficientwise for n < 200.

    32a   η(4z)²η(8z)²  = Σ_{α = a + bi primary} a q^{a² + b²}            (primary: a ≡ 1, b ≡ 0 or a ≡ 3, b ≡ 2 mod 4)
    27a   η(3z)²η(9z)²  = Σ_{x ≡ 1 (3), y ≡ 0 (3)} x q^{x² − xy + y²}
    36a   η(6z)⁴        = Σ_{x ≡ 1 (3)} x q^{x² + 3y²}
  All 199 coefficients of q¹ … q^{199} agree (evaluation, rfl). The left sides are the newforms of the curves 32a, 27a, 36a
  (CMModularCheck, Fermat27a); the right sides are the theta series of the Hecke characters of ℚ(i) and ℚ(√−3) — the
  automorphic induction of the Grössencharacter, i.e. the CM modularity identity as q-series, to 199 terms.
  Lean 4 core only, evaluation by rfl, no axioms.
-/
import lang.CMModularCheck

namespace ThetaEta

open FTAChain FrobChain QRChain ESChain Fermat27a CMModularCheck

/-- the integers −k … k (boxes large enough for every representation of n < 200). -/
def rng (k : Nat) : List Int := (List.range (2 * k + 1)).map (fun i => Int.ofNat i - Int.ofNat k)

def sumI (l : List Int) (f : Int → Int) : Int := l.foldr (fun x acc => f x + acc) 0

def ind (b : Bool) (v : Int) : Int := if b then v else 0

/-- Boolean equality of integers by cases (the `==` of `DecidableEq Int` brings propext, choice and Quot.sound). -/
def ieq (a b : Int) : Bool :=
  match a with
  | Int.ofNat x => (match b with
    | Int.ofNat y => Nat.beq x y
    | Int.negSucc _ => false)
  | Int.negSucc x => (match b with
    | Int.ofNat _ => false
    | Int.negSucc y => Nat.beq x y)

def m4 (x : Int) : Int := x % 4
def m3 (x : Int) : Int := x % 3

def theta32 (n : Nat) : Int := sumI (rng 14) (fun a => sumI (rng 14) (fun b =>
  ind (ieq (a * a + b * b) (Int.ofNat n) && ((ieq (m4 a) 1 && ieq (m4 b) 0) || (ieq (m4 a) 3 && ieq (m4 b) 2))) a))

def theta27 (n : Nat) : Int := sumI (rng 16) (fun x => sumI (rng 16) (fun y =>
  ind (ieq (x * x - x * y + y * y) (Int.ofNat n) && ieq (m3 x) 1 && ieq (m3 y) 0) x))

def theta36 (n : Nat) : Int := sumI (rng 14) (fun x => sumI (rng 8) (fun y =>
  ind (ieq (x * x + 3 * (y * y)) (Int.ofNat n) && ieq (m3 x) 1) x))

def idx : List Nat := (List.range 199).map (· + 1)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem theta_32a : idx.map (fun n => nth (eta32 200) (n - 1)) = idx.map theta32 := by rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem theta_27a : idx.map (fun n => nth (eta27 200) (n - 1)) = idx.map theta27 := by rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem theta_36a : idx.map (fun n => nth (eta36 200) (n - 1)) = idx.map theta36 := by rfl

end ThetaEta

#print axioms ThetaEta.theta_32a
#print axioms ThetaEta.theta_27a
#print axioms ThetaEta.theta_36a
