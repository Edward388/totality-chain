/-
  lang/HeckeGLn — rung L4g of the LGL statement: Hecke eigen-systems at unramified primes (F = ℚ).
  For a prime p ∤ N and 0 ≤ i ≤ n the double coset K diag(p^(i), 1^(n−i)) K (K = GL_n(ℤ_p)) is the disjoint union of
  the cosets h K, h upper triangular with diagonal p^(e_a) (e ∈ {0,1}, Σ e = i) and h_ab ∈ {0, …, p − 1} for
  a < b with e_a = 1, e_b = 0, all other entries 0. Checked first with std-lib Python for n ≤ 3, p ≤ 3: the number of
  h is the Gaussian binomial [n i]_p, the lattices h ℤ_p^n are distinct, and p ℤ_p^n ⊆ h ℤ_p^n.
  The operator is (T_(p,i) φ)(g) = Σ_h φ(g h_p), h placed at the p-adic component only. Since φ is right
  K(N)-invariant and p ∤ N, any adelic matrix H that is h at p and lies in GL_n(ℤ_ℓ) at ℓ ≠ p gives the same
  value; the statement quantifies over such H (LocalAt).
    LocalAt p c δ x        x ∈ Ẑ has p-component c and ℓ-components δ (ℓ ≠ p): x ≡ c mod p^a, x ≡ δ mod M, N = p^a M
    heckeReps n p i        the matrices h above (lists of rows of naturals)
    IsRepAt n p h H        H ∈ M_n(A_ℚ): real part identity, finite part of entry (a, b) LocalAt p h_ab δ_ab
    heckeSum φ g H r       Σ_(k<r) φ(g H_k)
    HeckeEigen F n N φ     F = ℚ and there are t (p, i) with T_(p,i) φ = t (p, i) φ for all primes p ∤ N + 1
  Lean 4 core plus lang/RegAlg; definitions, no axioms.
-/
import lang.RegAlg

namespace HeckeGLn

open NumField AdeleQ LevelK AutForm Cusp

/-- x ∈ Ẑ has p-component c and every other component δ: for n + 1 = p^a (b + 1) with p ∤ b + 1,
  x n ≡ c (mod p^a) and x n ≡ δ (mod b + 1). -/
def LocalAt (p : Nat) (c δ : Int) (x : Nat → Int) : Prop :=
  ∀ n a b : Nat, n + 1 = p ^ a * (b + 1) → (∀ q, (b + 1) ≠ p * q) →
    (Exists fun u : Int => x n - c = Int.ofNat (p ^ a) * u) ∧ (Exists fun v : Int => x n - δ = Int.ofNat (b + 1) * v)

/-- all 0/1 lists of length n with exactly i ones. -/
def subsets : Nat → Nat → List (List Nat)
  | 0, 0 => [[]]
  | 0, _ + 1 => []
  | n + 1, 0 => (subsets n 0).map (fun e => 0 :: e)
  | n + 1, i + 1 => (subsets n (i + 1)).map (fun e => 0 :: e) ++ (subsets n i).map (fun e => 1 :: e)

/-- the free positions (a, b), a < b, e_a = 1, e_b = 0. -/
def freePos (n : Nat) (e : List Nat) : List (Nat × Nat) :=
  (List.range n).flatMap (fun a => (List.range n).filterMap (fun b =>
    if a < b && nthD 0 e a == 1 && nthD 0 e b == 0 then some (a, b) else none))

/-- all value lists of length k with entries < p. -/
def vals (p : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | k + 1 => (vals p k).flatMap (fun v => (List.range p).map (fun x => x :: v))

/-- the value at (a, b) given the free positions and their values. -/
def lookup (a b : Nat) : List (Nat × Nat) → List Nat → Nat
  | [], _ => 0
  | ab :: ps, vs => List.casesOn (motive := fun _ => Nat) vs 0
      (fun v vs' => if ab.1 == a && ab.2 == b then v else lookup a b ps vs')

/-- the coset representatives h of K diag(p^(i), 1^(n−i)) K / K. -/
def heckeReps (n p i : Nat) : List (List (List Nat)) :=
  (subsets n i).flatMap (fun e => (vals p (freePos n e).length).map (fun v =>
    (List.range n).map (fun a => (List.range n).map (fun b =>
      if a == b then p ^ nthD 0 e a else lookup a b (freePos n e) v))))

/-- H ∈ M_n(A_ℚ) is the representative h at p: real part of entry (a, b) is δ_ab (constant), finite part is
  (0, x) with x LocalAt p h_ab δ_ab. -/
def IsRepAt (F : NF) (n p : Nat) (h : List (List Nat)) (H : MatA) : Prop :=
  ∀ a b : Nat, a < n → b < n →
    RealEq (coord (entA F H a b) 0).1 (LibCauchy.constS (intR LibRat.ratR (if a == b then 1 else 0))) ∧
    (coord (entA F H a b) 0).2.1 = 0 ∧
    LocalAt p (Int.ofNat (nthD 0 (nthD [] h a) b)) (if a == b then 1 else 0) (coord (entA F H a b) 0).2.2

/-- Σ_(k<r) φ(g H_k). -/
def heckeSum (F : NF) (n : Nat) (φ : MatA → Cq) (g : MatA) (H : Nat → MatA) : Nat → Cq
  | 0 => cZero
  | r + 1 => cAdd (heckeSum F n φ g H r) (φ (mmA F n g (H r)))

/-- p is prime. -/
def IsPrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ a b : Nat, p = a * b → a = 1 ∨ b = 1

/-- **Hecke eigen-system away from N + 1**: F = ℚ and complex numbers t p i with
  T_(p,i) φ = t p i · φ for every prime p ∤ N + 1 and 1 ≤ i ≤ n. -/
def HeckeEigen (F : NF) (n N : Nat) (φ : MatA → Cq) (t : Nat → Nat → Cq) : Prop :=
  degZ F.f = 1 ∧ ∀ p i : Nat, IsPrime p → (∀ q, N + 1 ≠ p * q) → 1 ≤ i → i ≤ n →
    ∀ H : Nat → MatA, (∀ k, k < (heckeReps n p i).length → IsRepAt F n p (nthD [] (heckeReps n p i) k) (H k)) →
      ∀ g, InGL F n g → CqEq (heckeSum F n φ g H (heckeReps n p i).length) (LibCxReal.complexQ.mul (t p i) (φ g))

end HeckeGLn

#print axioms HeckeGLn.LocalAt
#print axioms HeckeGLn.subsets
#print axioms HeckeGLn.freePos
#print axioms HeckeGLn.vals
#print axioms HeckeGLn.lookup
#print axioms HeckeGLn.heckeReps
#print axioms HeckeGLn.IsRepAt
#print axioms HeckeGLn.heckeSum
#print axioms HeckeGLn.IsPrime
#print axioms HeckeGLn.HeckeEigen
