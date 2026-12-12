/-
  lib/EulerFin.lean — T46 shared library: finite Euler products (any commutative ring K).
  For a completely multiplicative χ : Nat → K (χ(1) = 1, χ(mn) = χ(m)χ(n)) and a list of primes ps,
    Π_{p ∈ ps} Σ_{e<E} χ(p)^e = Σ_{n ∈ N(ps, E)} χ(n),   N(ps, E) = all Π p_i^(e_i) with e_i < E (as a list).
    gsum x E                 Σ_{e<E} x^e
    nums ps E                the list N(ps, E)
    sum_flatMap              Σ over a flatMap = Σ of the inner sums
    chi_pow                  χ(p^e) = χ(p)^e
    euler_fin                the finite Euler product identity
    nums_len                 |N(ps, E)| = E^|ps|
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.GeomCauchy

namespace LibEulerFin
open DetChain LibRing LibSemi LibSum

variable {R : Type} (K : CRing R)

/-- Σ_{e<E} x^e. -/
def gsum (x : R) (E : Nat) : R := sum (toSemi K) (fun e => LibGeomCauchy.pw K x e) (rng E)

/-- Π_{p ∈ ps} Σ_{e<E} χ(p)^e. -/
def eprod (χ : Nat → R) (E : Nat) : List Nat → R
  | [] => K.one
  | p :: ps => K.mul (gsum K (χ p) E) (eprod χ E ps)

/-- N(ps, E): all products Π p_i^(e_i) with e_i < E. -/
def nums (E : Nat) : List Nat → List Nat
  | [] => [1]
  | p :: ps => (rng E).flatMap (fun e => (nums E ps).map (fun m => p ^ e * m))

theorem sum_flatMap {A B : Type} (f : B → R) (g : A → List B) : ∀ l : List A,
    sum (toSemi K) f (l.flatMap g) = sum (toSemi K) (fun a => sum (toSemi K) f (g a)) l
  | [] => rfl
  | a :: l => by
    show sum (toSemi K) f (g a ++ l.flatMap g) = K.add (sum (toSemi K) f (g a)) (sum (toSemi K) (fun a => sum (toSemi K) f (g a)) l)
    rw [sum_append, sum_flatMap f g l]; rfl

theorem chi_pow (χ : Nat → R) (h1 : χ 1 = K.one) (hm : ∀ a b, χ (a * b) = K.mul (χ a) (χ b)) (p : Nat) :
    ∀ e, χ (p ^ e) = LibGeomCauchy.pw K (χ p) e
  | 0 => h1
  | e + 1 => by
    show χ (p ^ e * p) = K.mul (LibGeomCauchy.pw K (χ p) e) (χ p)
    rw [hm, chi_pow χ h1 hm p e]

/-- **Finite Euler product**: Π_{p ∈ ps} Σ_{e<E} χ(p)^e = Σ_{n ∈ N(ps, E)} χ(n). -/
theorem euler_fin (χ : Nat → R) (h1 : χ 1 = K.one) (hm : ∀ a b, χ (a * b) = K.mul (χ a) (χ b)) (E : Nat) :
    ∀ ps : List Nat, eprod K χ E ps = sum (toSemi K) χ (nums E ps)
  | [] => by show K.one = K.add (χ 1) K.zero; rw [h1]; lib_ring
  | p :: ps => by
    show K.mul (gsum K (χ p) E) (eprod K χ E ps)
      = sum (toSemi K) χ ((rng E).flatMap (fun e => (nums E ps).map (fun m => p ^ e * m)))
    rw [sum_flatMap, euler_fin χ h1 hm E ps]
    unfold gsum
    refine (sum_mul (toSemi K) (sum (toSemi K) χ (nums E ps)) (fun e => LibGeomCauchy.pw K (χ p) e) (rng E)).trans ?_
    apply sum_ext (toSemi K); intro e
    rw [sum_map]
    refine (mul_sum (toSemi K) (LibGeomCauchy.pw K (χ p) e) χ (nums E ps)).trans ?_
    apply sum_ext (toSemi K); intro m
    show K.mul (LibGeomCauchy.pw K (χ p) e) (χ m) = χ (p ^ e * m)
    rw [hm, chi_pow K χ h1 hm p e]

theorem len_app {A : Type} : ∀ l m : List A, (l ++ m).length = l.length + m.length
  | [], m => (Nat.zero_add _).symm
  | a :: l, m => by
    show (l ++ m).length + 1 = (l.length + 1) + m.length
    rw [len_app l m, Nat.add_right_comm]

theorem len_map {A B : Type} (g : A → B) : ∀ l : List A, (l.map g).length = l.length
  | [] => rfl
  | _ :: l => by show (l.map g).length + 1 = l.length + 1; rw [len_map g l]

theorem len_rng : ∀ n, (rng n).length = n
  | 0 => rfl
  | n + 1 => by
    show (rng n ++ [n]).length = n + 1
    rw [len_app, len_rng n]; rfl

theorem len_flatMap {A B : Type} (g : A → List B) (k : Nat) (hg : ∀ a, (g a).length = k) : ∀ l : List A,
    (l.flatMap g).length = l.length * k
  | [] => (Nat.zero_mul k).symm
  | a :: l => by
    show (g a ++ l.flatMap g).length = (l.length + 1) * k
    rw [len_app, hg a, len_flatMap g k hg l, Nat.succ_mul, Nat.add_comm]

/-- |N(ps, E)| = E^|ps|. -/
theorem nums_len (E : Nat) : ∀ ps : List Nat, (nums E ps).length = E ^ ps.length
  | [] => rfl
  | p :: ps => by
    show ((rng E).flatMap (fun e => (nums E ps).map (fun m => p ^ e * m))).length = E ^ ps.length * E
    rw [len_flatMap _ (E ^ ps.length) (fun e => by rw [len_map, nums_len E ps]), len_rng, Nat.mul_comm]

end LibEulerFin

#print axioms LibEulerFin.sum_flatMap
#print axioms LibEulerFin.chi_pow
#print axioms LibEulerFin.euler_fin
#print axioms LibEulerFin.len_app
#print axioms LibEulerFin.len_map
#print axioms LibEulerFin.len_rng
#print axioms LibEulerFin.len_flatMap
#print axioms LibEulerFin.nums_len
