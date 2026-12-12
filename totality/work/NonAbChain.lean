/-
  NonAbChain.lean
  Non-abelian reciprocity for S3 (link 73).

  Lean 4 core plus the earlier work/ files (ESChain for `mul1m`, `oneS`, `nth`,
  `primes200`; HeckeChain for `intEq`). Proofs are hand-written terms;
  no omega / simp / ring / decide / norm_num / linarith. Concrete checks use `rfl`.

  S3 is listed as the six permutations of Fin 3. The 2-dimensional
  irreducible character is χ = (fixed points) - 1. The weight-1 form
  η(z)η(23z) = q Π (1-q^n)(1-q^(23n)) has a_p = r_p - 1, where r_p is the
  number of roots of x^3 - x - 1 mod p (the splitting field of that cubic has
  Galois group S3 and discriminant -23).

  Proved here:
    perms_list, fix_values, chi_values      the six permutations, fixed points, χ
    comp_check, inv_check                   composition and inverse are right
    chi_class                               χ(h g h⁻¹) = χ(g) for all 36 pairs
    chi_norm                                Σ χ(g)^2 = 6, i.e. ⟨χ, χ⟩ = 1
    noncomm_bool, noncomm                   στ ≠ τσ
    a23List_eq, a23_values                  coefficients of η(z)η(23z), n ≤ 200
    r_values                                r_p for small p
    ap_eq_rp                                a_p = r_p - 1, primes p < 200, p ≠ 23
    rp_013                                  r_p ∈ {0, 1, 3} for the same p
-/
import HeckeChain

namespace NonAbChain
open FTAChain HeckeChain

/-! ## S3 as the permutations of Fin 3 -/

/-- A map `Fin 3 → Fin 3` given by its values at 0, 1, 2. -/
structure P3 where
  a : Fin 3
  b : Fin 3
  c : Fin 3

def f0 : Fin 3 := ⟨0, Nat.zero_lt_succ 2⟩
def f1 : Fin 3 := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩
def f2 : Fin 3 := ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩

def app (s : P3) (i : Fin 3) : Fin 3 :=
  match i.val with
  | 0 => s.a
  | 1 => s.b
  | _ + 2 => s.c

/-- `(s ∘ t)(i) = s (t i)`. -/
def comp (s t : P3) : P3 := ⟨app s (app t f0), app s (app t f1), app s (app t f2)⟩

def finEq (i j : Fin 3) : Bool := Nat.beq i.val j.val

def p3Eq (s t : P3) : Bool := finEq s.a t.a && finEq s.b t.b && finEq s.c t.c

/-- The preimage of `j` under a permutation. -/
def pre (s : P3) (j : Fin 3) : Fin 3 :=
  match finEq s.a j with
  | true => f0
  | false => match finEq s.b j with
    | true => f1
    | false => f2

def inv (s : P3) : P3 := ⟨pre s f0, pre s f1, pre s f2⟩

def e   : P3 := ⟨f0, f1, f2⟩
def t01 : P3 := ⟨f1, f0, f2⟩
def t02 : P3 := ⟨f2, f1, f0⟩
def t12 : P3 := ⟨f0, f2, f1⟩
def c1  : P3 := ⟨f1, f2, f0⟩
def c2  : P3 := ⟨f2, f0, f1⟩

/-- **The six elements of S3.** -/
def S3 : List P3 := [e, t01, t02, t12, c1, c2]

def vals (s : P3) : List Nat := [s.a.val, s.b.val, s.c.val]

theorem perms_list : S3.map vals =
    [[0, 1, 2], [1, 0, 2], [2, 1, 0], [0, 2, 1], [1, 2, 0], [2, 0, 1]] := rfl

/-- Number of fixed points. -/
def fix (s : P3) : Nat :=
  (match finEq s.a f0 with | true => 1 | false => 0) +
  (match finEq s.b f1 with | true => 1 | false => 0) +
  (match finEq s.c f2 with | true => 1 | false => 0)

/-- The character χ = fixed points - 1. -/
def chi (s : P3) : Int := Int.ofNat (fix s) - 1

theorem fix_values : S3.map fix = [3, 1, 1, 1, 0, 0] := rfl

theorem chi_values : S3.map chi = [2, 0, 0, 0, -1, -1] := rfl

/-- `allL L P` : `P` holds on every element of `L`. -/
def allL {A : Type} (P : A → Bool) : List A → Bool
  | [] => true
  | x :: xs => P x && allL P xs

/-- Every element of S3 is a permutation: `s ∘ s⁻¹ = s⁻¹ ∘ s = e`. -/
theorem inv_check : allL (fun s => p3Eq (comp s (inv s)) e && p3Eq (comp (inv s) s) e) S3 = true :=
  rfl

/-- `anyL L P` : `P` holds on some element of `L`. -/
def anyL {A : Type} (P : A → Bool) : List A → Bool
  | [] => false
  | x :: xs => P x || anyL P xs

/-- S3 is closed under composition: every `s ∘ t` is in the list. -/
theorem comp_check : allL (fun s => allL (fun t =>
    anyL (fun u => p3Eq (comp s t) u) S3) S3) S3 = true := rfl

/-- **χ is a class function**: `χ(h g h⁻¹) = χ(g)` for all 6 × 6 pairs. -/
theorem chi_class : allL (fun g => allL (fun h =>
    intEq (chi (comp (comp h g) (inv h))) (chi g)) S3) S3 = true := rfl

def sumI : List Int → Int
  | [] => 0
  | x :: xs => x + sumI xs

/-- **Σ_g χ(g)^2 = 6 = |S3|**, i.e. ⟨χ, χ⟩ = 1: χ is irreducible. -/
theorem chi_norm : sumI (S3.map (fun g => chi g * chi g)) = 6 := rfl

/-- **S3 is non-abelian** (Bool form). -/
theorem noncomm_bool : p3Eq (comp t01 t12) (comp t12 t01) = false := rfl

/-- **S3 is non-abelian**: `t01 ∘ t12 ≠ t12 ∘ t01` (they send 0 to 1 and 2). -/
theorem noncomm : comp t01 t12 ≠ comp t12 t01 := fun h =>
  have h12 : (1 : Nat) = 2 := congrArg (fun s => s.a.val) h
  succ_ne_zero' 0 (succ_inj' h12).symm

/-! ## η(z) η(23z) -/

/-- Multiply by `Π_{n=1}^{N} (1 - q^n)`. -/
def prodA : Nat → List Int → List Int
  | 0, l => l
  | n + 1, l => prodA n (ESChain.mul1m (n + 1) l)

/-- Multiply by `Π_{n=1}^{N} (1 - q^(23n))`. -/
def prodB : Nat → List Int → List Int
  | 0, l => l
  | n + 1, l => prodB n (ESChain.mul1m (23 * (n + 1)) l)

/-- Coefficients of `q^0, ..., q^(N-1)` of `Π (1-q^n)(1-q^(23n))`. -/
def eta23 (N : Nat) : List Int := prodB N (prodA N (ESChain.oneS N))

/-- Coefficients of q^1, ..., q^200 of `η(z)η(23z) = q Π (1-q^n)(1-q^(23n))`. -/
def a23Table : List Int :=
  [1, -1, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, -1, 1, 1, 1, 0, -1, 0,
   -1, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, -1, -1, 1, 1, -1, 0, 0, 0, -1, 0, 0, 0, 1, 2, 0,
   0, 1, 0, 1, 0, 0, 0, 0, -1, 0, -1, 0, -1, 0, -1, 0, 0, -1, 0, 0, -1, 1, 0, 0, 0, 0, 1, 0, 0, 0,
   0, 0, 1, 1, 0, 0, 0, -1, 0, 0, 2, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 1,
   0, 1, 0, 0, 0, -1, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, -1, 0, 1, 1, 0, 0, 0, 1, -1, 0, 0, 1, -1,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, -1, 0, 0, -2, 0, -1, 0, 0,
   0, 0, 1, 0, -1, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, -1, 0, 0, 1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem a23List_eq : eta23 200 = a23Table := by rfl

/-- `a_n` for `1 ≤ n ≤ 200`. -/
def a23 (n : Nat) : Int := ESChain.nth a23Table (n - 1)

theorem a23_values : a23 1 = 1 ∧ a23 2 = -1 ∧ a23 3 = -1 ∧ a23 6 = 1 ∧ a23 8 = 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## Roots of x^3 - x - 1 mod p -/

/-- `x^3 - x - 1 ≡ 0 (mod p)`, i.e. `x^3 ≡ x + 1`. -/
def isRoot (p x : Nat) : Nat :=
  match Nat.beq ((x * x * x) % p) ((x + 1) % p) with
  | true => 1
  | false => 0

/-- `Σ_{x < k} isRoot p x`. -/
def cntTo (p : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => cntTo p k + isRoot p k

/-- `r_p = #{x mod p : x^3 - x - 1 ≡ 0}`. -/
def r (p : Nat) : Nat := cntTo p p

theorem r_values : r 2 = 0 ∧ r 3 = 0 ∧ r 5 = 1 ∧ r 7 = 1 ∧ r 59 = 3 ∧ r 101 = 3 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The primes below 200 other than 23. -/
def primesNo23 : List Nat := ESChain.primes200.filter (fun p => !(Nat.beq p 23))

theorem primesNo23_length : primesNo23.length = 45 := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
/-- **Non-abelian reciprocity for S3**: for every prime p < 200, p ≠ 23,
    the q^p coefficient of η(z)η(23z) is `r_p - 1`. -/
theorem ap_eq_rp : allL (fun p => intEq (a23 p) (Int.ofNat (r p) - 1)) primesNo23 = true := by rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
/-- For the same p, `r_p ∈ {0, 1, 3}`: there is no p with exactly two roots. -/
theorem rp_013 : allL (fun p => Nat.ble (r p) 3 && !(Nat.beq (r p) 2)) primesNo23 = true := by rfl

end NonAbChain

#print axioms NonAbChain.perms_list
#print axioms NonAbChain.fix_values
#print axioms NonAbChain.chi_values
#print axioms NonAbChain.inv_check
#print axioms NonAbChain.comp_check
#print axioms NonAbChain.chi_class
#print axioms NonAbChain.chi_norm
#print axioms NonAbChain.noncomm_bool
#print axioms NonAbChain.noncomm
#print axioms NonAbChain.a23List_eq
#print axioms NonAbChain.a23_values
#print axioms NonAbChain.r_values
#print axioms NonAbChain.primesNo23_length
#print axioms NonAbChain.ap_eq_rp
#print axioms NonAbChain.rp_013
