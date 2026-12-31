/-
  lib/QuintTerm.lean — T46 shared library (G1087h): the summand of θ(z)·θ₂(z) and its factorization along j = k + 2m = 3t + s.

  Exponent functions ℤ → ℕ (defined by cases, with cast lemmas c_*):
    sqN k = k²,  prN m = m(m+1),  A₀ t = t(3t+2),  A₁ t = (3t+1)(t+1),  A₂ t = 3t²+6t+4,
    B₀ m = 2m(3m+1),  B₁ m = 2m(3m−1),  B₂ m = 6m(m−1)
  F ω P k m = (−1)^{k+m} ω(k+2m) P^{k² + 2m(m+1)}   (ω any weight, e.g. zʲ, j, 1)
    fac0/fac1/fac2   F(3t+s − 2(m+t), m+t) = (−1)^s ω(3t+s) P^{A_s t} · (−1)^m P^{B_s m}     (s = 0, 1, 2)
  (the regrouping behind the quintuple product / agent1 27a-eta). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ZPow
import lib.LinCombZ

namespace LibQuintTerm
open DetChain LibRing LibSum LibSemi LibInt LibZPow

def sqN : Int → Nat
  | Int.ofNat n => n * n
  | Int.negSucc n => (n + 1) * (n + 1)
def prN : Int → Nat
  | Int.ofNat n => n * (n + 1)
  | Int.negSucc n => (n + 1) * n
def A0 : Int → Nat
  | Int.ofNat n => n * (3 * n + 2)
  | Int.negSucc n => (n + 1) * (3 * n + 1)
def A1 : Int → Nat
  | Int.ofNat n => (3 * n + 1) * (n + 1)
  | Int.negSucc n => (3 * n + 2) * n
def A2 : Int → Nat
  | Int.ofNat n => 3 * n * n + 6 * n + 4
  | Int.negSucc n => 3 * n * n + 1
def B0 : Int → Nat
  | Int.ofNat n => 2 * n * (3 * n + 1)
  | Int.negSucc n => 2 * (n + 1) * (3 * n + 2)
def B1 : Int → Nat
  | Int.ofNat 0 => 0
  | Int.ofNat (n + 1) => 2 * (n + 1) * (3 * n + 2)
  | Int.negSucc n => 2 * (n + 1) * (3 * n + 4)
def B2 : Int → Nat
  | Int.ofNat 0 => 0
  | Int.ofNat (n + 1) => 6 * (n + 1) * n
  | Int.negSucc n => 6 * (n + 1) * (n + 2)

theorem c_sqN : ∀ k : Int, Int.ofNat (sqN k) = k * k
  | Int.ofNat n => rfl
  | Int.negSucc n => by show Int.ofNat (n + 1) * Int.ofNat (n + 1) = -(Int.ofNat n + 1) * -(Int.ofNat n + 1); show (Int.ofNat n + 1) * (Int.ofNat n + 1) = _; lib_int
theorem c_prN : ∀ m : Int, Int.ofNat (prN m) = m * (m + 1)
  | Int.ofNat n => rfl
  | Int.negSucc n => by show Int.ofNat (n + 1) * Int.ofNat n = -(Int.ofNat n + 1) * (-(Int.ofNat n + 1) + 1); show (Int.ofNat n + 1) * Int.ofNat n = _; lib_int
theorem c_A0 : ∀ t : Int, Int.ofNat (A0 t) = t * (3 * t + 2)
  | Int.ofNat n => by show Int.ofNat n * (3 * Int.ofNat n + 2) = _; rfl
  | Int.negSucc n => by show (Int.ofNat n + 1) * (3 * Int.ofNat n + 1) = -(Int.ofNat n + 1) * (3 * -(Int.ofNat n + 1) + 2); lib_int
theorem c_A1 : ∀ t : Int, Int.ofNat (A1 t) = (3 * t + 1) * (t + 1)
  | Int.ofNat n => by show (3 * Int.ofNat n + 1) * (Int.ofNat n + 1) = _; rfl
  | Int.negSucc n => by show (3 * Int.ofNat n + 2) * Int.ofNat n = (3 * -(Int.ofNat n + 1) + 1) * (-(Int.ofNat n + 1) + 1); lib_int
theorem c_A2 : ∀ t : Int, Int.ofNat (A2 t) = 3 * t * t + 6 * t + 4
  | Int.ofNat n => by show 3 * Int.ofNat n * Int.ofNat n + 6 * Int.ofNat n + 4 = _; rfl
  | Int.negSucc n => by show 3 * Int.ofNat n * Int.ofNat n + 1 = 3 * -(Int.ofNat n + 1) * -(Int.ofNat n + 1) + 6 * -(Int.ofNat n + 1) + 4; lib_int
theorem c_B0 : ∀ m : Int, Int.ofNat (B0 m) = 2 * m * (3 * m + 1)
  | Int.ofNat n => by show 2 * Int.ofNat n * (3 * Int.ofNat n + 1) = _; rfl
  | Int.negSucc n => by show 2 * (Int.ofNat n + 1) * (3 * Int.ofNat n + 2) = 2 * -(Int.ofNat n + 1) * (3 * -(Int.ofNat n + 1) + 1); lib_int
theorem c_B1 : ∀ m : Int, Int.ofNat (B1 m) = 2 * m * (3 * m - 1)
  | Int.ofNat 0 => by show (0 : Int) = 2 * 0 * (3 * 0 - 1); lib_int
  | Int.ofNat (n + 1) => by show 2 * (Int.ofNat n + 1) * (3 * Int.ofNat n + 2) = 2 * (Int.ofNat n + 1) * (3 * (Int.ofNat n + 1) - 1); lib_int
  | Int.negSucc n => by show 2 * (Int.ofNat n + 1) * (3 * Int.ofNat n + 4) = 2 * -(Int.ofNat n + 1) * (3 * -(Int.ofNat n + 1) - 1); lib_int
theorem c_B2 : ∀ m : Int, Int.ofNat (B2 m) = 6 * m * (m - 1)
  | Int.ofNat 0 => by show (0 : Int) = 6 * 0 * (0 - 1); lib_int
  | Int.ofNat (n + 1) => by show 6 * (Int.ofNat n + 1) * Int.ofNat n = 6 * (Int.ofNat n + 1) * (Int.ofNat n + 1 - 1); lib_int
  | Int.negSucc n => by show 6 * (Int.ofNat n + 1) * (Int.ofNat n + 2) = 6 * -(Int.ofNat n + 1) * (-(Int.ofNat n + 1) - 1); lib_int

theorem nat_eq (a b : Nat) (h : Int.ofNat a = Int.ofNat b) : a = b := Int.ofNat.inj h

theorem e0 (t m : Int) : sqN (t + 0 - 2 * m) + 2 * prN (m + t) = A0 t + B0 m := by
  apply nat_eq
  show Int.ofNat (sqN (t + 0 - 2 * m)) + 2 * Int.ofNat (prN (m + t)) = Int.ofNat (A0 t) + Int.ofNat (B0 m)
  rw [c_sqN, c_prN, c_A0, c_B0]; lib_int
theorem e1 (t m : Int) : sqN (t + 1 - 2 * m) + 2 * prN (m + t) = A1 t + B1 m := by
  apply nat_eq
  show Int.ofNat (sqN (t + 1 - 2 * m)) + 2 * Int.ofNat (prN (m + t)) = Int.ofNat (A1 t) + Int.ofNat (B1 m)
  rw [c_sqN, c_prN, c_A1, c_B1]; lib_int
theorem e2 (t m : Int) : sqN (t + 2 - 2 * m) + 2 * prN (m + t) = A2 t + B2 m := by
  apply nat_eq
  show Int.ofNat (sqN (t + 2 - 2 * m)) + 2 * Int.ofNat (prN (m + t)) = Int.ofNat (A2 t) + Int.ofNat (B2 m)
  rw [c_sqN, c_prN, c_A2, c_B2]; lib_int

section Fac
variable {R : Type} (K : CRing R) (om : Int → R) (P : R)

/-- the summand (−1)^{k+m} ω(k+2m) P^{k²+2m(m+1)} -/
def F (k m : Int) : R :=
  K.mul (K.mul (sg K k) (sg K m)) (K.mul (om (k + 2 * m)) (pw K P (sqN k + 2 * prN m)))

theorem fac_gen (s : Int) (A B : Int → Nat) (hAB : ∀ t m, sqN (t + s - 2 * m) + 2 * prN (m + t) = A t + B m) (t m : Int) :
    F K om P (3 * t + s - 2 * (m + t)) (m + t)
      = K.mul (K.mul (sg K s) (K.mul (om (3 * t + s)) (pw K P (A t)))) (K.mul (sg K m) (pw K P (B m))) := by
  unfold F
  rw [show 3 * t + s - 2 * (m + t) = t + s - 2 * m by lib_int, show t + s - 2 * m + 2 * (m + t) = 3 * t + s by lib_int, hAB,
    LibLucasDbl.pw_add' K P (A t) (B m)]
  rw [show t + s - 2 * m = (t + s) + (-m + -m) by lib_int, sg_add, sg_two, sg_add, sg_add K m t]
  have ht := sg_sq K t
  lib_lcz K [ht] [K.mul (K.mul (sg K s) (sg K m)) (K.mul (om (3 * t + s)) (K.mul (pw K P (A t)) (pw K P (B m))))]

theorem fac0 (t m : Int) : F K om P (3 * t + 0 - 2 * (m + t)) (m + t)
    = K.mul (K.mul (sg K 0) (K.mul (om (3 * t + 0)) (pw K P (A0 t)))) (K.mul (sg K m) (pw K P (B0 m))) :=
  fac_gen K om P 0 A0 B0 e0 t m
theorem fac1 (t m : Int) : F K om P (3 * t + 1 - 2 * (m + t)) (m + t)
    = K.mul (K.mul (sg K 1) (K.mul (om (3 * t + 1)) (pw K P (A1 t)))) (K.mul (sg K m) (pw K P (B1 m))) :=
  fac_gen K om P 1 A1 B1 e1 t m
theorem fac2 (t m : Int) : F K om P (3 * t + 2 - 2 * (m + t)) (m + t)
    = K.mul (K.mul (sg K 2) (K.mul (om (3 * t + 2)) (pw K P (A2 t)))) (K.mul (sg K m) (pw K P (B2 m))) :=
  fac_gen K om P 2 A2 B2 e2 t m

end Fac

end LibQuintTerm

#print axioms LibQuintTerm.c_sqN
#print axioms LibQuintTerm.c_A2
#print axioms LibQuintTerm.c_B1
#print axioms LibQuintTerm.c_B2
#print axioms LibQuintTerm.e2
#print axioms LibQuintTerm.fac_gen
#print axioms LibQuintTerm.fac2

#print axioms LibQuintTerm.c_prN
#print axioms LibQuintTerm.c_A0
#print axioms LibQuintTerm.c_A1
#print axioms LibQuintTerm.c_B0
#print axioms LibQuintTerm.nat_eq
#print axioms LibQuintTerm.e0
#print axioms LibQuintTerm.e1
#print axioms LibQuintTerm.fac0
#print axioms LibQuintTerm.fac1
