/-
  lib/acc/AccF2Deg.lean — T46 shared library, P vs NP cell 5' (round 1610, piece (a) of mod3_lower2): polynomials over
  the field F_4 in 0/1 variables. A polynomial is a list of terms (c, S): coefficient c in F_4 and a monomial S, a list
  of variable indices, read on y in {0,1}^ell as c times the product of the bits y_i (i in S). Deg2 ell d g says g agrees
  on {0,1}^ell with such a polynomial whose monomials all have length at most d. Deg2 is closed under constants
  (degree 0), single variables (degree 1), sums, products (degrees add: deg2_mul), powers (deg2_pow), raising the degree
  and pointwise equal changes. This is the characteristic-2 replacement for the +-1 basis of AccFpDeg, which needs 2
  to be invertible.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccZ6Four

namespace LibAccF2Deg
open LibAccF4

/-- bit i of y (false past the end). -/
def gb : List Bool → Nat → Bool
  | [], _ => false
  | b :: _, 0 => b
  | _ :: ys, i + 1 => gb ys i

/-- the monomial S read on y: the product of the bits y_i, i in S, as elements of F_4. -/
def mon (y : List Bool) : List Nat → F4
  | [] => .o
  | i :: S => mul (bf (gb y i)) (mon y S)

abbrev Poly := List (F4 × List Nat)

def evP (y : List Bool) : Poly → F4
  | [] => .z
  | (c, S) :: P => add (mul c (mon y S)) (evP y P)

def lenN : List Nat → Nat
  | [] => 0
  | _ :: S => lenN S + 1

def DegP (d : Nat) : Poly → Prop
  | [] => True
  | (_, S) :: P => lenN S ≤ d ∧ DegP d P

def catN : List Nat → List Nat → List Nat
  | [], T => T
  | i :: S, T => i :: catN S T

def app : Poly → Poly → Poly
  | [], Q => Q
  | t :: P, Q => t :: app P Q

def sc (c : F4) (S : List Nat) : Poly → Poly
  | [] => []
  | (e, T) :: Q => (mul c e, catN S T) :: sc c S Q

def mulP : Poly → Poly → Poly
  | [], _ => []
  | (c, S) :: P, Q => app (sc c S Q) (mulP P Q)

theorem o_mul (x : F4) : mul .o x = x := by cases x <;> rfl
theorem z_add (x : F4) : add .z x = x := rfl
theorem mul4 (a b c e : F4) : mul (mul a e) (mul b c) = mul (mul a b) (mul e c) := by
  cases a <;> cases b <;> cases c <;> cases e <;> rfl

theorem mon_cat (y : List Bool) : ∀ S T, mon y (catN S T) = mul (mon y S) (mon y T)
  | [], T => (o_mul (mon y T)).symm
  | i :: S, T => by
    show mul (bf (gb y i)) (mon y (catN S T)) = mul (mul (bf (gb y i)) (mon y S)) (mon y T)
    rw [mon_cat y S T, mul_assoc]

theorem len_cat : ∀ S T, lenN (catN S T) = lenN S + lenN T
  | [], T => (Nat.zero_add (lenN T)).symm
  | _ :: S, T => by
    show lenN (catN S T) + 1 = lenN S + 1 + lenN T
    rw [len_cat S T, Nat.succ_add]

theorem ev_app (y : List Bool) : ∀ P Q, evP y (app P Q) = add (evP y P) (evP y Q)
  | [], Q => (z_add (evP y Q)).symm
  | (c, S) :: P, Q => by
    show add (mul c (mon y S)) (evP y (app P Q)) = add (add (mul c (mon y S)) (evP y P)) (evP y Q)
    rw [ev_app y P Q, add_assoc]

theorem ev_sc (y : List Bool) (c : F4) (S : List Nat) : ∀ Q, evP y (sc c S Q) = mul (mul c (mon y S)) (evP y Q)
  | [] => (mul_z _).symm
  | (e, T) :: Q => by
    show add (mul (mul c e) (mon y (catN S T))) (evP y (sc c S Q)) =
      mul (mul c (mon y S)) (add (mul e (mon y T)) (evP y Q))
    rw [ev_sc y c S Q, mon_cat, mul_add, mul4]

theorem ev_mulP (y : List Bool) : ∀ P Q, evP y (mulP P Q) = mul (evP y P) (evP y Q)
  | [], _ => rfl
  | (c, S) :: P, Q => by
    show evP y (app (sc c S Q) (mulP P Q)) = mul (add (mul c (mon y S)) (evP y P)) (evP y Q)
    rw [ev_app, ev_sc, ev_mulP y P Q, LibAccZ6Four.add_mul']

theorem deg_app (d : Nat) : ∀ P Q, DegP d P → DegP d Q → DegP d (app P Q)
  | [], _, _, hQ => hQ
  | (_, _) :: P, Q, hP, hQ => ⟨hP.1, deg_app d P Q hP.2 hQ⟩

theorem deg_sc (d e : Nat) (c : F4) (S : List Nat) (hS : lenN S ≤ d) : ∀ Q, DegP e Q → DegP (d + e) (sc c S Q)
  | [], _ => trivial
  | (_, T) :: Q, hQ => ⟨by rw [len_cat]; exact Nat.add_le_add hS hQ.1, deg_sc d e c S hS Q hQ.2⟩

theorem deg_mulP (d e : Nat) : ∀ P Q, DegP d P → DegP e Q → DegP (d + e) (mulP P Q)
  | [], _, _, _ => trivial
  | (c, S) :: P, Q, hP, hQ => deg_app (d + e) _ _ (deg_sc d e c S hP.1 Q hQ) (deg_mulP d e P Q hP.2 hQ)

theorem degP_mono (d n : Nat) : ∀ P, DegP d P → DegP (d + n) P
  | [], _ => trivial
  | (_, _) :: P, hP => ⟨Nat.le_trans hP.1 (Nat.le_add_right d n), degP_mono d n P hP.2⟩

/-- g agrees on {0,1}^ell with an F_4 polynomial of degree at most d. -/
def Deg2 (ell d : Nat) (g : List Bool → F4) : Prop :=
  ∃ P : Poly, DegP d P ∧ ∀ y : List Bool, y.length = ell → evP y P = g y

theorem deg2_const (ell : Nat) (c : F4) : Deg2 ell 0 (fun _ => c) :=
  ⟨[(c, [])], ⟨Nat.le_refl 0, trivial⟩, fun _ _ => by
    show add (mul c .o) .z = c
    rw [add_z, mul_o]⟩

theorem deg2_var (ell i : Nat) : Deg2 ell 1 (fun y => bf (gb y i)) :=
  ⟨[(.o, [i])], ⟨Nat.le_refl 1, trivial⟩, fun y _ => by
    show add (mul .o (mul (bf (gb y i)) .o)) .z = bf (gb y i)
    rw [add_z, o_mul, mul_o]⟩

theorem deg2_add {ell d : Nat} {f g : List Bool → F4} (hf : Deg2 ell d f) (hg : Deg2 ell d g) :
    Deg2 ell d (fun y => add (f y) (g y)) := by
  obtain ⟨P, dP, cP⟩ := hf
  obtain ⟨Q, dQ, cQ⟩ := hg
  exact ⟨app P Q, deg_app d P Q dP dQ, fun y hy => by rw [ev_app, cP y hy, cQ y hy]⟩

theorem deg2_mul {ell d e : Nat} {f g : List Bool → F4} (hf : Deg2 ell d f) (hg : Deg2 ell e g) :
    Deg2 ell (d + e) (fun y => mul (f y) (g y)) := by
  obtain ⟨P, dP, cP⟩ := hf
  obtain ⟨Q, dQ, cQ⟩ := hg
  exact ⟨mulP P Q, deg_mulP d e P Q dP dQ, fun y hy => by rw [ev_mulP, cP y hy, cQ y hy]⟩

theorem deg2_mono {ell d : Nat} {g : List Bool → F4} (h : Deg2 ell d g) (n : Nat) : Deg2 ell (d + n) g := by
  obtain ⟨P, dP, cP⟩ := h
  exact ⟨P, degP_mono d n P dP, cP⟩

theorem deg2_ext {ell d : Nat} {f g : List Bool → F4} (h : ∀ y, y.length = ell → f y = g y) (hf : Deg2 ell d f) :
    Deg2 ell d g := by
  obtain ⟨P, dP, cP⟩ := hf
  exact ⟨P, dP, fun y hy => (cP y hy).trans (h y hy)⟩

def powF (v : F4) : Nat → F4
  | 0 => .o
  | n + 1 => mul (powF v n) v

/-- **powers multiply the degree.** -/
theorem deg2_pow {ell d : Nat} {g : List Bool → F4} (hg : Deg2 ell d g) : ∀ n, Deg2 ell (d * n) (fun y => powF (g y) n)
  | 0 => deg2_const ell .o
  | n + 1 => by
    have h := deg2_mul (deg2_pow hg n) hg
    have e : d * n + d = d * (n + 1) := (Nat.mul_succ d n).symm
    rw [e] at h
    exact h

end LibAccF2Deg

#print axioms LibAccF2Deg.o_mul
#print axioms LibAccF2Deg.mul4
#print axioms LibAccF2Deg.mon_cat
#print axioms LibAccF2Deg.len_cat
#print axioms LibAccF2Deg.ev_app
#print axioms LibAccF2Deg.ev_sc
#print axioms LibAccF2Deg.ev_mulP
#print axioms LibAccF2Deg.deg_app
#print axioms LibAccF2Deg.deg_sc
#print axioms LibAccF2Deg.deg_mulP
#print axioms LibAccF2Deg.degP_mono
#print axioms LibAccF2Deg.deg2_const
#print axioms LibAccF2Deg.deg2_var
#print axioms LibAccF2Deg.deg2_add
#print axioms LibAccF2Deg.deg2_mul
#print axioms LibAccF2Deg.deg2_mono
#print axioms LibAccF2Deg.deg2_ext
#print axioms LibAccF2Deg.deg2_pow
#print axioms LibAccF2Deg.z_add
