/-
  lib/GaugeInt.lean — T46 shared library: counting in finite groups without inverses (lib/GaugeGenus, lib/GaugeCross,
  lib/GaugePunct), and closed formulas for the symmetric group S_3 and the quaternion group Q_8 over the integers.
  The hypotheses are the divided ones, with m_s = |G| / d_s in the ring:
    C  χ_s * χ_s = m_s χ_s,   A  Σ_b χ_s(b a b⁻¹ y) = m_s χ_s(a) χ_s(y),   Q  Σ_a χ_s(a a y) = κ_s χ_s(y)
    S_int, Cr_int, Pu_int   eigenvalues (m_s m_s)^g, κ_s^k, Π_j m_s χ_s(t_j)
    count_int    |G| #{Π [a_i, b_i] Π x_j = 1} = Σ_s d_s² (m_s²)^g Π_j m_s χ_s(t_j)
    cross_int    |G| #{a_1² ... a_k² = 1} = Σ_s d_s² κ_s^k
    s3_genus     6 #{Π_(i ≤ g) [a_i, b_i] = 1 in S_3} = 2 36^g + 4 9^g for every g
    s3_cross     6 #{a_1² ... a_k² = 1 in S_3} = 2 6^k + 4 3^k for every k
    q8_genus     8 #{Π_(i ≤ g) [a_i, b_i] = 1 in Q_8} = 4 64^g + 4 16^g for every g
    q8_cross     8 #{a_1² ... a_k² = 1 in Q_8} = 4 8^k + 4 (-4)^k for every k,
                 with ipw Zs x k the k-th power of x in the integers
  All hypotheses are checked for both groups. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.GaugePunct
import lib.IntRing

namespace LibGaugeInt
open LibSum LibSemi LibGS LibLegSum LibRepOps LibGroupConv LibGauge2DFin LibGaugeGenus LibGaugeCross LibGaugePunct

variable {R : Type} (K : CSemi R) {G : Type} (Gp : Grp G) (els : List G)

section One
variable (f : G → R)

/-- Eigenvalue of a handle. -/
theorem S_int (m : R) (C : ∀ x, conv K Gp els f f x = K.mul m (f x))
    (A : ∀ a y, sum K (fun b => f (Gp.mul (Gp.mul (Gp.mul b a) (Gp.inv b)) y)) els = K.mul m (K.mul (f a) (f y))) :
    ∀ g x, S K Gp els f g x = K.mul (ipw K (K.mul m m) g) (f x)
  | 0, x => (K.one_mul _).symm
  | g + 1, x => by
    show sum K (fun a => sum K (fun b => S K Gp els f g _) els) els = _
    rw [sum_ext K _ _ (fun a => (sum_ext K _ _ (fun b => S_int m C A g _) els).trans (mul_sum K _ _ els).symm) els, ← mul_sum]
    have e : sum K (fun a => sum K (fun b => f (Gp.mul (Gp.mul (Gp.mul a b) (Gp.inv a)) (Gp.mul (Gp.inv b) x))) els) els
        = K.mul (K.mul m m) (f x) := by
      rw [sum_swap, sum_ext K _ _ (fun b => A b (Gp.mul (Gp.inv b) x)) els, ← mul_sum, K.mul_assoc]
      exact congrArg (K.mul m) (C x)
    rw [e]; exact (K.mul_assoc _ _ _).symm

/-- Eigenvalue of a crosscap. -/
theorem Cr_int (k' : R) (Q : ∀ y, sum K (fun a => f (Gp.mul (Gp.mul a a) y)) els = K.mul k' (f y)) :
    ∀ k x, Cr K Gp els f k x = K.mul (ipw K k' k) (f x)
  | 0, x => (K.one_mul _).symm
  | k + 1, x => by
    show sum K (fun a => Cr K Gp els f k _) els = _
    rw [sum_ext K _ _ (fun a => Cr_int k' Q k _) els, ← mul_sum, Q]; exact (K.mul_assoc _ _ _).symm

/-- Product of the eigenvalues of punctures. -/
def pv (m : R) : List G → R
  | [] => K.one
  | t :: ts => K.mul (pv m ts) (K.mul m (f t))

/-- Eigenvalue of punctures. -/
theorem Pu_int (m : R)
    (A : ∀ a y, sum K (fun b => f (Gp.mul (Gp.mul (Gp.mul b a) (Gp.inv b)) y)) els = K.mul m (K.mul (f a) (f y))) :
    ∀ ts x, Pu K Gp els f ts x = K.mul (pv K f m ts) (f x)
  | [], x => (K.one_mul _).symm
  | t :: ts, x => by
    show sum K (fun b => Pu K Gp els f ts _) els = _
    rw [sum_ext K _ _ (fun b => Pu_int m A ts _) els, ← mul_sum]
    have e : sum K (fun b => f (Gp.mul (cj Gp b t) x)) els = K.mul (K.mul m (f t)) (f x) := (A t x).trans (K.mul_assoc _ _ _).symm
    rw [e]; exact (K.mul_assoc _ _ _).symm

end One

section Count
variable [DecidableEq G] {J : Type} (lr : List J) (χ : J → G → R) (d m κ : J → R)
  (C : ∀ s x, conv K Gp els (χ s) (χ s) x = K.mul (m s) (χ s x))
  (A : ∀ s a y, sum K (fun b => χ s (Gp.mul (Gp.mul (Gp.mul b a) (Gp.inv b)) y)) els = K.mul (m s) (K.mul (χ s a) (χ s y)))
  (Q : ∀ s y, sum K (fun a => χ s (Gp.mul (Gp.mul a a) y)) els = K.mul (κ s) (χ s y))
  (reg : ∀ x, sum K (fun s => K.mul (d s) (χ s x)) lr = K.mul (sum K (fun _ => K.one) els) (indK K (decide (x = Gp.one))))

/-- The delta function at the identity. -/
def dlt (x : G) : R := indK K (decide (x = Gp.one))

include C A reg in
/-- **Solutions of Π [a_i, b_i] Π x_j = 1 with x_j in given classes.** -/
theorem count_int (g : Nat) (ts : List G) :
    K.mul (sum K (fun _ => K.one) els) (Pu K Gp els (S K Gp els (dlt K Gp) g) ts Gp.one)
      = sum K (fun s => K.mul (K.mul (d s) (χ s Gp.one)) (K.mul (ipw K (K.mul (m s) (m s)) g) (pv K (χ s) (m s) ts))) lr := by
  have rg : ∀ x, sum K (fun s => K.mul (d s) (χ s x)) lr = K.mul (sum K (fun _ => K.one) els) (dlt K Gp x) := reg
  have e : ∀ x, K.mul (sum K (fun _ => K.one) els) (S K Gp els (dlt K Gp) g x)
      = sum K (fun s => K.mul (K.mul (d s) (ipw K (K.mul (m s) (m s)) g)) (χ s x)) lr := fun x => by
    rw [← S_smul, S_congr K Gp els _ _ (fun x => (rg x).symm) g x, S_sum K Gp els (fun s x => K.mul (d s) (χ s x)) lr g x]
    exact sum_ext K _ _ (fun s => by rw [S_smul, S_int K Gp els (χ s) (m s) (C s) (A s) g x, K.mul_assoc]) lr
  rw [← Pu_smul, Pu_congr K Gp els _ _ e ts,
    Pu_sum K Gp els (fun s x => K.mul (K.mul (d s) (ipw K (K.mul (m s) (m s)) g)) (χ s x)) lr ts]
  exact sum_ext K _ _ (fun s => by
    rw [Pu_smul, Pu_int K Gp els (χ s) (m s) (A s) ts, K.mul_comm (pv K (χ s) (m s) ts), mul4]) lr

include Q reg in
/-- **Solutions of a_1² ... a_k² = 1.** -/
theorem cross_int (k : Nat) : K.mul (sum K (fun _ => K.one) els) (Cr K Gp els (dlt K Gp) k Gp.one)
      = sum K (fun s => K.mul (K.mul (d s) (χ s Gp.one)) (ipw K (κ s) k)) lr := by
  have rg : ∀ x, sum K (fun s => K.mul (d s) (χ s x)) lr = K.mul (sum K (fun _ => K.one) els) (dlt K Gp x) := reg
  rw [← Cr_smul, Cr_congr K Gp els _ _ (fun x => (rg x).symm) k, Cr_sum K Gp els (fun s x => K.mul (d s) (χ s x)) lr k]
  exact sum_ext K _ _ (fun s => by
    rw [Cr_smul, Cr_int K Gp els (χ s) (κ s) (Q s) k, K.mul_comm (ipw K (κ s) k), K.mul_assoc]) lr

end Count

/-! ## The integers -/

/-- The integers as a commutative semiring. -/
def Zs : CSemi Int := toSemi LibInt.intR

theorem ipw_nat (n : Nat) : ∀ k : Nat, ipw Zs (Int.ofNat n) k = ((n ^ k : Nat) : Int)
  | 0 => rfl
  | k + 1 => congrArg (· * Int.ofNat n) (ipw_nat n k)

/-- Three elements, used for rotations and for the characters of S_3. -/
inductive Z3 | z | o | t
  deriving DecidableEq

def Z3.add : Z3 → Z3 → Z3
  | .z, b => b
  | .o, .z => .o
  | .o, .o => .t
  | .o, .t => .z
  | .t, .z => .t
  | .t, .o => .z
  | .t, .t => .o

def Z3.neg : Z3 → Z3
  | .z => .z
  | .o => .t
  | .t => .o

/-- r^k s^e with s r = r⁻¹ s: the symmetric group S_3. -/
def S3 : Grp (Z3 × Bool) where
  mul := fun a b => (a.1.add (cond a.2 b.1.neg b.1), xor a.2 b.2)
  inv := fun a => (cond a.2 a.1 a.1.neg, a.2)
  one := (.z, false)
  assoc := fun ⟨a, b⟩ ⟨c, d⟩ ⟨e, f⟩ => by cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl
  one_mul := fun ⟨a, b⟩ => by cases a <;> cases b <;> rfl
  mul_one := fun ⟨a, b⟩ => by cases a <;> cases b <;> rfl
  inv_mul := fun ⟨a, b⟩ => by cases a <;> cases b <;> rfl
  mul_inv := fun ⟨a, b⟩ => by cases a <;> cases b <;> rfl

def eS3 : List (Z3 × Bool) := [(.z, false), (.o, false), (.t, false), (.z, true), (.o, true), (.t, true)]

/-- Character table of S_3. -/
def cS3 : Z3 → Z3 × Bool → Int
  | .z, _ => 1
  | .o, x => cond x.2 (-1) 1
  | .t, x => cond x.2 0 (match x.1 with | .z => 2 | .o => -1 | .t => -1)

def dS3 : Z3 → Int | .z => 1 | .o => 1 | .t => 2
def mS3 : Z3 → Int | .z => 6 | .o => 6 | .t => 3

theorem s3_C (s : Z3) (x : Z3 × Bool) : conv Zs S3 eS3 (cS3 s) (cS3 s) x = Zs.mul (mS3 s) (cS3 s x) := by
  obtain ⟨a, b⟩ := x; cases s <;> cases a <;> cases b <;> decide

theorem s3_A (s : Z3) (a y : Z3 × Bool) :
    sum Zs (fun b => cS3 s (S3.mul (S3.mul (S3.mul b a) (S3.inv b)) y)) eS3 = Zs.mul (mS3 s) (Zs.mul (cS3 s a) (cS3 s y)) := by
  obtain ⟨a, b⟩ := a; obtain ⟨c, e⟩ := y
  cases s <;> cases a <;> cases b <;> cases c <;> cases e <;> decide

theorem s3_Q (s : Z3) (y : Z3 × Bool) : sum Zs (fun a => cS3 s (S3.mul (S3.mul a a) y)) eS3 = Zs.mul (mS3 s) (cS3 s y) := by
  obtain ⟨a, b⟩ := y; cases s <;> cases a <;> cases b <;> decide

theorem s3_reg (x : Z3 × Bool) : sum Zs (fun s => Zs.mul (dS3 s) (cS3 s x)) [.z, .o, .t]
    = Zs.mul (sum Zs (fun _ => Zs.one) eS3) (indK Zs (decide (x = S3.one))) := by
  obtain ⟨a, b⟩ := x; cases a <;> cases b <;> decide

/-- **S_3, every genus.** -/
theorem s3_genus (g : Nat) : 6 * S Zs S3 eS3 (dlt Zs S3) g S3.one = 2 * ((36 ^ g : Nat) : Int) + 4 * ((9 ^ g : Nat) : Int) := by
  have h := count_int Zs S3 eS3 [.z, .o, .t] cS3 dS3 mS3 s3_C s3_A s3_reg g []
  refine h.trans ?_
  show (1 * 1) * (ipw Zs 36 g * 1) + ((1 * 1) * (ipw Zs 36 g * 1) + ((2 * 2) * (ipw Zs 9 g * 1) + 0)) = _
  rw [show ipw Zs 36 g = ((36 ^ g : Nat) : Int) from ipw_nat 36 g, show ipw Zs 9 g = ((9 ^ g : Nat) : Int) from ipw_nat 9 g]
  generalize ((36 ^ g : Nat) : Int) = a; generalize ((9 ^ g : Nat) : Int) = b
  lib_int

/-- **S_3, every number of crosscaps.** -/
theorem s3_cross (k : Nat) : 6 * Cr Zs S3 eS3 (dlt Zs S3) k S3.one = 2 * ((6 ^ k : Nat) : Int) + 4 * ((3 ^ k : Nat) : Int) := by
  have h := cross_int Zs S3 eS3 [.z, .o, .t] cS3 dS3 mS3 s3_Q s3_reg k
  refine h.trans ?_
  show (1 * 1) * ipw Zs 6 k + ((1 * 1) * ipw Zs 6 k + ((2 * 2) * ipw Zs 3 k + 0)) = _
  rw [show ipw Zs 6 k = ((6 ^ k : Nat) : Int) from ipw_nat 6 k, show ipw Zs 3 k = ((3 ^ k : Nat) : Int) from ipw_nat 3 k]
  generalize ((6 ^ k : Nat) : Int) = a; generalize ((3 ^ k : Nat) : Int) = b
  lib_int

/-- (-1)^s i^a j^b: the quaternion group Q_8. -/
def Q8 : Grp (Bool × Bool × Bool) where
  mul := fun x y => (xor (xor x.1 y.1) (xor (x.2.2 && y.2.1) (xor (x.2.1 && y.2.1) (x.2.2 && y.2.2))), xor x.2.1 y.2.1, xor x.2.2 y.2.2)
  inv := fun x => (xor x.1 (x.2.1 || x.2.2), x.2.1, x.2.2)
  one := (false, false, false)
  assoc := fun ⟨a, b, c⟩ ⟨d, e, f⟩ ⟨g, h, i⟩ => by
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;> cases h <;> cases i <;> rfl
  one_mul := fun ⟨a, b, c⟩ => by cases a <;> cases b <;> cases c <;> rfl
  mul_one := fun ⟨a, b, c⟩ => by cases a <;> cases b <;> cases c <;> rfl
  inv_mul := fun ⟨a, b, c⟩ => by cases a <;> cases b <;> cases c <;> rfl
  mul_inv := fun ⟨a, b, c⟩ => by cases a <;> cases b <;> cases c <;> rfl

def eQ8 : List (Bool × Bool × Bool) :=
  [(false, false, false), (false, false, true), (false, true, false), (false, true, true),
   (true, false, false), (true, false, true), (true, true, false), (true, true, true)]

/-- Character table of Q_8: four characters of degree one and one of degree two. -/
def cQ8 : Option (Bool × Bool) → Bool × Bool × Bool → Int
  | some u, x => cond (xor (u.1 && x.2.1) (u.2 && x.2.2)) (-1) 1
  | none, x => cond (x.2.1 || x.2.2) 0 (cond x.1 (-2) 2)

def lQ8 : List (Option (Bool × Bool)) := [some (false, false), some (false, true), some (true, false), some (true, true), none]
def dQ8 : Option (Bool × Bool) → Int | some _ => 1 | none => 2
def mQ8 : Option (Bool × Bool) → Int | some _ => 8 | none => 4
def kQ8 : Option (Bool × Bool) → Int | some _ => 8 | none => -4

theorem q8_C (s : Option (Bool × Bool)) (x : Bool × Bool × Bool) :
    conv Zs Q8 eQ8 (cQ8 s) (cQ8 s) x = Zs.mul (mQ8 s) (cQ8 s x) := by
  obtain ⟨a, b, c⟩ := x
  match s with
  | none => cases a <;> cases b <;> cases c <;> decide
  | some (u, v) => cases u <;> cases v <;> cases a <;> cases b <;> cases c <;> decide

theorem q8_A (s : Option (Bool × Bool)) (a y : Bool × Bool × Bool) :
    sum Zs (fun b => cQ8 s (Q8.mul (Q8.mul (Q8.mul b a) (Q8.inv b)) y)) eQ8 = Zs.mul (mQ8 s) (Zs.mul (cQ8 s a) (cQ8 s y)) := by
  obtain ⟨a, b, c⟩ := a; obtain ⟨d, e, f⟩ := y
  match s with
  | none => cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide
  | some (u, v) => cases u <;> cases v <;> cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem q8_Q (s : Option (Bool × Bool)) (y : Bool × Bool × Bool) :
    sum Zs (fun a => cQ8 s (Q8.mul (Q8.mul a a) y)) eQ8 = Zs.mul (kQ8 s) (cQ8 s y) := by
  obtain ⟨a, b, c⟩ := y
  match s with
  | none => cases a <;> cases b <;> cases c <;> decide
  | some (u, v) => cases u <;> cases v <;> cases a <;> cases b <;> cases c <;> decide

theorem q8_reg (x : Bool × Bool × Bool) : sum Zs (fun s => Zs.mul (dQ8 s) (cQ8 s x)) lQ8
    = Zs.mul (sum Zs (fun _ => Zs.one) eQ8) (indK Zs (decide (x = Q8.one))) := by
  obtain ⟨a, b, c⟩ := x; cases a <;> cases b <;> cases c <;> decide

/-- **Q_8, every genus.** -/
theorem q8_genus (g : Nat) : 8 * S Zs Q8 eQ8 (dlt Zs Q8) g Q8.one = 4 * ((64 ^ g : Nat) : Int) + 4 * ((16 ^ g : Nat) : Int) := by
  have h := count_int Zs Q8 eQ8 lQ8 cQ8 dQ8 mQ8 q8_C q8_A q8_reg g []
  refine h.trans ?_
  show (1 * 1) * (ipw Zs 64 g * 1) + ((1 * 1) * (ipw Zs 64 g * 1) + ((1 * 1) * (ipw Zs 64 g * 1) + ((1 * 1) * (ipw Zs 64 g * 1)
    + ((2 * 2) * (ipw Zs 16 g * 1) + 0)))) = _
  rw [show ipw Zs 64 g = ((64 ^ g : Nat) : Int) from ipw_nat 64 g, show ipw Zs 16 g = ((16 ^ g : Nat) : Int) from ipw_nat 16 g]
  generalize ((64 ^ g : Nat) : Int) = a; generalize ((16 ^ g : Nat) : Int) = b
  lib_int

/-- **Q_8, every number of crosscaps; the last eigenvalue is negative.** -/
theorem q8_cross (k : Nat) : 8 * Cr Zs Q8 eQ8 (dlt Zs Q8) k Q8.one = 4 * ((8 ^ k : Nat) : Int) + 4 * ipw Zs (-4) k := by
  have h := cross_int Zs Q8 eQ8 lQ8 cQ8 dQ8 kQ8 q8_Q q8_reg k
  refine h.trans ?_
  show (1 * 1) * ipw Zs 8 k + ((1 * 1) * ipw Zs 8 k + ((1 * 1) * ipw Zs 8 k + ((1 * 1) * ipw Zs 8 k + ((2 * 2) * ipw Zs (-4) k + 0)))) = _
  rw [show ipw Zs 8 k = ((8 ^ k : Nat) : Int) from ipw_nat 8 k]
  generalize ((8 ^ k : Nat) : Int) = a; generalize ipw Zs (-4) k = b
  lib_int

end LibGaugeInt

#print axioms LibGaugeInt.S_int
#print axioms LibGaugeInt.Cr_int
#print axioms LibGaugeInt.Pu_int
#print axioms LibGaugeInt.count_int
#print axioms LibGaugeInt.cross_int
#print axioms LibGaugeInt.ipw_nat
#print axioms LibGaugeInt.s3_C
#print axioms LibGaugeInt.s3_A
#print axioms LibGaugeInt.s3_Q
#print axioms LibGaugeInt.s3_reg
#print axioms LibGaugeInt.s3_genus
#print axioms LibGaugeInt.s3_cross
#print axioms LibGaugeInt.q8_C
#print axioms LibGaugeInt.q8_A
#print axioms LibGaugeInt.q8_Q
#print axioms LibGaugeInt.q8_reg
#print axioms LibGaugeInt.q8_genus
#print axioms LibGaugeInt.q8_cross
