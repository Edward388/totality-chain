/-
  lib/ASU2Mom.lean — T46 shared library (G2510–G2512, for agent3 (SU(2) Haar moments, strong-coupling expansions)):
  powers of the trace t in the character basis χ_m = V_m(t, 1) (lib/ASU2):
    pow2 … pow8   t² = χ₂ + χ₀,  t³ = χ₃ + 2χ₁,  t⁴ = χ₄ + 3χ₂ + 2χ₀, …, t⁸ = χ₈ + 7χ₆ + 20χ₄ + 28χ₂ + 14χ₀
                  (the χ₀ coefficients 1, 2, 5, 14 are the Haar moments ∫ t^{2k} = Catalan k)
    ballot        c 0 m = [m = 0],  c (n+1) m = c n (m − 1) + c n (m + 1)    (multiplicity of χ_m in tⁿ)
    catalan       Catalan numbers by Segner's recursion (own list tools sumL, revL, zipM, nthL, allK — no wildcard overlap)
    ballot_cat    c (2k) 0 = Catalan k for k ≤ 12              (decided)
    ballot_zero   c n m = 0 for m > n
    ct, ct_eq     the χ₀ coefficient of χ_i χ_{i+r} (via the Hecke sum H) is [r = 0]   (orthogonality)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ASU2

namespace LibASU2Mom
open LibInt LibAVPoly LibAHeckeRel LibASU2

theorem pow2 (t : Int) : t * t = chi t 2 + chi t 0 := by
  show t * t = t * t - 1 * 1 + 1; lib_int

theorem pow3 (t : Int) : t * t * t = chi t 3 + 2 * chi t 1 := by
  show t * t * t = t * (t * t - 1 * 1) - 1 * t + 2 * t; lib_int

theorem pow4 (t : Int) : t * t * t * t = chi t 4 + 3 * chi t 2 + 2 * chi t 0 := by
  show t * t * t * t = t * (t * (t * t - 1 * 1) - 1 * t) - 1 * (t * t - 1 * 1) + 3 * (t * t - 1 * 1) + 2 * 1
  lib_int

theorem pow6 (t : Int) : t * t * t * t * t * t = chi t 6 + 5 * chi t 4 + 9 * chi t 2 + 5 * chi t 0 := by
  have e2 : chi t 2 = t * t - 1 := by show t * t - 1 * 1 = _; lib_int
  have e3 : chi t 3 = t * t * t - 2 * t := by show t * (t * t - 1 * 1) - 1 * t = _; lib_int
  have e4 : chi t 4 = t * chi t 3 - chi t 2 := by show t * chi t 3 - 1 * chi t 2 = _; lib_int
  have e5 : chi t 5 = t * chi t 4 - chi t 3 := by show t * chi t 4 - 1 * chi t 3 = _; lib_int
  have e6 : chi t 6 = t * chi t 5 - chi t 4 := by show t * chi t 5 - 1 * chi t 4 = _; lib_int
  have e0 : chi t 0 = 1 := rfl
  rw [e6, e5, e4, e3, e2, e0]; lib_int

theorem pow8 (t : Int) : t * t * t * t * t * t * t * t =
    chi t 8 + 7 * chi t 6 + 20 * chi t 4 + 28 * chi t 2 + 14 * chi t 0 := by
  have e2 : chi t 2 = t * t - 1 := by show t * t - 1 * 1 = _; lib_int
  have e3 : chi t 3 = t * t * t - 2 * t := by show t * (t * t - 1 * 1) - 1 * t = _; lib_int
  have r : ∀ m, chi t (m + 2) = t * chi t (m + 1) - chi t m := fun m => by
    show t * chi t (m + 1) - 1 * chi t m = _; lib_int
  have e0 : chi t 0 = 1 := rfl
  rw [r 6, r 5, r 4, r 3, r 2, e3, e2, e0]
  show t * t * t * t * t * t * t * t =
    t * (t * (t * (t * (t * (t * t * t - 2 * t) - (t * t - 1)) - (t * t * t - 2 * t)) -
      (t * (t * t * t - 2 * t) - (t * t - 1))) - (t * (t * (t * t * t - 2 * t) - (t * t - 1)) - (t * t * t - 2 * t))) -
    (t * (t * (t * (t * t * t - 2 * t) - (t * t - 1)) - (t * t * t - 2 * t)) - (t * (t * t * t - 2 * t) - (t * t - 1)))
    + 7 * (t * (t * (t * (t * t * t - 2 * t) - (t * t - 1)) - (t * t * t - 2 * t)) - (t * (t * t * t - 2 * t) - (t * t - 1)))
    + 20 * (t * (t * t * t - 2 * t) - (t * t - 1)) + 28 * (t * t - 1) + 14 * 1
  lib_int

def ballot : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => ballot n 1
  | n + 1, m + 1 => ballot n m + ballot n (m + 2)

def sumL : List Nat → Nat
  | [] => 0
  | a :: L => a + sumL L

def revL : List Nat → List Nat → List Nat
  | [], acc => acc
  | a :: L, acc => revL L (a :: acc)

def zipM : List Nat → List Nat → List Nat
  | [], _ => []
  | _ :: _, [] => []
  | a :: L, b :: M => a * b :: zipM L M

def nthL : List Nat → Nat → Nat
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: L, n + 1 => nthL L n

/-- the list of the first k + 1 Catalan numbers (Segner: C_{k+1} = Σ_{i ≤ k} C_i C_{k−i}). -/
def catL : Nat → List Nat
  | 0 => [1]
  | k + 1 => catL k ++ [sumL (zipM (catL k) (revL (catL k) []))]

def catalan (k : Nat) : Nat := nthL (catL k) k

def allK (P : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => allK P n && P n

theorem ballot_cat : allK (fun k => Nat.beq (ballot (2 * k) 0) (catalan k)) 13 = true := by decide

theorem cat_values : catalan 0 = 1 ∧ catalan 1 = 1 ∧ catalan 2 = 2 ∧ catalan 3 = 5 ∧ catalan 4 = 14 ∧
    catalan 5 = 42 ∧ catalan 12 = 208012 := by decide

theorem ballot_zero : ∀ n m, n < m → ballot n m = 0
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | n + 1, m + 1, h => by
    show ballot n m + ballot n (m + 2) = 0
    have h' : n < m := Nat.lt_of_succ_lt_succ h
    rw [ballot_zero n m h', ballot_zero n (m + 2) (Nat.lt_trans h' (Nat.lt_succ_of_lt (Nat.lt_succ_self m)))]

/-- the χ₀ coefficient of the Hecke sum H t 1 i r = Σ_{l ≤ i} χ_{r + 2(i − l)}. -/
def ct : Nat → Nat → Nat
  | 0, r => if r = 0 then 1 else 0
  | i + 1, r => (if r + 2 * (i + 1) = 0 then 1 else 0) + ct i r

/-- **Orthogonality: the χ₀ coefficient of χ_i χ_{i+r} is [r = 0].** -/
theorem ct_eq : ∀ i r, ct i r = if r = 0 then 1 else 0
  | 0, _ => rfl
  | i + 1, r => by
    show (if r + 2 * (i + 1) = 0 then 1 else 0) + ct i r = _
    have hne : ¬ (r + 2 * (i + 1) = 0) := fun h => Nat.noConfusion h
    rw [LibLeg.ite_f hne, ct_eq i r, Nat.zero_add]

end LibASU2Mom

#print axioms LibASU2Mom.pow2
#print axioms LibASU2Mom.pow3
#print axioms LibASU2Mom.pow4
#print axioms LibASU2Mom.pow6
#print axioms LibASU2Mom.pow8
#print axioms LibASU2Mom.ballot_cat
#print axioms LibASU2Mom.cat_values
#print axioms LibASU2Mom.ballot_zero
#print axioms LibASU2Mom.ct_eq
