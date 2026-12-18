/-
  lang/SCBPrim — SC_MAP step S11-B4c-2c-5: primitive vectors on the product of two Lefschetz strings (the first step
  of the Clebsch–Gordan decomposition: strings m, m′ give strings m + m′ − 2k, k = 0, 1, …). In the coordinates of
  lang/SCBTwo, put
      c(a, b) = (−1)^a · Π_(t=1..a) c_m′(b + t) · Π_(t=1..b) c_m(a + t),     c_m(i) = i (m − i + 1),
  (sgn, pa, pb, cg). Then c_m(j+1) c(j+1, j′) + c_m′(j′+1) c(j, j′+1) = 0 (kill_cg), so the vector v_k supported
  on a + b = k with entries c(a, b) is killed by Λ₂ = Λ ⊗ 1 + 1 ⊗ Λ (prim_k) and has h₂-weight 2k − m − m′ (wt_k):
  a lowest-weight vector for each k.
    sgn, pa, pb, cg, pv, add_succ_l, kill_cg, prim_k, wt_k
  Lean 4 core plus lang/SCBTwo, lang/SCLamSum (lib_int); proofs by hand, no axioms.
-/
import lang.SCBTwo
import lang.SCLamSum

namespace SCBPrim

open SCLam SCBTwo

/-- (−1)^a. -/
def sgn : Nat → Int
  | 0 => 1
  | a + 1 => - sgn a

/-- Π_(t=1..a) c_m′(b + t). -/
def pa (m' : Int) : Nat → Nat → Int
  | 0, _ => 1
  | a + 1, b => cc m' (Int.ofNat (b + 1)) * pa m' a (b + 1)

/-- Π_(t=1..b) c_m(a + t). -/
def pb (m : Int) : Nat → Nat → Int
  | _, 0 => 1
  | a, b + 1 => cc m (Int.ofNat (a + 1)) * pb m (a + 1) b

/-- the coefficient c(a, b). -/
def cg (m m' : Int) (a b : Nat) : Int := sgn a * pa m' a b * pb m a b

/-- the vector v_k supported on a + b = k. -/
def pv (m m' : Int) (k : Nat) (a b : Nat) : Int := cond (Nat.beq (a + b) k) (cg m m' a b) 0

theorem add_succ_l (a : Nat) : ∀ b : Nat, a + 1 + b = a + (b + 1)
  | 0 => rfl
  | b + 1 => congrArg Nat.succ (add_succ_l a b)

/-- **the recursion of the coefficients.** -/
theorem kill_cg (m m' : Int) (j j' : Nat) :
    cc m (Int.ofNat (j + 1)) * cg m m' (j + 1) j' + cc m' (Int.ofNat (j' + 1)) * cg m m' j (j' + 1) = 0 := by
  show cc m (Int.ofNat (j + 1)) * (- sgn j * (cc m' (Int.ofNat (j' + 1)) * pa m' j (j' + 1)) * pb m (j + 1) j')
      + cc m' (Int.ofNat (j' + 1)) * (sgn j * pa m' j (j' + 1) * (cc m (Int.ofNat (j + 1)) * pb m (j + 1) j')) = 0
  lib_int

/-- **Λ₂ kills v_k.** -/
theorem prim_k (m m' : Int) (k j j' : Nat) : Λ2 m m' (pv m m' k) j j' = 0 := by
  show cc m (Int.ofNat (j + 1)) * cond (Nat.beq (j + 1 + j') k) (cg m m' (j + 1) j') 0
      + cc m' (Int.ofNat (j' + 1)) * cond (Nat.beq (j + (j' + 1)) k) (cg m m' j (j' + 1)) 0 = 0
  rw [add_succ_l j j']
  cases Nat.beq (j + (j' + 1)) k with
  | true => exact kill_cg m m' j j'
  | false =>
    show cc m (Int.ofNat (j + 1)) * 0 + cc m' (Int.ofNat (j' + 1)) * 0 = 0
    lib_int

/-- **v_k has h₂-weight 2k − m − m′.** -/
theorem wt_k (m m' : Int) (k j j' : Nat) : h2 m m' (pv m m' k) j j' = (2 * Int.ofNat k - m - m') * pv m m' k j j' := by
  show (2 * Int.ofNat j - m + (2 * Int.ofNat j' - m')) * cond (Nat.beq (j + j') k) (cg m m' j j') 0
    = (2 * Int.ofNat k - m - m') * cond (Nat.beq (j + j') k) (cg m m' j j') 0
  cases h : Nat.beq (j + j') k with
  | true =>
    have e := SCLamSum.beq_eq (j + j') k h
    rw [← e]
    show (2 * Int.ofNat j - m + (2 * Int.ofNat j' - m')) * cg m m' j j'
      = (2 * (Int.ofNat j + Int.ofNat j') - m - m') * cg m m' j j'
    lib_int
  | false =>
    show (2 * Int.ofNat j - m + (2 * Int.ofNat j' - m')) * 0 = (2 * Int.ofNat k - m - m') * 0
    lib_int

end SCBPrim

#print axioms SCBPrim.sgn
#print axioms SCBPrim.pa
#print axioms SCBPrim.pb
#print axioms SCBPrim.cg
#print axioms SCBPrim.pv
#print axioms SCBPrim.add_succ_l
#print axioms SCBPrim.kill_cg
#print axioms SCBPrim.prim_k
#print axioms SCBPrim.wt_k
