/-
  ym/ChiGram — T45, G35 (first piece): for SU(2) = unit quaternions x ∈ R⁴, the crossing kernels of the first two
  non-trivial characters are Gram kernels with coefficient 1:
    chi1_gram   χ₁(g h†) = 2 (x·y)                    = ker of 8 coordinate functions
    chi2_gram   4·(4 (x·y)² − |x|²|y|²)               = Σ_{a,b} (4 x_a x_b − δ_ab |x|²)(4 y_a y_b − δ_ab |y|²)
  (on the unit sphere 4(x·y)² − 1 = U₂(x·y) = χ₂(g h†)), hence reflection positivity of both (rp_nonneg).
  Lean 4 core only, no axioms.
-/
import ym.WilsonGram
import lib.RingTac

namespace ChiGram

open YMChain LinkIntegral

variable {R : Type} (K : DetChain.CRing R)

abbrev Q4 (R : Type) := R × R × R × R

def c0 (x : Q4 R) : R := x.1
def c1 (x : Q4 R) : R := x.2.1
def c2 (x : Q4 R) : R := x.2.2.1
def c3 (x : Q4 R) : R := x.2.2.2
def cs : List (Q4 R → R) := [c0, c1, c2, c3]

def dot4 (x y : Q4 R) : R :=
  K.add (K.mul (c0 x) (c0 y)) (K.add (K.mul (c1 x) (c1 y)) (K.add (K.mul (c2 x) (c2 y)) (K.mul (c3 x) (c3 y))))

/-- Gram list with coefficient 1 from a list of functions -/
def gl (fs : List (Q4 R → R)) : List (R × (Q4 R → R)) := fs.map (fun f => (K.one, f))

theorem ker_gl (x y : Q4 R) : ∀ fs : List (Q4 R → R), ker K (gl K fs) x y = sumK K (fun f => K.mul (f x) (f y)) fs
  | [] => rfl
  | f :: fs => by
    show K.add (K.mul (K.mul K.one (f x)) (f y)) (ker K (gl K fs) x y) = K.add (K.mul (f x) (f y)) (sumK K _ fs)
    rw [ker_gl x y fs, K.one_mul]

theorem allNN_gl (P : Positivity K) : ∀ fs : List (Q4 R → R), AllNN K P (gl K fs)
  | [] => trivial
  | _ :: fs => ⟨by have := P.nn_sq K.one; rw [K.one_mul] at this; exact this, allNN_gl P fs⟩

/-- the 8 functions for χ₁ -/
def L1 : List (Q4 R → R) := cs ++ cs

theorem chi1_gram (x y : Q4 R) : ker K (gl K (L1 (R := R))) x y = K.add (dot4 K x y) (dot4 K x y) := by
  rw [ker_gl]
  show K.add (K.mul (c0 x) (c0 y)) (K.add (K.mul (c1 x) (c1 y)) (K.add (K.mul (c2 x) (c2 y)) (K.add (K.mul (c3 x) (c3 y))
    (K.add (K.mul (c0 x) (c0 y)) (K.add (K.mul (c1 x) (c1 y)) (K.add (K.mul (c2 x) (c2 y)) (K.add (K.mul (c3 x) (c3 y))
    K.zero))))))) = _
  unfold dot4; lib_ring

def four : R := K.add (K.add K.one K.one) (K.add K.one K.one)

/-- 4 x_a x_b − δ_ab |x|² -/
def tf (fa fb : Q4 R → R) (d : Bool) (x : Q4 R) : R :=
  cond d (K.add (K.mul (four K) (K.mul (fa x) (fb x))) (K.neg (dot4 K x x))) (K.mul (four K) (K.mul (fa x) (fb x)))

def L2 : List (Q4 R → R) :=
  [tf K c0 c0 true, tf K c0 c1 false, tf K c0 c2 false, tf K c0 c3 false,
   tf K c1 c0 false, tf K c1 c1 true, tf K c1 c2 false, tf K c1 c3 false,
   tf K c2 c0 false, tf K c2 c1 false, tf K c2 c2 true, tf K c2 c3 false,
   tf K c3 c0 false, tf K c3 c1 false, tf K c3 c2 false, tf K c3 c3 true]

theorem chi2_gram (x y : Q4 R) : ker K (gl K (L2 K)) x y =
    K.mul (four K) (K.add (K.mul (four K) (K.mul (dot4 K x y) (dot4 K x y))) (K.neg (K.mul (dot4 K x x) (dot4 K y y)))) := by
  rw [ker_gl]
  simp only [L2, sumK, tf, cond, four, dot4, c0, c1, c2, c3]
  lib_ring

/-- **Reflection positivity of the χ₁ and χ₂ crossing kernels.** -/
theorem chi12_rp (P : Positivity K) (F : Q4 R → R) (xs : List (Q4 R)) :
    P.nn (sumK K (fun x => sumK K (fun y => K.mul (K.mul (F x) (F y)) (K.add (dot4 K x y) (dot4 K x y))) xs) xs) ∧
    P.nn (sumK K (fun x => sumK K (fun y => K.mul (K.mul (F x) (F y)) (K.mul (four K)
      (K.add (K.mul (four K) (K.mul (dot4 K x y) (dot4 K x y))) (K.neg (K.mul (dot4 K x x) (dot4 K y y)))))) xs) xs) := by
  constructor
  · have h := rp_nonneg K P F xs _ (allNN_gl K P (L1 (R := R)))
    rw [sumK_ext K _ _ (fun x => sumK_ext K _ _ (fun y => by rw [chi1_gram K x y]) xs)] at h
    exact h
  · have h := rp_nonneg K P F xs _ (allNN_gl K P (L2 K))
    rw [sumK_ext K _ _ (fun x => sumK_ext K _ _ (fun y => by rw [chi2_gram K x y]) xs)] at h
    exact h

end ChiGram

#print axioms ChiGram.ker_gl
#print axioms ChiGram.allNN_gl
#print axioms ChiGram.chi1_gram
#print axioms ChiGram.chi2_gram
#print axioms ChiGram.chi12_rp
