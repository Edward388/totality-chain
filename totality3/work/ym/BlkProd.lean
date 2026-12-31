/-
  ym/BlkProd — T45, CL1-b3 (Band0, the change of the loss in β, step 47m-17l15d3): the inequality of Poincaré on a block of n^m points, one direction after the other.
    Bk n I N E   a sum I over a block with N points and an energy E, with (I h)² ≤ N I h² and N I h² ≤ (I h)² + n² N E h
    pt           one point
    up           **if Bk holds for the block B it holds for n copies of B, with the energy Σ_i I (F_(i+1) − F_i)² + Σ_i E F_i** and the same factor n²
    b4           **so on n⁴ points n⁴ Σ F² ≤ (Σ F)² + n⁶ (Σ of the squares of the differences in the four directions)**
  This is the inequality on one block of side n for ym/NashSeq.  The sum over the blocks of the box, and the operator of the averages, are not here.  DefClos.FamB, Band0 and T45 stay open.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.PoinLine

namespace BlkProd

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec PoinLine
open SU2Char (cN)
open ScaleSys (cn_0 sN)

/-- **a block** -/
structure Bk (n : Nat) {B : Type} (I : (B → Q) → Q) (N : Q) (E : (B → Q) → Q) : Prop where
  cg : ∀ f g : B → Q, (∀ b, f b = g b) → I f = I g
  ad : ∀ f g : B → Q, I (fun b => ratR.add (f b) (g b)) = ratR.add (I f) (I g)
  ng : ∀ f : B → Q, I (fun b => ratR.neg (f b)) = ratR.neg (I f)
  nn : ∀ f : B → Q, (∀ b, ratO.le ratR.zero (f b)) → ratO.le ratR.zero (I f)
  N0 : ratO.le ratR.zero N
  cs : ∀ f : B → Q, ratO.le (sq (I f)) (ratR.mul N (I (fun b => sq (f b))))
  po : ∀ f : B → Q, ratO.le (ratR.mul N (I (fun b => sq (f b)))) (ratR.add (sq (I f)) (ratR.mul (ratR.mul (sq (cN ratR n)) N) (E f)))

/-- one point -/
theorem pt (n : Nat) : Bk n (fun f : Unit → Q => f ()) ratR.one (fun _ => ratR.zero) where
  cg := fun _ _ h => h ()
  ad := fun _ _ => rfl
  ng := fun _ => rfl
  nn := fun _ h => h ()
  N0 := LimLe.one_pos.1
  cs := fun f => R2aAbs.leq ratR ratO _ _ (ratR.one_mul _).symm
  po := fun f => R2aAbs.leq ratR ratO _ _ (by
    show ratR.mul ratR.one (sq (f ())) = ratR.add (sq (f ())) (ratR.mul (ratR.mul (sq (cN ratR n)) ratR.one) ratR.zero)
    generalize sq (cN ratR n) = c
    generalize sq (f ()) = x
    lib_ring)

theorem s_ad (f g : Nat → Q) : ∀ n, sN (fun i => ratR.add (f i) (g i)) n = ratR.add (sN f n) (sN g n)
  | 0 => by
    show ratR.zero = ratR.add ratR.zero ratR.zero
    lib_ring
  | n + 1 => by
    show ratR.add (sN (fun i => ratR.add (f i) (g i)) n) (ratR.add (f n) (g n)) = ratR.add (ratR.add (sN f n) (f n)) (ratR.add (sN g n) (g n))
    rw [s_ad f g n]
    lib_ring
theorem s_m (c : Q) (f : Nat → Q) : ∀ n, sN (fun i => ratR.mul c (f i)) n = ratR.mul c (sN f n)
  | 0 => by
    show ratR.zero = ratR.mul c ratR.zero
    lib_ring
  | n + 1 => by
    show ratR.add (sN (fun i => ratR.mul c (f i)) n) (ratR.mul c (f n)) = ratR.mul c (ratR.add (sN f n) (f n))
    rw [s_m c f n]
    lib_ring
theorem s_n (f : Nat → Q) : ∀ n, sN (fun i => ratR.neg (f i)) n = ratR.neg (sN f n)
  | 0 => by
    show ratR.zero = ratR.neg ratR.zero
    lib_ring
  | n + 1 => by
    show ratR.add (sN (fun i => ratR.neg (f i)) n) (ratR.neg (f n)) = ratR.neg (ratR.add (sN f n) (f n))
    rw [s_n f n]
    lib_ring

section
variable (n : Nat) {B : Type} (I : (B → Q) → Q) (N : Q) (E : (B → Q) → Q)

/-- the sum over n copies -/
def Iu (F : Nat × B → Q) : Q := sN (fun i => I (fun b => F (i, b))) n
/-- the energy of n copies -/
def Eu (F : Nat × B → Q) : Q := ratR.add (sN (fun i => I (fun b => sq (sb (F (i + 1, b)) (F (i, b))))) n) (sN (fun i => E (fun b => F (i, b))) n)

variable (h : Bk n I N E)

include h in
theorem i_sb (f g : B → Q) : I (fun b => sb (f b) (g b)) = sb (I f) (I g) := by
  have a := h.ad f (fun b => ratR.neg (g b))
  rw [h.ng] at a
  exact a

include h in
/-- **one direction more** -/
theorem up : Bk n (Iu n I) (ratR.mul (cN ratR n) N) (Eu n I E) where
  cg := fun _ _ e => s_cg _ _ n (fun i _ => h.cg _ _ (fun b => e (i, b)))
  ad := fun F G => (s_cg _ _ n (fun i _ => h.ad (fun b => F (i, b)) (fun b => G (i, b)))).trans (s_ad _ _ n)
  ng := fun F => (s_cg _ _ n (fun i _ => h.ng (fun b => F (i, b)))).trans (s_n _ n)
  nn := fun F k => s_0 _ (fun i => h.nn _ (fun b => k (i, b))) n
  N0 := ratO.mul_nonneg _ _ (cn_0 n) h.N0
  cs := fun F => by
    have a := cs (fun i => I (fun b => F (i, b))) n
    have b := s_mo (fun i => sq (I (fun b => F (i, b)))) (fun i => ratR.mul N (I (fun b => sq (F (i, b))))) n (fun i _ => h.cs (fun b => F (i, b)))
    rw [s_m] at b
    refine ratO.le_trans _ _ _ a ?_
    refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (cn_0 n) (to_sub ratR ratO _ _ b)) ?_
    show ratR.add (ratR.mul (ratR.mul (cN ratR n) N) (sN (fun i => I (fun b => sq (F (i, b)))) n)) _ = _
    generalize sN (fun i => I (fun b => sq (F (i, b)))) n = x
    generalize sN (fun i => sq (I (fun b => F (i, b)))) n = y
    lib_ring
  po := fun F => by
    have a := line (fun i => I (fun b => F (i, b))) n
    have b := s_mo (fun i => ratR.mul N (I (fun b => sq (F (i, b))))) (fun i => ratR.add (sq (I (fun b => F (i, b)))) (ratR.mul (ratR.mul (sq (cN ratR n)) N) (E (fun b => F (i, b))))) n
      (fun i _ => h.po (fun b => F (i, b)))
    rw [s_ad, s_m, s_m] at b
    have c := s_mo (fun i => sq (dl (fun i => I (fun b => F (i, b))) i)) (fun i => ratR.mul N (I (fun b => sq (sb (F (i + 1, b)) (F (i, b)))))) n (fun i _ => by
      have z := h.cs (fun b => sb (F (i + 1, b)) (F (i, b)))
      rw [i_sb n I N E h] at z
      exact z)
    rw [s_m] at c
    have c0 := cn_0 n
    have q0 : ratO.le ratR.zero (cu n) := ratO.mul_nonneg _ _ c0 (sq0 _)
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ a) (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ c0 (to_sub ratR ratO _ _ b)) (ratO.mul_nonneg _ _ q0 (to_sub ratR ratO _ _ c)))) ?_
    show ratR.add (ratR.add (sq (sN (fun i => I (fun b => F (i, b))) n)) (ratR.mul (ratR.mul (sq (cN ratR n)) (ratR.mul (cN ratR n) N))
      (ratR.add (sN (fun i => I (fun b => sq (sb (F (i + 1, b)) (F (i, b))))) n) (sN (fun i => E (fun b => F (i, b))) n)))) (ratR.neg (ratR.mul (ratR.mul (cN ratR n) N) (sN (fun i => I (fun b => sq (F (i, b)))) n))) = _
    unfold en cu
    generalize sN (fun i => I (fun b => sq (sb (F (i + 1, b)) (F (i, b))))) n = x1
    generalize sN (fun i => E (fun b => F (i, b))) n = x2
    generalize sN (fun i => I (fun b => sq (F (i, b)))) n = x3
    generalize sN (fun i => sq (I (fun b => F (i, b)))) n = x4
    generalize sN (fun i => sq (dl (fun i => I (fun b => F (i, b))) i)) n = x5
    generalize sq (sN (fun i => I (fun b => F (i, b))) n) = x6
    generalize sq (cN ratR n) = s
    generalize cN ratR n = t
    lib_ring
end

/-! ## four directions -/

section
variable (n : Nat)

abbrev B4 : Type := Nat × Nat × Nat × Nat × Unit
def I1 := Iu n (fun f : Unit → Q => f ())
def E1 := Eu n (fun f : Unit → Q => f ()) (fun _ => ratR.zero)
def I2 := Iu n (I1 n)
def E2 := Eu n (I1 n) (E1 n)
def I3 := Iu n (I2 n)
def E3 := Eu n (I2 n) (E2 n)
/-- the sum over the block of side n and its energy -/
def I4 : (B4 → Q) → Q := Iu n (I3 n)
def E4 : (B4 → Q) → Q := Eu n (I3 n) (E3 n)

/-- the number of points -/
def N4 : Q := ratR.mul (cN ratR n) (ratR.mul (cN ratR n) (ratR.mul (cN ratR n) (ratR.mul (cN ratR n) ratR.one)))

/-- **the block of side n in four dimensions** -/
theorem b4 : Bk n (I4 n) (N4 n) (E4 n) := up n _ _ _ (up n _ _ _ (up n _ _ _ (up n _ _ _ (pt n))))
end

end BlkProd
#print axioms BlkProd.pt
#print axioms BlkProd.s_ad
#print axioms BlkProd.s_m
#print axioms BlkProd.s_n
#print axioms BlkProd.i_sb
#print axioms BlkProd.up
#print axioms BlkProd.b4
