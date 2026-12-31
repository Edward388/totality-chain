/-
  ym/PoinLine — T45, CL1-b3 (Band0, the change of the loss in β, step 47m-17l15d2): the inequality of Poincaré on an interval of n points, with whole numbers.
    sq_e     Σ_(i<n) (f_i − z)² = Σ f² − 2 z Σ f + n z²
    cs       (Σ_(i<n) f_i)² ≤ n Σ f²
    dif      (f_(i+d) − f_i)² ≤ d Σ_(e<i+d) (f_(e+1) − f_e)²
    line     **n Σ_(i<n) f_i² ≤ (Σ_(i<n) f_i)² + n³ Σ_(i<n) (f_(i+1) − f_i)²**
  The last difference leaves the interval, so on a circle cut into intervals every edge is counted once.  This is the inequality in one direction for the averages over blocks which ym/NashSeq needs;
  the four directions are not put together here.  DefClos.FamB, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.ScaleSys

namespace PoinLine

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec
open SU2Char (cN)
open ScaleSys (cn_0 sN)

def sq (x : Q) : Q := ratR.mul x x
def sb (x y : Q) : Q := ratR.add x (ratR.neg y)

theorem sq0 (x : Q) : ratO.le ratR.zero (sq x) := SphPos.sq0 x

theorem s_cg (f g : Nat → Q) : ∀ n, (∀ i, i < n → f i = g i) → sN f n = sN g n
  | 0, _ => rfl
  | n + 1, h => by
    show ratR.add (sN f n) (f n) = ratR.add (sN g n) (g n)
    rw [s_cg f g n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem s_mo (f g : Nat → Q) : ∀ n, (∀ i, i < n → ratO.le (f i) (g i)) → ratO.le (sN f n) (sN g n)
  | 0, _ => ratO.le_refl _
  | n + 1, h => ratO.add_le_add _ _ _ _ (s_mo f g n (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self n))

theorem s_c (c : Q) : ∀ n, sN (fun _ => c) n = ratR.mul (cN ratR n) c
  | 0 => by
    show ratR.zero = ratR.mul ratR.zero c
    lib_ring
  | n + 1 => by
    show ratR.add (sN (fun _ => c) n) c = ratR.mul (ratR.add ratR.one (cN ratR n)) c
    rw [s_c c n]
    lib_ring

theorem s_0 (f : Nat → Q) (h : ∀ i, ratO.le ratR.zero (f i)) : ∀ n, ratO.le ratR.zero (sN f n)
  | 0 => ratO.le_refl _
  | n + 1 => nn_add ratR ratO _ _ (s_0 f h n) (h n)

/-- a sum cut in two -/
theorem s_cut (f : Nat → Q) (i : Nat) : ∀ d, sN f (i + d) = ratR.add (sN f i) (sN (fun e => f (i + e)) d)
  | 0 => by
    show sN f i = ratR.add (sN f i) ratR.zero
    generalize sN f i = x
    lib_ring
  | d + 1 => by
    show ratR.add (sN f (i + d)) (f (i + d)) = ratR.add (sN f i) (ratR.add (sN (fun e => f (i + e)) d) (f (i + d)))
    rw [s_cut f i d]
    lib_ring

section
variable (f : Nat → Q)

/-- **the squares of the distances to z** -/
theorem sq_e (z : Q) : ∀ n, sN (fun i => sq (sb (f i) z)) n =
    ratR.add (sN (fun i => sq (f i)) n) (ratR.add (ratR.neg (ratR.mul (ratR.add z z) (sN f n))) (ratR.mul (cN ratR n) (sq z)))
  | 0 => by
    show ratR.zero = ratR.add ratR.zero (ratR.add (ratR.neg (ratR.mul (ratR.add z z) ratR.zero)) (ratR.mul ratR.zero (sq z)))
    unfold sq
    lib_ring
  | n + 1 => by
    show ratR.add (sN (fun i => sq (sb (f i) z)) n) (sq (sb (f n) z)) = ratR.add (ratR.add (sN (fun i => sq (f i)) n) (sq (f n)))
      (ratR.add (ratR.neg (ratR.mul (ratR.add z z) (ratR.add (sN f n) (f n)))) (ratR.mul (ratR.add ratR.one (cN ratR n)) (sq z)))
    rw [sq_e z n]
    generalize sN (fun i => sq (f i)) n = a
    generalize sN f n = b
    generalize cN ratR n = c
    generalize f n = y
    unfold sq sb
    lib_ring

/-- n Σ f² − (Σ f)² -/
def vr (n : Nat) : Q := sb (ratR.mul (cN ratR n) (sN (fun i => sq (f i)) n)) (sq (sN f n))

theorem vr_s (n : Nat) : vr f (n + 1) = ratR.add (vr f n) (sN (fun i => sq (sb (f i) (f n))) n) := by
  rw [sq_e]
  show sb (ratR.mul (ratR.add ratR.one (cN ratR n)) (ratR.add (sN (fun i => sq (f i)) n) (sq (f n)))) (sq (ratR.add (sN f n) (f n))) = ratR.add (sb (ratR.mul (cN ratR n) (sN (fun i => sq (f i)) n)) (sq (sN f n))) _
  generalize sN (fun i => sq (f i)) n = a
  generalize sN f n = b
  generalize cN ratR n = c
  generalize f n = y
  unfold sq sb
  lib_ring

theorem vr_z : vr f 0 = ratR.zero := by
  show ratR.add (ratR.mul ratR.zero ratR.zero) (ratR.neg (ratR.mul ratR.zero ratR.zero)) = ratR.zero
  lib_ring

theorem vr_0 : ∀ n, ratO.le ratR.zero (vr f n)
  | 0 => R2aAbs.leq ratR ratO _ _ (vr_z f).symm
  | n + 1 => by
    rw [vr_s]
    exact nn_add ratR ratO _ _ (vr_0 n) (s_0 _ (fun i => sq0 _) n)

/-- **the inequality of Cauchy and Schwarz** -/
theorem cs (n : Nat) : ratO.le (sq (sN f n)) (ratR.mul (cN ratR n) (sN (fun i => sq (f i)) n)) := UVRec.of_sub ratR ratO _ _ (vr_0 f n)

/-- the difference along an edge -/
def dl (i : Nat) : Q := sb (f (i + 1)) (f i)

theorem tl (i : Nat) : ∀ d, sb (f (i + d)) (f i) = sN (fun e => dl f (i + e)) d
  | 0 => by
    show ratR.add (f i) (ratR.neg (f i)) = ratR.zero
    exact ratR.add_neg _
  | d + 1 => by
    show sb (f (i + d + 1)) (f i) = ratR.add (sN (fun e => dl f (i + e)) d) (sb (f (i + d + 1)) (f (i + d)))
    rw [← tl i d]
    generalize f (i + d + 1) = a
    generalize f (i + d) = b
    generalize f i = c
    unfold sb
    lib_ring

/-- the energy of the first n edges -/
def en (n : Nat) : Q := sN (fun i => sq (dl f i)) n

theorem en_0 (n : Nat) : ratO.le ratR.zero (en f n) := s_0 _ (fun _ => sq0 _) n

/-- **the difference of two points** -/
theorem dif (i d : Nat) : ratO.le (sq (sb (f (i + d)) (f i))) (ratR.mul (cN ratR d) (en f (i + d))) := by
  rw [tl]
  refine ratO.le_trans _ _ _ (cs (fun e => dl f (i + e)) d) ?_
  have a : en f (i + d) = ratR.add (en f i) (sN (fun e => sq (dl f (i + e))) d) := s_cut _ i d
  rw [a]
  refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (cn_0 d) (en_0 f i)) ?_
  generalize sN (fun e => sq (dl f (i + e))) d = x
  generalize en f i = y
  generalize cN ratR d = c
  lib_ring

theorem ex (n : Nat) : ∀ i, i < n → ∃ d, i + d = n := fun i h => by
  induction h with
  | refl => exact ⟨1, rfl⟩
  | step _ ih =>
    obtain ⟨d, e⟩ := ih
    exact ⟨d + 1, congrArg Nat.succ e⟩

/-- n² times the energy bounds the distances to the last point -/
theorem last (n : Nat) : ratO.le (sN (fun i => sq (sb (f i) (f n))) n) (ratR.mul (sq (cN ratR n)) (en f n)) := by
  refine ratO.le_trans _ _ _ (s_mo _ (fun _ => ratR.mul (cN ratR n) (en f n)) n (fun i hi => ?_)) (R2aAbs.leq ratR ratO _ _ ?_)
  · obtain ⟨d, e⟩ := ex n i hi
    have a := dif f i d
    rw [e] at a
    have s : sq (sb (f i) (f n)) = sq (sb (f n) (f i)) := by
      unfold sq sb
      lib_ring
    show ratO.le (sq (sb (f i) (f n))) (ratR.mul (cN ratR n) (en f n))
    rw [s]
    refine ratO.le_trans _ _ _ a ?_
    have c : cN ratR n = ratR.add (cN ratR i) (cN ratR d) := by
      rw [← e]
      exact SU2Char.cN_add ratR i d
    rw [c]
    refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (cn_0 i) (en_0 f n)) ?_
    lib_ring
  · rw [s_c]
    unfold sq
    lib_ring

/-- n³ -/
def cu (n : Nat) : Q := ratR.mul (cN ratR n) (sq (cN ratR n))

theorem vr_b : ∀ n, ratO.le (vr f n) (ratR.mul (cu n) (en f n))
  | 0 => by
    rw [vr_z]
    exact ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (cn_0 0) (sq0 _)) (en_0 f 0)
  | n + 1 => by
    rw [vr_s]
    have a := vr_b n
    have b := last f n
    have c0 := cn_0 n
    have e0 := en_0 f n
    have q0 : ratO.le ratR.zero (sq (dl f n)) := sq0 _
    have m := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (cn_0 (n + 1)) (sq0 (cN ratR (n + 1)))) q0
    have c2 := ratO.mul_nonneg _ _ (sq0 (cN ratR n)) e0
    have c1 := ratO.mul_nonneg _ _ c0 e0
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ a) (to_sub ratR ratO _ _ b))
      (nn_add ratR ratO _ _ m (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ c2 c2) (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ c1 (nn_add ratR ratO _ _ c1 c1)) e0)))) ?_
    show ratR.add (ratR.mul (ratR.mul (ratR.add ratR.one (cN ratR n)) (sq (ratR.add ratR.one (cN ratR n)))) (ratR.add (en f n) (sq (dl f n)))) _ =
      ratR.add _ (ratR.add (ratR.mul (ratR.mul (ratR.add ratR.one (cN ratR n)) (sq (ratR.add ratR.one (cN ratR n)))) (sq (dl f n))) _)
    unfold cu
    generalize sq (dl f n) = g
    generalize en f n = e
    generalize cN ratR n = c
    generalize vr f n = v
    generalize sN (fun i => sq (sb (f i) (f n))) n = w
    unfold sq
    lib_ring

/-- **the inequality on an interval** -/
theorem line (n : Nat) : ratO.le (ratR.mul (cN ratR n) (sN (fun i => sq (f i)) n)) (ratR.add (sq (sN f n)) (ratR.mul (cu n) (en f n))) := by
  refine of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ (vr_b f n)) ?_
  unfold vr sb
  lib_ring
end

end PoinLine
#print axioms PoinLine.sq0
#print axioms PoinLine.s_cg
#print axioms PoinLine.s_mo
#print axioms PoinLine.s_c
#print axioms PoinLine.s_0
#print axioms PoinLine.s_cut
#print axioms PoinLine.sq_e
#print axioms PoinLine.vr_s
#print axioms PoinLine.vr_z
#print axioms PoinLine.vr_0
#print axioms PoinLine.cs
#print axioms PoinLine.tl
#print axioms PoinLine.en_0
#print axioms PoinLine.dif
#print axioms PoinLine.ex
#print axioms PoinLine.last
#print axioms PoinLine.vr_b
#print axioms PoinLine.line
