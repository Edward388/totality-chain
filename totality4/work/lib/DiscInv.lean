/-
  lib/DiscInv.lean — T46 shared library: invariance of the quadratic and cubic discriminants under x ↦ x + s and
  under scaling (any commutative ring), and the depressed cubic.
    shift2, shift3          coefficients of f(x + s):  ev f (x + s) = ev f_s x
    disc2_shift, disc3_shift      disc(f_s) = disc(f)
    disc2_scale, disc3_scale      disc(λ f) = λ² disc f,  λ⁴ disc f
    disc2_xscale, disc3_xscale    disc(f(λx)) = λ² disc f,  λ⁶ disc f
    disc3_depressed         disc(y³ + p y + q) = −4p³ − 27q²
    depress                 3t = 1 ⇒ f(y − bt) = y³ + p y + q for monic f = x³ + bx² + cx + d
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.DiscRes
import lib.RingZ

namespace LibDiscInv
open DetChain LibRing LibPoly LibDiscRes

variable {R : Type} (K : CRing R)

/-- coefficients of f(x + s) for f = [c, b, a]. -/
def sh2 (a b c s : R) : List R :=
  [K.add (K.add c (K.mul b s)) (K.mul a (K.mul s s)), K.add b (K.mul (castN K 2) (K.mul a s)), a]

/-- coefficients of f(x + s) for f = [d, c, b, a]. -/
def sh3 (a b c d s : R) : List R :=
  [K.add (K.add (K.add d (K.mul c s)) (K.mul b (K.mul s s))) (K.mul a (K.mul s (K.mul s s))),
   K.add (K.add c (K.mul (castN K 2) (K.mul b s))) (K.mul (castN K 3) (K.mul a (K.mul s s))),
   K.add b (K.mul (castN K 3) (K.mul a s)), a]

theorem shift2 (a b c s x : R) : ev K [c, b, a] (K.add x s) = ev K (sh2 K a b c s) x := by
  unfold sh2
  show K.add c (K.mul (K.add x s) (K.add b (K.mul (K.add x s) (K.add a (K.mul (K.add x s) K.zero))))) =
    K.add _ (K.mul x (K.add _ (K.mul x (K.add a (K.mul x K.zero)))))
  lib_ring

theorem shift3 (a b c d s x : R) : ev K [d, c, b, a] (K.add x s) = ev K (sh3 K a b c d s) x := by
  unfold sh3
  show K.add d (K.mul (K.add x s) (K.add c (K.mul (K.add x s) (K.add b (K.mul (K.add x s) (K.add a (K.mul (K.add x s) K.zero))))))) =
    K.add _ (K.mul x (K.add _ (K.mul x (K.add _ (K.mul x (K.add a (K.mul x K.zero)))))))
  lib_ring

/-- **disc2 is shift invariant.** -/
theorem disc2_shift (a b c s : R) :
    disc2 K a (K.add b (K.mul (castN K 2) (K.mul a s))) (K.add (K.add c (K.mul b s)) (K.mul a (K.mul s s)))
      = disc2 K a b c := by
  unfold disc2; lib_ring

/-- **disc3 is shift invariant.** -/
theorem disc3_shift (a b c d s : R) :
    disc3 K a (K.add b (K.mul (castN K 3) (K.mul a s)))
      (K.add (K.add c (K.mul (castN K 2) (K.mul b s))) (K.mul (castN K 3) (K.mul a (K.mul s s))))
      (K.add (K.add (K.add d (K.mul c s)) (K.mul b (K.mul s s))) (K.mul a (K.mul s (K.mul s s))))
      = disc3 K a b c d := by
  unfold disc3; lib_ringz

theorem disc2_scale (l a b c : R) :
    disc2 K (K.mul l a) (K.mul l b) (K.mul l c) = K.mul (K.mul l l) (disc2 K a b c) := by
  unfold disc2; lib_ring

theorem disc3_scale (l a b c d : R) :
    disc3 K (K.mul l a) (K.mul l b) (K.mul l c) (K.mul l d) = K.mul (K.mul (K.mul l l) (K.mul l l)) (disc3 K a b c d) := by
  unfold disc3; lib_ring

theorem disc2_xscale (l a b c : R) :
    disc2 K (K.mul a (K.mul l l)) (K.mul b l) c = K.mul (K.mul l l) (disc2 K a b c) := by
  unfold disc2; lib_ring

theorem disc3_xscale (l a b c d : R) :
    disc3 K (K.mul a (K.mul l (K.mul l l))) (K.mul b (K.mul l l)) (K.mul c l) d
      = K.mul (K.mul (K.mul l l) (K.mul (K.mul l l) (K.mul l l))) (disc3 K a b c d) := by
  unfold disc3; lib_ring

/-- **The depressed cubic.** -/
theorem disc3_depressed (p q : R) :
    disc3 K K.one K.zero p q = K.add (K.neg (K.mul (castN K 4) (K.mul p (K.mul p p)))) (K.neg (K.mul (castN K 27) (K.mul q q))) := by
  unfold disc3; lib_ring

/-- **Depressing a monic cubic** (3t = 1, shift by −bt). -/
theorem depress (b c d t y : R) (ht : K.mul (castN K 3) t = K.one) :
    ev K [d, c, b, K.one] (K.add y (K.neg (K.mul b t)))
      = ev K [K.add (K.add d (K.neg (K.mul c (K.mul b t)))) (K.mul (castN K 2) (K.mul (K.mul b t) (K.mul (K.mul b t) (K.mul b t)))),
              K.add c (K.neg (K.mul b (K.mul b t))), K.zero, K.one] y := by
  rw [shift3]
  unfold sh3
  have e1 : K.add b (K.mul (castN K 3) (K.mul K.one (K.neg (K.mul b t)))) = K.zero := by
    calc K.add b (K.mul (castN K 3) (K.mul K.one (K.neg (K.mul b t))))
        = K.add b (K.neg (K.mul b (K.mul (castN K 3) t))) := by lib_ring
      _ = K.zero := by rw [ht]; lib_ring
  have e2 : K.add (K.add c (K.mul (castN K 2) (K.mul b (K.neg (K.mul b t)))))
      (K.mul (castN K 3) (K.mul K.one (K.mul (K.neg (K.mul b t)) (K.neg (K.mul b t)))))
      = K.add c (K.neg (K.mul b (K.mul b t))) := by
    calc _ = K.add (K.add c (K.neg (K.mul (castN K 2) (K.mul b (K.mul b t)))))
          (K.mul (K.mul b (K.mul b t)) (K.mul (castN K 3) t)) := by lib_ring
      _ = _ := by rw [ht]; lib_ring
  have e3 : K.add (K.add (K.add d (K.mul c (K.neg (K.mul b t)))) (K.mul b (K.mul (K.neg (K.mul b t)) (K.neg (K.mul b t)))))
      (K.mul K.one (K.mul (K.neg (K.mul b t)) (K.mul (K.neg (K.mul b t)) (K.neg (K.mul b t)))))
      = K.add (K.add d (K.neg (K.mul c (K.mul b t)))) (K.mul (castN K 2) (K.mul (K.mul b t) (K.mul (K.mul b t) (K.mul b t)))) := by
    calc _ = K.add (K.add d (K.neg (K.mul c (K.mul b t))))
          (K.add (K.mul (K.mul b (K.mul (K.mul b t) (K.mul b t))) (K.mul (castN K 3) t))
            (K.neg (K.mul (K.mul b t) (K.mul (K.mul b t) (K.mul b t))))) := by rw [ht]; lib_ring
      _ = _ := by lib_ring
  rw [e1, e2, e3]

end LibDiscInv

#print axioms LibDiscInv.shift2
#print axioms LibDiscInv.shift3
#print axioms LibDiscInv.disc2_shift
#print axioms LibDiscInv.disc3_shift
#print axioms LibDiscInv.disc2_scale
#print axioms LibDiscInv.disc3_scale
#print axioms LibDiscInv.disc2_xscale
#print axioms LibDiscInv.disc3_xscale
#print axioms LibDiscInv.disc3_depressed
#print axioms LibDiscInv.depress
