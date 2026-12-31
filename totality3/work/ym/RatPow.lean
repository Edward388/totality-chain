/-
  ym/RatPow — T45, CL1-b3 (Band0, region of BandP, step 47m-15ek): **the ratio of the one-link sums to the power of the number of links**.
  The ratio of ym/LinkRat has the form M^k B³ (M g)^k / A³.  If B ≤ A (1 + p), (1 + p)³ ≤ 1 + y, M ≤ 1 + z and M g ≤ 1 + z, it is at most ρ = (1 + y)(1 + z)^k (1 + z)^k, and
    bern     (1 + x)^n ≤ 1 + 2 n x when 2 n x ≤ 1
    pow2     **ρ^N ≤ 2 when 8 N y ≤ 1 and 16 N k z ≤ 1**
  The numbers are not chosen here; BandP, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.LinkRat

namespace RatPow

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (of_cert)
open LinkIntegral (pwR)
open SU2Char (cN)
open LinkSum (pw_ml)
open LinkNear (mn an sb)
open LinkRat (c4)
open GridIt (mm)

theorem o1 : ratO.le ratR.zero ratR.one := RootLow.o1

/-- **the power** -/
theorem bern (x : Q) (x0 : ratO.le ratR.zero x) : ∀ n : Nat, ratO.le (ratR.add (ratR.mul (cN ratR n) x) (ratR.mul (cN ratR n) x)) ratR.one → ratO.le (pwR ratR (ratR.add ratR.one x) n) (ratR.add ratR.one (ratR.add (ratR.mul (cN ratR n) x) (ratR.mul (cN ratR n) x)))
  | 0, _ => R2aAbs.leq ratR ratO _ _ (by
      show ratR.one = ratR.add ratR.one (ratR.add (ratR.mul ratR.zero x) (ratR.mul ratR.zero x))
      lib_ring)
  | n + 1, h => by
    change ratO.le (ratR.add (ratR.mul (ratR.add ratR.one (cN ratR n)) x) (ratR.mul (ratR.add ratR.one (cN ratR n)) x)) ratR.one at h
    have h' : ratO.le (ratR.add (ratR.mul (cN ratR n) x) (ratR.mul (cN ratR n) x)) ratR.one := ratO.le_trans _ _ _ (of_cert ratR ratO _ _ _ (an x0 x0) (by
      generalize cN ratR n = t
      lib_ring)) h
    have q := bern x x0 n h'
    show ratO.le (ratR.mul (pwR ratR (ratR.add ratR.one x) n) (ratR.add ratR.one x)) (ratR.add ratR.one (ratR.add (ratR.mul (ratR.add ratR.one (cN ratR n)) x) (ratR.mul (ratR.add ratR.one (cN ratR n)) x)))
    refine of_cert ratR ratO _ _ _ (an (mn (sb q) (an o1 x0)) (mn x0 (sb h'))) ?_
    generalize cN ratR n = t
    generalize pwR ratR (ratR.add ratR.one x) n = s
    lib_ring

def t5 : Q := ratR.add (cN ratR 4) ratR.one

theorem f5 (x : Q) (x0 : ratO.le ratR.zero x) (n : Nat) (h : ratO.le (ratR.mul (cN ratR 8) (ratR.mul (cN ratR n) x)) ratR.one) : ratO.le (ratR.mul (cN ratR 4) (pwR ratR (ratR.add ratR.one x) n)) t5 := by
  have c8 : cN ratR 8 = ratR.add (cN ratR 4) (cN ratR 4) := SU2Char.cN_add ratR 4 4
  have m := mn (PeakSum.cn n) x0
  rw [c8, c4] at h
  unfold t5
  rw [c4]
  have q := bern x x0 n (ratO.le_trans _ _ _ (of_cert ratR ratO _ _ _ (an (an (an m m) (an m m)) (an m m)) (by
    generalize ratR.mul (cN ratR n) x = t
    lib_ring)) h)
  generalize ratR.mul (cN ratR n) x = t at h q m
  generalize pwR ratR (ratR.add ratR.one x) n = s at q ⊢
  have q' := sb q
  refine of_cert ratR ratO _ _ _ (an (an (an q' q') (an q' q')) (sb h)) ?_
  lib_ring

/-- the bound of the ratio -/
def rho (y z : Q) (k : Nat) : Q := ratR.mul (ratR.add ratR.one y) (ratR.mul (pwR ratR (ratR.add ratR.one z) k) (pwR ratR (ratR.add ratR.one z) k))

theorem rho_0 (y z : Q) (y0 : ratO.le ratR.zero y) (z0 : ratO.le ratR.zero z) (k : Nat) : ratO.le ratR.zero (rho y z k) :=
  mn (an o1 y0) (mn (GapIterR.pw_nn _ (an o1 z0) k) (GapIterR.pw_nn _ (an o1 z0) k))

/-- the ratio is at most ρ -/
theorem le_rho (A B M g p y z : Q) (k : Nat) (A0 : ratO.le ratR.zero A) (B0 : ratO.le ratR.zero B) (M0 : ratO.le ratR.zero M) (g0 : ratO.le ratR.zero g) (p0 : ratO.le ratR.zero p) (z0 : ratO.le ratR.zero z)
    (hB : ratO.le B (ratR.mul A (ratR.add ratR.one p))) (hy : ratO.le (ratR.mul (ratR.mul (ratR.add ratR.one p) (ratR.add ratR.one p)) (ratR.add ratR.one p)) (ratR.add ratR.one y)) (hM : ratO.le M (ratR.add ratR.one z)) (hg : ratO.le (ratR.mul M g) (ratR.add ratR.one z)) :
    ratO.le (ratR.mul (ratR.mul (pwR ratR M k) (ratR.mul (ratR.mul B B) B)) (pwR ratR (ratR.mul M g) k)) (ratR.mul (ratR.mul (ratR.mul A A) A) (rho y z k)) := by
  have m1 := CkMono.pwm M _ M0 hM k
  have m2 := CkMono.pwm _ _ (mn M0 g0) hg k
  have n1 := GapIterR.pw_nn _ (an o1 z0) k
  have n2 := GapIterR.pw_nn _ (mn M0 g0) k
  have a1 := mn A0 (an o1 p0)
  have b3 := mm _ _ _ _ (mn B0 B0) a1 (mm _ _ _ _ B0 a1 hB hB) hB
  have a3 := mn (mn A0 A0) A0
  have b4 : ratO.le (ratR.mul (ratR.mul B B) B) (ratR.mul (ratR.mul (ratR.mul A A) A) (ratR.add ratR.one y)) := by
    refine of_cert ratR ratO _ _ _ (an (sb b3) (mn a3 (sb hy))) ?_
    generalize ratR.add ratR.one y = s
    generalize ratR.add ratR.one p = t
    lib_ring
  have b0 := ratO.le_trans _ _ _ (mn (mn B0 B0) B0) b4
  unfold rho
  refine ratO.le_trans _ _ _ (mm _ _ _ _ (mn (GapIterR.pw_nn _ M0 k) (mn (mn B0 B0) B0)) n1 (mm _ _ _ _ (GapIterR.pw_nn _ M0 k) b0 m1 b4) m2) (R2aAbs.leq ratR ratO _ _ ?_)
  generalize pwR ratR (ratR.add ratR.one z) k = x
  generalize ratR.add ratR.one y = s
  lib_ring

set_option maxRecDepth 100000 in
/-- **the power of the ratio** -/
theorem pow2 (y z : Q) (y0 : ratO.le ratR.zero y) (z0 : ratO.le ratR.zero z) (k N : Nat) (N1 : 1 ≤ N) (hy : ratO.le (ratR.mul (cN ratR 8) (ratR.mul (cN ratR N) y)) ratR.one)
    (hz : ratO.le (ratR.mul (cN ratR 8) (ratR.mul (cN ratR N) (ratR.add (ratR.mul (cN ratR k) z) (ratR.mul (cN ratR k) z)))) ratR.one) : ratO.le (pwR ratR (rho y z k) N) (ratR.add ratR.one ratR.one) := by
  have kz := mn (PeakSum.cn k) z0
  have kz2 := an kz kz
  have a := f5 y y0 N hy
  have b := f5 _ kz2 N hz
  obtain ⟨d, hd⟩ := BasePlain.le_ex 1 N N1
  have c8 : cN ratR 8 = ratR.add (cN ratR 4) (cN ratR 4) := SU2Char.cN_add ratR 4 4
  have cN1 : cN ratR N = ratR.add ratR.one (cN ratR d) := by
    rw [hd, Nat.add_comm]
    rfl
  have h1 : ratO.le (ratR.add (ratR.mul (cN ratR k) z) (ratR.mul (cN ratR k) z)) ratR.one := by
    refine ratO.le_trans _ _ _ ?_ hz
    rw [cN1, c8, c4]
    have d0 := mn (PeakSum.cn d) kz2
    refine of_cert ratR ratO _ _ _ (an (an (an kz2 (an kz2 kz2)) (an (an kz2 kz2) (an kz2 kz2))) (an (an (an d0 d0) (an d0 d0)) (an (an d0 d0) (an d0 d0)))) ?_
    generalize ratR.mul (cN ratR k) z = t
    generalize cN ratR d = s
    lib_ring
  have x := bern z z0 k h1
  have x0 := GapIterR.pw_nn _ (an o1 z0) k
  have xN := CkMono.pwm _ _ x0 x N
  have X0 := GapIterR.pw_nn _ x0 N
  have Y0 := GapIterR.pw_nn _ (an o1 y0) N
  unfold rho
  rw [pw_ml, pw_ml]
  generalize pwR ratR (pwR ratR (ratR.add ratR.one z) k) N = X at xN X0 ⊢
  generalize pwR ratR (ratR.add ratR.one (ratR.add (ratR.mul (cN ratR k) z) (ratR.mul (cN ratR k) z))) N = X' at xN b
  generalize pwR ratR (ratR.add ratR.one y) N = Y at a Y0 ⊢
  have f0 : ratO.le ratR.zero (cN ratR 4) := PeakSum.cn 4
  have fx : ratO.le (ratR.mul (cN ratR 4) X) t5 := ratO.le_trans _ _ _ (ExpProdTail.mul_le_l ratR ratO _ f0 xN) b
  have t0 : ratO.le ratR.zero t5 := an f0 o1
  have q := mm _ _ _ _ (mn f0 Y0) (mn t0 t0) a (mm _ _ _ _ (mn f0 X0) t0 fx fx)
  -- 64 Y X X ≤ 125 ≤ 128
  have hq0 := mn BmpMean.hf0 BmpMean.hf0
  have h3 := mn hq0 (mn hq0 hq0)
  have w := mn h3 (an (sb q) (an o1 (an o1 o1)))
  have e4 : ratR.mul (cN ratR 4) (ratR.mul WedgeLoss.hf WedgeLoss.hf) = ratR.one := by
    rw [c4]
    refine Eq.trans ?_ (LinkPeak.q4 ratR.one)
    generalize WedgeLoss.hf = z
    lib_ring
  refine of_cert ratR ratO _ _ _ w ?_
  unfold t5
  have g4 : ratR.mul (ratR.mul (cN ratR 4) (ratR.mul (cN ratR 4) (cN ratR 4))) (ratR.mul (ratR.mul WedgeLoss.hf WedgeLoss.hf) (ratR.mul (ratR.mul WedgeLoss.hf WedgeLoss.hf) (ratR.mul WedgeLoss.hf WedgeLoss.hf))) = ratR.one := by
    refine Eq.trans (b := ratR.mul (ratR.mul (cN ratR 4) (ratR.mul WedgeLoss.hf WedgeLoss.hf)) (ratR.mul (ratR.mul (cN ratR 4) (ratR.mul WedgeLoss.hf WedgeLoss.hf)) (ratR.mul (cN ratR 4) (ratR.mul WedgeLoss.hf WedgeLoss.hf)))) ?_ (by rw [e4, ratR.one_mul, ratR.one_mul])
    generalize ratR.mul WedgeLoss.hf WedgeLoss.hf = z
    generalize cN ratR 4 = f
    lib_ring
  generalize ratR.mul WedgeLoss.hf WedgeLoss.hf = v at g4 ⊢
  refine Eq.trans (b := ratR.mul (ratR.mul (ratR.mul (cN ratR 4) (ratR.mul (cN ratR 4) (cN ratR 4))) (ratR.mul v (ratR.mul v v))) (ratR.add (ratR.add ratR.one ratR.one) (ratR.neg (ratR.mul Y (ratR.mul X X))))) (by rw [g4, ratR.one_mul]) ?_
  rw [c4]
  lib_ring

end RatPow
#print axioms RatPow.o1
#print axioms RatPow.bern
#print axioms RatPow.f5
#print axioms RatPow.rho_0
#print axioms RatPow.le_rho
#print axioms RatPow.pow2
