/-
  hodge/LoWedge.lean — HODGE goal HC-T1c-e4 (onto, lower half, error split): for a Gaussian rational target u, a
  unit direction d (|d|² = 1, e.g. hodge/CircDir) and the lower-chart numerator and denominator fn, fd
  (hodge/OctBis), the defect X = fd·u − fn·conj(d) (the wedge of hodge/AngleWedge up to the factor 2 z₁) splits into
  a modulus error and a direction error. With ρ = Re(u d), ι = Im(u d):
    lo_id      |X|²·|d|² = (fd ρ − fn |d|²)² + (fd ι)²                     (exact, X d = fd (u d) − fn |d|²)
    nrm_id     ρ² + ι² = |u|² |d|²
    sq_le      a, b ≥ 0, |a² − b²| ≤ S  ⇒  (a − b)² ≤ S                   (cases on the order of a and b)
    lo_close   |d|² = 1, fd ρ ≥ 0, fn ≥ 0, |fd²|u|² − fn²| ≤ T, (fd ι)² ≤ I  ⇒  |X|² ≤ T + 2I
  so the bisection bracket (hodge/OctBisSq: T) and the direction bracket (hodge/CircDir: I) bound the wedge.
  Lean 4 core plus hodge/P1OctBox, hodge/QBle, hodge/QLe. Proofs by hand.
-/
import hodge.P1OctBox
import hodge.QBle
import hodge.QLe

namespace LoWedge
open Open.HodgeF LibRat Open.RQ P1OctBox QBle

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- Re(u d). -/
def rho (u d : GQ) : Q := A (M u.1 d.1) (N (M u.2 d.2))

/-- Im(u d). -/
def iota (u d : GQ) : Q := A (M u.1 d.2) (M u.2 d.1)

/-- |d|². -/
def nd (d : GQ) : Q := A (M d.1 d.1) (M d.2 d.2)

/-- |X|² for X = fd·u − fn·conj(d). -/
def xn (u d : GQ) (fd fn : Q) : Q :=
  A (M (A (M fd u.1) (N (M fn d.1))) (A (M fd u.1) (N (M fn d.1))))
    (M (A (M fd u.2) (M fn d.2)) (A (M fd u.2) (M fn d.2)))

theorem lo_id (u d : GQ) (fd fn : Q) :
    M (xn u d fd fn) (nd d)
      = A (M (A (M fd (rho u d)) (N (M fn (nd d)))) (A (M fd (rho u d)) (N (M fn (nd d)))))
          (M (M fd (iota u d)) (M fd (iota u d))) := by
  show M (A (M (A (M fd u.1) (N (M fn d.1))) (A (M fd u.1) (N (M fn d.1))))
      (M (A (M fd u.2) (M fn d.2)) (A (M fd u.2) (M fn d.2)))) (A (M d.1 d.1) (M d.2 d.2))
    = A (M (A (M fd (A (M u.1 d.1) (N (M u.2 d.2)))) (N (M fn (A (M d.1 d.1) (M d.2 d.2)))))
        (A (M fd (A (M u.1 d.1) (N (M u.2 d.2)))) (N (M fn (A (M d.1 d.1) (M d.2 d.2))))))
      (M (M fd (A (M u.1 d.2) (M u.2 d.1))) (M fd (A (M u.1 d.2) (M u.2 d.1))))
  generalize u.1 = a
  generalize u.2 = b
  generalize d.1 = c
  generalize d.2 = e
  lib_ring

theorem nrm_id (u d : GQ) :
    A (M (rho u d) (rho u d)) (M (iota u d) (iota u d)) = M (A (M u.1 u.1) (M u.2 u.2)) (nd d) := by
  show A (M (A (M u.1 d.1) (N (M u.2 d.2))) (A (M u.1 d.1) (N (M u.2 d.2))))
      (M (A (M u.1 d.2) (M u.2 d.1)) (A (M u.1 d.2) (M u.2 d.1)))
    = M (A (M u.1 u.1) (M u.2 u.2)) (A (M d.1 d.1) (M d.2 d.2))
  generalize u.1 = a
  generalize u.2 = b
  generalize d.1 = c
  generalize d.2 = e
  lib_ring

/-- **(a − b)² ≤ S** for a, b ≥ 0 with a² − b² and b² − a² both ≤ S. -/
theorem sq_le (a b S : Q) (ha : ratPos.nn a) (hb : ratPos.nn b)
    (h1 : ratPos.nn (A S (N (A (M a a) (N (M b b)))))) (h2 : ratPos.nn (A S (N (A (M b b) (N (M a a)))))) :
    ratPos.nn (A S (N (M (A a (N b)) (A a (N b))))) := by
  cases hc : bleQ b a with
  | true =>
    have hab : ratPos.nn (A a (N b)) := QLe.nn_sub_of_le (ble_true hc)
    have e : A S (N (M (A a (N b)) (A a (N b))))
        = A (A S (N (A (M a a) (N (M b b))))) (A (M b (A a (N b))) (M b (A a (N b)))) := by lib_ring
    rw [e]
    exact ratPos.nn_add _ _ h1 (ratPos.nn_add _ _ (ratPos.nn_mul _ _ hb hab) (ratPos.nn_mul _ _ hb hab))
  | false =>
    have hba : ratPos.nn (A b (N a)) := QLe.nn_sub_of_le (ble_false hc)
    have e : A S (N (M (A a (N b)) (A a (N b))))
        = A (A S (N (A (M b b) (N (M a a))))) (A (M a (A b (N a))) (M a (A b (N a)))) := by lib_ring
    rw [e]
    exact ratPos.nn_add _ _ h2 (ratPos.nn_add _ _ (ratPos.nn_mul _ _ ha hba) (ratPos.nn_mul _ _ ha hba))

theorem x_eq (u d : GQ) (fd fn : Q) (hd : nd d = ratR.one) :
    xn u d fd fn = A (M (A (M fd (rho u d)) (N fn)) (A (M fd (rho u d)) (N fn)))
          (M (M fd (iota u d)) (M fd (iota u d))) := by
  have t := lo_id u d fd fn
  rw [hd] at t
  have e1 : M (xn u d fd fn) ratR.one = xn u d fd fn := by
    generalize xn u d fd fn = X
    lib_ring
  have e2 : M fn ratR.one = fn := by lib_ring
  rw [e1, e2] at t
  exact t

/-- **The lower-chart defect is bounded by the modulus and direction errors.** -/
theorem lo_close (u d : GQ) (fd fn T I : Q) (hd : nd d = ratR.one)
    (hr : ratPos.nn (M fd (rho u d))) (hfn : ratPos.nn fn)
    (hT1 : ratPos.nn (A T (N (A (M (M fd fd) (A (M u.1 u.1) (M u.2 u.2))) (N (M fn fn))))))
    (hT2 : ratPos.nn (A T (A (M (M fd fd) (A (M u.1 u.1) (M u.2 u.2))) (N (M fn fn)))))
    (hI : ratPos.nn (A I (N (M (M fd (iota u d)) (M fd (iota u d)))))) :
    ratPos.nn (A (A T (A I I)) (N (xn u d fd fn))) := by
  have hU : A (M (rho u d) (rho u d)) (M (iota u d) (iota u d)) = A (M u.1 u.1) (M u.2 u.2) := by
    have t := nrm_id u d
    rw [hd] at t
    rw [t]
    generalize A (M u.1 u.1) (M u.2 u.2) = U
    lib_ring
  rw [x_eq u d fd fn hd]
  rw [← hU] at hT1 hT2
  have hii : ratPos.nn (M (M fd (iota u d)) (M fd (iota u d))) := ratPos.nn_sq _
  have s1 : ratPos.nn (A (A T I) (N (A (M (M fd (rho u d)) (M fd (rho u d))) (N (M fn fn))))) := by
    have e : A (A T I) (N (A (M (M fd (rho u d)) (M fd (rho u d))) (N (M fn fn))))
        = A (A (A T (N (A (M (M fd fd) (A (M (rho u d) (rho u d)) (M (iota u d) (iota u d)))) (N (M fn fn)))))
            (A I (N (M (M fd (iota u d)) (M fd (iota u d))))))
          (A (M (M fd (iota u d)) (M fd (iota u d))) (M (M fd (iota u d)) (M fd (iota u d)))) := by
      generalize rho u d = r
      generalize iota u d = i
      lib_ring
    rw [e]
    exact ratPos.nn_add _ _ (ratPos.nn_add _ _ hT1 hI) (ratPos.nn_add _ _ hii hii)
  have s2 : ratPos.nn (A (A T I) (N (A (M fn fn) (N (M (M fd (rho u d)) (M fd (rho u d))))))) := by
    have e : A (A T I) (N (A (M fn fn) (N (M (M fd (rho u d)) (M fd (rho u d))))))
        = A (A T (A (M (M fd fd) (A (M (rho u d) (rho u d)) (M (iota u d) (iota u d)))) (N (M fn fn))))
          (A I (N (M (M fd (iota u d)) (M fd (iota u d))))) := by
      generalize rho u d = r
      generalize iota u d = i
      lib_ring
    rw [e]
    exact ratPos.nn_add _ _ hT2 hI
  have q := sq_le (M fd (rho u d)) fn (A T I) hr hfn s1 s2
  have e : A (A T (A I I)) (N (A (M (A (M fd (rho u d)) (N fn)) (A (M fd (rho u d)) (N fn)))
        (M (M fd (iota u d)) (M fd (iota u d)))))
      = A (A (A T I) (N (M (A (M fd (rho u d)) (N fn)) (A (M fd (rho u d)) (N fn)))))
          (A I (N (M (M fd (iota u d)) (M fd (iota u d))))) := by
    generalize rho u d = r
    generalize iota u d = i
    lib_ring
  rw [e]
  exact ratPos.nn_add _ _ q hI

end LoWedge

#print axioms LoWedge.rho
#print axioms LoWedge.iota
#print axioms LoWedge.nd
#print axioms LoWedge.xn
#print axioms LoWedge.lo_id
#print axioms LoWedge.nrm_id
#print axioms LoWedge.sq_le
#print axioms LoWedge.x_eq
#print axioms LoWedge.lo_close
