/-
  lang/GalCohFin — LGL Shimura step, piece E4 (finite quotients): a Frobenius cocycle of lang/GalCohFrob descends to
  the finite cyclic quotient Gal(F_(q^N)/F_q) = Z/N exactly when it is periodic, and c_m is periodic of period N iff
  its value at N, the norm m + F m + ⋯ + F^(N−1) m, is 0. One direction: c(a + N) = c(a) + F^a c(N) = c(a)
  (periodic_of_norm, using F^a 0 = 0); the other: c(N) = c(0 + N) = c(0) = 0 (norm_of_periodic).
    periodic_of_norm, zadd, norm_of_periodic, cyc_periodic_iff_left, cyc_periodic_iff_right
  Lean 4 core plus lang/GalCohFrob; proofs by hand (lib_ring), no axioms.
-/
import lang.GalCohFrob

namespace GalCohFin

open DetChain LibRing GalCohFrob

section
variable {R : Type} (K : CRing R)

/-- **a cocycle with c(N) = 0 is periodic of period N.** -/
theorem periodic_of_norm (F : R → R) (hF0 : F K.zero = K.zero) (c : Nat → R) (hc : Cocycle K F c) (N : Nat)
    (hN : c N = K.zero) (a : Nat) : c (a + N) = c a := by
  rw [hc a N, hN, Fpow_zero K F hF0]
  lib_ring

theorem zadd : ∀ n : Nat, 0 + n = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (zadd n)

/-- **a periodic cocycle has c(N) = 0.** -/
theorem norm_of_periodic (c : Nat → R) (hc0 : c 0 = K.zero) (N : Nat) (hp : ∀ a, c (a + N) = c a) : c N = K.zero := by
  have e : c (0 + N) = c 0 := hp 0
  rw [zadd N] at e
  rw [e, hc0]

/-- **c_m is periodic of period N when the norm m + F m + ⋯ + F^(N−1) m vanishes.** -/
theorem cyc_periodic_iff_left (F : R → R) (hF : ∀ x y, F (K.add x y) = K.add (F x) (F y)) (hF0 : F K.zero = K.zero) (m : R) (N : Nat) (hN : cyc K F m N = K.zero) (a : Nat) :
    cyc K F m (a + N) = cyc K F m a :=
  periodic_of_norm K F hF0 (cyc K F m) (cyc_cocycle K F hF hF0 m) N hN a

/-- **if c_m is periodic of period N then the norm vanishes.** -/
theorem cyc_periodic_iff_right (F : R → R) (m : R) (N : Nat) (hp : ∀ a, cyc K F m (a + N) = cyc K F m a) :
    cyc K F m N = K.zero :=
  norm_of_periodic K (cyc K F m) rfl N hp

end

end GalCohFin

#print axioms GalCohFin.periodic_of_norm
#print axioms GalCohFin.zadd
#print axioms GalCohFin.norm_of_periodic
#print axioms GalCohFin.cyc_periodic_iff_left
#print axioms GalCohFin.cyc_periodic_iff_right
