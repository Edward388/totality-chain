/-
  ym/ThetaHeat — T45, G78m route (f), part 5a: the bridge from the heat-pair antidiagonal sums to ϑ₄.
  HeatPair.heat_anti writes the Cauchy coefficients of two heat kernels through A_T(G) = Σ_{j+k=T} G(|j−k|).
  The function (j, k) ↦ G(|j−k|) is shift invariant, so (anti_peel2)
    A_{2m}(G)   = G 0 + 2 Σ_{c=1}^{m} G(2c)        (anti_dist_ev)
    A_{2m+1}(G) = 2 Σ_{c=0}^{m} G(2c+1)            (anti_dist_od)
  and the parity difference is an alternating sum:
    A_{2m}(G) − A_{2m+1}(G) = T_{2m+1}(G) = G 0 + 2 Σ_{c=1}^{2m+1} (−1)^c G c      (anti_par)
  With G d = Q^{d²} the right side is ϑ₄⁽²ᵐ⁺¹⁾(Q), small by ThetaBound.th4_bound.
  Lean 4 core only, no axioms.
-/
import ym.ThetaBound

namespace ThetaHeat

open YMChain LinkIntegral SU2Char HeatPair CgSplit ThetaDup

variable {R : Type} (K : DetChain.CRing R)

/-- G 0 + 2 Σ_{c=1}^{m} G(2c) -/
def evS (G : Nat → R) : Nat → R
  | 0 => G 0
  | m + 1 => K.add (evS G m) (K.mul (AltDiff.two K) (G (2 * m + 1 + 1)))

/-- 2 Σ_{c=0}^{m} G(2c+1) -/
def odS (G : Nat → R) : Nat → R
  | 0 => K.mul (AltDiff.two K) (G 1)
  | m + 1 => K.add (odS G m) (K.mul (AltDiff.two K) (G (2 * m + 1 + 1 + 1)))

theorem anti_dist_ev (G : Nat → R) : ∀ m, anti K (fun j k => G (dist j k)) (2 * m) = evS K G m
  | 0 => rfl
  | m + 1 => by
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by lib_nat, anti_peel2]
    show K.add (K.add (G (2 * m + 1 + 1)) (G (2 * m + 1 + 1))) (anti K (fun j k => G (dist j k)) (2 * m))
      = K.add (evS K G m) (K.mul (AltDiff.two K) (G (2 * m + 1 + 1)))
    rw [anti_dist_ev G m]
    unfold AltDiff.two
    generalize G (2 * m + 1 + 1) = X
    generalize evS K G m = E
    lib_ring

theorem anti_dist_od (G : Nat → R) : ∀ m, anti K (fun j k => G (dist j k)) (2 * m + 1) = odS K G m
  | 0 => by
    show K.add (G 1) (G 1) = K.mul (AltDiff.two K) (G 1)
    unfold AltDiff.two
    generalize G 1 = X
    lib_ring
  | m + 1 => by
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by lib_nat, anti_peel2]
    show K.add (K.add (G (2 * m + 1 + 1 + 1)) (G (2 * m + 1 + 1 + 1))) (anti K (fun j k => G (dist j k)) (2 * m + 1))
      = K.add (odS K G m) (K.mul (AltDiff.two K) (G (2 * m + 1 + 1 + 1)))
    rw [anti_dist_od G m]
    unfold AltDiff.two
    generalize G (2 * m + 1 + 1 + 1) = X
    generalize odS K G m = E
    lib_ring

theorem tS_evod (G : Nat → R) : ∀ m, AltDiff.tS K G (2 * m + 1) = K.add (evS K G m) (K.neg (odS K G m))
  | 0 => by
    show K.add (G 0) (K.mul (AltDiff.two K) (K.mul (K.neg K.one) (G 1))) = K.add (G 0) (K.neg (K.mul (AltDiff.two K) (G 1)))
    generalize G 0 = A
    generalize G 1 = B
    generalize AltDiff.two K = t
    lib_ring
  | m + 1 => by
    have s2 : AltDiff.sg K (2 * m + 1 + 1) = K.one := by
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by lib_nat]; exact sg_two K (m + 1)
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by lib_nat]
    show K.add (K.add (AltDiff.tS K G (2 * m + 1)) (K.mul (AltDiff.two K) (K.mul (AltDiff.sg K (2 * m + 1 + 1)) (G (2 * m + 1 + 1)))))
        (K.mul (AltDiff.two K) (K.mul (K.neg (AltDiff.sg K (2 * m + 1 + 1))) (G (2 * m + 1 + 1 + 1))))
      = K.add (K.add (evS K G m) (K.mul (AltDiff.two K) (G (2 * m + 1 + 1))))
          (K.neg (K.add (odS K G m) (K.mul (AltDiff.two K) (G (2 * m + 1 + 1 + 1)))))
    rw [tS_evod G m, s2]
    generalize evS K G m = E
    generalize odS K G m = D
    generalize G (2 * m + 1 + 1) = X
    generalize G (2 * m + 1 + 1 + 1) = Y
    generalize AltDiff.two K = t
    lib_ring

/-- **parity difference of heat-pair antidiagonal sums is a ϑ₄ partial sum** -/
theorem anti_par (G : Nat → R) (m : Nat) :
    anti K (fun j k => G (dist j k)) (2 * m)
      = K.add (anti K (fun j k => G (dist j k)) (2 * m + 1)) (AltDiff.tS K G (2 * m + 1)) := by
  rw [anti_dist_ev, anti_dist_od, tS_evod]
  generalize evS K G m = E
  generalize odS K G m = D
  lib_ring

end ThetaHeat

#print axioms ThetaHeat.anti_dist_ev
#print axioms ThetaHeat.anti_dist_od
#print axioms ThetaHeat.tS_evod
#print axioms ThetaHeat.anti_par
