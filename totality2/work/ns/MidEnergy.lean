/-
  ns/MidEnergy.lean — T37 goal G795cnB2-S5c (the energy bound of the midpoint, toward MidFar): for an approximate
  Crank-Nicolson step a -> a' with real, divergence-free midpoint m and residual r, keeping the viscous term that
  ns/CNEnergyQ.step_mode drops,
      4 h sum_k nu |k|^2 |m_k|^2 <= 3 E + 2 Q,   E = sum |a_k|^2, Q = sum |r_k|^2 (box sums).
  So h nu Ens(m) is bounded by the energy of the start: a far midpoint branch has Ens(m) <= (3E + 2Q)/(4 h nu), of
  size 1/h at most; with ns/MidGap the midpoint enstrophy is either at most E(a) + eps/(2 h nu) (below c' nu^2) or
  between c' nu^2 and (3E + 2Q)/(4 h nu).
    step_diss    one mode, the viscous term kept
    G2, sum_G2   the box sum of the one-mode expression
    box_diss     the box energy step with the viscous term
    energy_alg   the arithmetic at c = 1/2
    mid_energy   the statement
  Lean 4 core plus ns/CNEnergyBox, ns/E0Bound. Proofs by hand.
-/
import ns.CNEnergyBox
import ns.E0Bound

namespace MidEnergy
open LibRat LibRing GalerkinQ GalerkinCN FlatV Open.NS CNEnergyQ

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **One mode of the energy step with the viscous term kept.** -/
theorem step_diss (a a' Nv : V) (h κ c : Q) :
    ratPos.nn (A (A (A (A (A (M (M (qI 2) c) (vnorm2 a)) (M (M c c) (A (A (vnorm2 a') (vnorm2 a')) (A (vnorm2 a) (vnorm2 a))))) (vnorm2 (vadd a' (vneg (vadd a (vsc h (vadd Nv (vneg (vsc κ (vsc halfQ (vadd a a'))))))))))) (N (M (M (qI 2) c) (vnorm2 a')))) (M (M (M (M (qI 2) (qI 2)) c) h) (vdot (vsc halfQ (vadd a a')) Nv))) (N (M (M (M (M (qI 2) (qI 2)) c) h) (M κ (vnorm2 (vsc halfQ (vadd a a'))))))) := by
  have eq1 := mode_id a a' Nv h κ
  have z1 : A (A (A (A (vnorm2 a) (M (M (qI 2) h) (vdot (vsc halfQ (vadd a a')) Nv))) (N (M (M (M (qI 2) h) κ) (vnorm2 (vsc halfQ (vadd a a')))))) (M (qI 2) (vdot (vsc halfQ (vadd a a')) (vadd a' (vneg (vadd a (vsc h (vadd Nv (vneg (vsc κ (vsc halfQ (vadd a a')))))))))))) (N (vnorm2 a')) = ratR.zero := by
    rw [← eq1]
    lib_ring
  have z2 : A (vdot (vsc (qI 2) (vsc halfQ (vadd a a'))) (vadd a' (vneg (vadd a (vsc h (vadd Nv (vneg (vsc κ (vsc halfQ (vadd a a')))))))))) (N (M (qI 2) (vdot (vsc halfQ (vadd a a')) (vadd a' (vneg (vadd a (vsc h (vadd Nv (vneg (vsc κ (vsc halfQ (vadd a a')))))))))))) = ratR.zero := by
    rw [dot_sc]
    lib_ring
  have eu : (vnorm2 (vsc (qI 2) (vsc halfQ (vadd a a')))) = (vnorm2 (vadd a a')) := by
    exact uu_eq a a'
  have y := young_mode (vsc (qI 2) (vsc halfQ (vadd a a'))) (vadd a' (vneg (vadd a (vsc h (vadd Nv (vneg (vsc κ (vsc halfQ (vadd a a'))))))))) c
  have par := par_mode a a'
  have e : (A (A (A (A (A (M (M (qI 2) c) (vnorm2 a)) (M (M c c) (A (A (vnorm2 a') (vnorm2 a')) (A (vnorm2 a) (vnorm2 a))))) (vnorm2 (vadd a' (vneg (vadd a (vsc h (vadd Nv (vneg (vsc κ (vsc halfQ (vadd a a'))))))))))) (N (M (M (qI 2) c) (vnorm2 a')))) (M (M (M (M (qI 2) (qI 2)) c) h) (vdot (vsc halfQ (vadd a a')) Nv))) (N (M (M (M (M (qI 2) (qI 2)) c) h) (M κ (vnorm2 (vsc halfQ (vadd a a'))))))) = (A (A (A (A (A (M (M c c) (vnorm2 (vsc (qI 2) (vsc halfQ (vadd a a'))))) (vnorm2 (vadd a' (vneg (vadd a (vsc h (vadd Nv (vneg (vsc κ (vsc halfQ (vadd a a'))))))))))) (N (M (M (qI 2) c) (vdot (vsc (qI 2) (vsc halfQ (vadd a a'))) (vadd a' (vneg (vadd a (vsc h (vadd Nv (vneg (vsc κ (vsc halfQ (vadd a a'))))))))))))) (M (M c c) (A (A (A (vnorm2 a) (vnorm2 a)) (A (vnorm2 a') (vnorm2 a'))) (N (vnorm2 (vsc (qI 2) (vsc halfQ (vadd a a')))))))) (M (M (qI 2) c) (A (A (A (A (vnorm2 a) (M (M (qI 2) h) (vdot (vsc halfQ (vadd a a')) Nv))) (N (M (M (M (qI 2) h) κ) (vnorm2 (vsc halfQ (vadd a a')))))) (M (qI 2) (vdot (vsc halfQ (vadd a a')) (vadd a' (vneg (vadd a (vsc h (vadd Nv (vneg (vsc κ (vsc halfQ (vadd a a')))))))))))) (N (vnorm2 a'))))) (M (M (qI 2) c) (A (vdot (vsc (qI 2) (vsc halfQ (vadd a a'))) (vadd a' (vneg (vadd a (vsc h (vadd Nv (vneg (vsc κ (vsc halfQ (vadd a a')))))))))) (N (M (qI 2) (vdot (vsc halfQ (vadd a a')) (vadd a' (vneg (vadd a (vsc h (vadd Nv (vneg (vsc κ (vsc halfQ (vadd a a'))))))))))))))) := by lib_ring
  rw [e, z1, z2]
  rw [eu] at y
  rw [eu]
  exact PpLip.nn_eq (by lib_ring) (ratPos.nn_add _ _ y (ratPos.nn_mul _ _ (ratPos.nn_sq c) par))

/-- The one-mode expression with the viscous term. -/
def G2 (c h x1 x2 xr d e : Q) : Q := A (CNEnergyBox.G c h x1 x2 xr d) (N (M (M (M (M (qI 2) (qI 2)) c) h) e))

theorem sum_G2 (c h : Q) (f1 f2 fr fd fe : K3 → Q) : ∀ l : List K3,
    lsumK (fun k => G2 c h (f1 k) (f2 k) (fr k) (fd k) (fe k)) l
      = G2 c h (lsumK f1 l) (lsumK f2 l) (lsumK fr l) (lsumK fd l) (lsumK fe l)
  | [] => by
    show ratR.zero = G2 c h ratR.zero ratR.zero ratR.zero ratR.zero ratR.zero
    unfold G2 CNEnergyBox.G
    lib_ring
  | k :: l => by
    show A (G2 c h (f1 k) (f2 k) (fr k) (fd k) (fe k)) (lsumK (fun k => G2 c h (f1 k) (f2 k) (fr k) (fd k) (fe k)) l)
      = G2 c h (A (f1 k) (lsumK f1 l)) (A (f2 k) (lsumK f2 l)) (A (fr k) (lsumK fr l)) (A (fd k) (lsumK fd l))
        (A (fe k) (lsumK fe l))
    rw [sum_G2 c h f1 f2 fr fd fe l]
    unfold G2 CNEnergyBox.G
    lib_ring

/-- **The box energy step with the viscous term.** -/
theorem box_diss (R : Nat) (ν h c : Q) (a a' : K3 → V)
    (hR : ∀ k, vconj (mid a a' k) = mid a a' (kneg k)) (hD : ∀ k, kdot k (mid a a' k) = cz) :
    ratPos.nn (A (A (A (A (M (M (qI 2) c) (lsumK (fun k => vnorm2 (a k)) (box R)))
      (M (M c c) (A (A (lsumK (fun k => vnorm2 (a' k)) (box R)) (lsumK (fun k => vnorm2 (a' k)) (box R))) (A (lsumK (fun k => vnorm2 (a k)) (box R)) (lsumK (fun k => vnorm2 (a k)) (box R))))))
      (lsumK (fun k => vnorm2 (cnRes R ν h a a' k)) (box R))) (N (M (M (qI 2) c) (lsumK (fun k => vnorm2 (a' k)) (box R)))))
      (N (M (M (M (M (qI 2) (qI 2)) c) h) (lsumK (fun k => M (mulQ ν (k2 k)) (vnorm2 (mid a a' k))) (box R))))) := by
  have pm : ∀ k, ratPos.nn (G2 c h (vnorm2 (a k)) (vnorm2 (a' k)) (vnorm2 (cnRes R ν h a a' k))
      (vdot (mid a a' k) (nonlin R (mid a a') k)) (M (mulQ ν (k2 k)) (vnorm2 (mid a a' k)))) := fun k =>
    step_diss (a k) (a' k) (nonlin R (mid a a') k) h (mulQ ν (k2 k)) c
  have s := CNEnergyBox.lsum_nn _ pm (box R)
  rw [sum_G2] at s
  have z : lsumK (fun k => vdot (mid a a' k) (nonlin R (mid a a') k)) (box R) = ratR.zero := by
    rw [lsum_congr _ (fun k => vdot (nonlin R (mid a a') k) (mid a a' k))
      (fun k => DualQuad.vdot_comm _ _) (box R)]
    exact NonlinOrth.nonlin_orth R (mid a a') hR hD
  rw [z] at s
  unfold G2 CNEnergyBox.G at s
  exact PpLip.nn_eq (by lib_ring) s

/-- **The arithmetic at c = 1/2:** 4 h D <= 3 E + 2 Q from the box step. -/
theorem energy_alg (c h E E2 Qs D : Q) (e : M (A ratR.one ratR.one) c = ratR.one) (hE2 : ratPos.nn E2)
    (s : ratPos.nn (A (A (A (A (M (M (A ratR.one ratR.one) c) E) (M (M c c) (A (A E2 E2) (A E E)))) Qs) (N (M (M (A ratR.one ratR.one) c) E2))) (N (M (M (M (M (A ratR.one ratR.one) (A ratR.one ratR.one)) c) h) D)))) : ratPos.nn (A (A (M (A (A ratR.one ratR.one) ratR.one) E) (M (A ratR.one ratR.one) Qs)) (N (M (M (M (A ratR.one ratR.one) (A ratR.one ratR.one)) h) D))) := by
  have k1 : (A (A (M (A (A ratR.one ratR.one) ratR.one) E) (M (A ratR.one ratR.one) Qs)) (N (M (M (M (A ratR.one ratR.one) (A ratR.one ratR.one)) h) D))) = A (A (M (A ratR.one ratR.one) (A (A (A (A (M (M (A ratR.one ratR.one) c) E) (M (M c c) (A (A E2 E2) (A E E)))) Qs) (N (M (M (A ratR.one ratR.one) c) E2))) (N (M (M (M (M (A ratR.one ratR.one) (A ratR.one ratR.one)) c) h) D)))) E2) (M (A ratR.one (N (M (A ratR.one ratR.one) c))) (A (A (M (A (A (A ratR.one ratR.one) ratR.one) (M (A ratR.one ratR.one) c)) E) (N (M (A ratR.one (N (M (A ratR.one ratR.one) c))) E2))) (N (M (M (M (A ratR.one ratR.one) (A ratR.one ratR.one)) h) D)))) := by lib_ring
  have hu : (A ratR.one (N (M (A ratR.one ratR.one) c))) = ratR.zero := by
    rw [e]
    lib_ring
  rw [hu] at k1
  exact PpLip.nn_eq k1 (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_mul _ _
    (ratPos.nn_add _ _ E0Bound.nn_one E0Bound.nn_one) s) hE2) (PpLip.nn_eq (by lib_ring) ratPos.nn_zero))

/-- **The midpoint energy bound: 4 h sum nu |k|^2 |m_k|^2 <= 3 E + 2 Q.** -/
theorem mid_energy (R : Nat) (ν h : Q) (a a' : K3 → V)
    (hR : ∀ k, vconj (mid a a' k) = mid a a' (kneg k)) (hD : ∀ k, kdot k (mid a a' k) = cz) :
    ratPos.nn (A (A (M (A (A ratR.one ratR.one) ratR.one) (lsumK (fun k => vnorm2 (a k)) (box R))) (M (A ratR.one ratR.one) (lsumK (fun k => vnorm2 (cnRes R ν h a a' k)) (box R))))
      (N (M (M (M (A ratR.one ratR.one) (A ratR.one ratR.one)) h) (lsumK (fun k => M (mulQ ν (k2 k)) (vnorm2 (mid a a' k))) (box R))))) := by
  have s := box_diss R ν h halfQ a a' hR hD
  rw [CNZero.two_eq] at s
  exact energy_alg halfQ h _ _ _ _ CNZero.two_half (CNEnergyBox.lsum_nn _ (fun k => CNEnergyQ.vn_nn _) _) s

end MidEnergy

#print axioms MidEnergy.step_diss
#print axioms MidEnergy.sum_G2
#print axioms MidEnergy.box_diss
#print axioms MidEnergy.energy_alg
#print axioms MidEnergy.mid_energy
