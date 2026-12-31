/-
  ns/WienerHs.lean — T37 goal G795cnR3-L-7 (the restart sizes from weighted Sobolev sums): the argument of
  ns/WienerH2 works for any weight x on the box (wiener_gen): if sum |p|^4 x_p^2 <= s^2 then
  2 s sum x <= (135 + 1) s^2, uniformly in the box size R. With x = |p|^2 |u_p|, x = s(p) |u_p| and
  x = s(p) |p|^2 |u_p| (s(p) the l1 weight of ns/SW1, s(p)^2 <= 3 |p|^2 by SW1.sw_sq_le) this bounds the three other
  restart sizes of ns/StateRestart by the sums of |p|^8 |u_p|^2, 3 |p|^6 |u_p|^2 and 3 |p|^10 |u_p|^2:
    wiener_gen   the general weight
    sum_mono     termwise comparison of sums
    d_hs         D = sum |p|^2 |u_p|           (the H4 sum)
    y_hs         Y = sum s(p) |u_p|            (the H3 sum)
    t_hs         T = sum s(p) |p|^2 |u_p|      (the H5 sum)
  Lean 4 core plus ns/WienerH2, ns/MidKeepY, ns/SW1. Proofs by hand.
-/
import ns.WienerH2
import ns.MidKeepY
import ns.SW1

namespace WienerHs
open LibRat LibRing GalerkinQ FlatV VAbs PicardBall

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **The Wiener bound for any weight on the box.** -/
theorem wiener_gen (R : Nat) (x : K3 → Q) (s : Q)
    (hS : ratPos.nn (A (M s s) (N (lsumK (fun p => M (M (k2 p) (k2 p)) (M (x p) (x p))) (box R))))) :
    ratPos.nn (A (M (A (castN ratR 135) ratR.one) (M s s)) (N (M (A s s) (lsumK x (box R))))) := by
  have hp := WienerH2.sum_nn (fun p => A (A (M (M s s) (LatS.w4 p)) (M (M (k2 p) (k2 p)) (M (x p) (x p))))
      (N (M (A s s) (x p)))) (box R) (fun p hp => WienerH2.mode_ineq R p (BoxGood.box_mem R p hp) s (x p))
  rw [WienerH2.sum_lin (M s s) (A s s) LatS.w4 (fun p => M (M (k2 p) (k2 p)) (M (x p) (x p))) x (box R)] at hp
  have hl := LatS.lat_s R
  generalize lsumK LatS.w4 (box R) = W at hp hl
  generalize lsumK (fun p => M (M (k2 p) (k2 p)) (M (x p) (x p))) (box R) = S at hp hS
  generalize lsumK x (box R) = X at hp
  generalize castN ratR 135 = C at hl
  exact PpLip.nn_eq (show A (M (A C ratR.one) (M s s)) (N (M (A s s) X))
      = A (A (M (M s s) (A C (N W))) (A (M s s) (N S))) (A (A (M (M s s) W) S) (N (M (A s s) X))) by lib_ring)
    (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_mul _ _ (ratPos.nn_sq s) hl) hS) hp)

/-- **Termwise comparison of sums.** -/
theorem sum_mono (f g : K3 → Q) : ∀ l : List K3, (∀ p, p ∈ l → ratPos.nn (A (g p) (N (f p)))) →
    ratPos.nn (A (lsumK g l) (N (lsumK f l)))
  | [], _ => PpLip.nn_eq (show A ratR.zero (N ratR.zero) = ratR.zero by lib_ring) ratPos.nn_zero
  | p :: l, h => by
    have a := h p (List.Mem.head _)
    have b := sum_mono f g l (fun q hq => h q (List.Mem.tail _ hq))
    show ratPos.nn (A (A (g p) (lsumK g l)) (N (A (f p) (lsumK f l))))
    revert a b
    generalize g p = G
    generalize f p = F
    generalize lsumK g l = SG
    generalize lsumK f l = SF
    intro a b
    exact PpLip.nn_eq (by lib_ring) (ratPos.nn_add _ _ a b)

/-- Moving a sum bound along a termwise comparison. -/
theorem bound_mono (s SG SF : Q) (hS : ratPos.nn (A (M s s) (N SG))) (h : ratPos.nn (A SG (N SF))) :
    ratPos.nn (A (M s s) (N SF)) :=
  PpLip.nn_eq (show A (M s s) (N SF) = A (A (M s s) (N SG)) (A SG (N SF)) by lib_ring) (ratPos.nn_add _ _ hS h)

/-- **D = sum |p|^2 |u_p| from the sum of |p|^8 |u_p|^2.** -/
theorem d_hs (R : Nat) (u : K3 → V) (s : Q)
    (hS : ratPos.nn (A (M s s) (N (lsumK (fun p => M (M (k2 p) (k2 p)) (M (M (k2 p) (vabs (u p))) (M (k2 p) (vabs (u p))))) (box R))))) :
    ratPos.nn (A (M (A (castN ratR 135) ratR.one) (M s s)) (N (M (A s s) (wD R u)))) :=
  wiener_gen R (fun p => M (k2 p) (vabs (u p))) s hS

/-- **Y = sum s(p) |u_p| from three times the sum of |p|^6 |u_p|^2.** -/
theorem y_hs (R : Nat) (u : K3 → V) (s : Q)
    (hS : ratPos.nn (A (M s s) (N (lsumK (fun p => M (A (A (k2 p) (k2 p)) (k2 p)) (M (M (k2 p) (k2 p)) (M (vabs (u p)) (vabs (u p))))) (box R))))) :
    ratPos.nn (A (M (A (castN ratR 135) ratR.one) (M s s)) (N (M (A s s) (lsumK (fun p => M (SW1.sw p) (vabs (u p))) (box R))))) := by
  apply wiener_gen R (fun p => M (SW1.sw p) (vabs (u p))) s
  apply bound_mono s _ _ hS
  apply sum_mono
  intro p _
  show ratPos.nn (A (M (A (A (k2 p) (k2 p)) (k2 p)) (M (M (k2 p) (k2 p)) (M (vabs (u p)) (vabs (u p)))))
    (N (M (M (k2 p) (k2 p)) (M (M (SW1.sw p) (vabs (u p))) (M (SW1.sw p) (vabs (u p)))))))
  have g := SW1.sw_sq_le p
  have w : ratPos.nn (M (M (k2 p) (k2 p)) (M (vabs (u p)) (vabs (u p)))) := ratPos.nn_mul _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)
  revert g w
  generalize k2 p = K
  generalize SW1.sw p = S
  generalize (vabs (u p)) = X
  intro g w
  exact PpLip.nn_eq (by lib_ring) (ratPos.nn_mul _ _ g w)

/-- **T = sum s(p) |p|^2 |u_p| from three times the sum of |p|^10 |u_p|^2.** -/
theorem t_hs (R : Nat) (u : K3 → V) (s : Q)
    (hS : ratPos.nn (A (M s s) (N (lsumK (fun p => M (A (A (k2 p) (k2 p)) (k2 p))
      (M (M (M (k2 p) (k2 p)) (M (k2 p) (k2 p))) (M (vabs (u p)) (vabs (u p))))) (box R))))) :
    ratPos.nn (A (M (A (castN ratR 135) ratR.one) (M s s)) (N (M (A s s) (MidKeepY.wT R u)))) := by
  apply wiener_gen R (fun p => M (SW1.sw p) (M (k2 p) (vabs (u p)))) s
  apply bound_mono s _ _ hS
  apply sum_mono
  intro p _
  show ratPos.nn (A (M (A (A (k2 p) (k2 p)) (k2 p)) (M (M (M (k2 p) (k2 p)) (M (k2 p) (k2 p))) (M (vabs (u p)) (vabs (u p)))))
    (N (M (M (k2 p) (k2 p)) (M (M (SW1.sw p) (M (k2 p) (vabs (u p)))) (M (SW1.sw p) (M (k2 p) (vabs (u p))))))))
  have g := SW1.sw_sq_le p
  have w : ratPos.nn (M (M (M (k2 p) (k2 p)) (M (k2 p) (k2 p))) (M (vabs (u p)) (vabs (u p)))) :=
    ratPos.nn_mul _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)
  revert g w
  generalize k2 p = K
  generalize SW1.sw p = S
  generalize (vabs (u p)) = X
  intro g w
  exact PpLip.nn_eq (by lib_ring) (ratPos.nn_mul _ _ g w)

end WienerHs

#print axioms WienerHs.wiener_gen
#print axioms WienerHs.sum_mono
#print axioms WienerHs.bound_mono
#print axioms WienerHs.d_hs
#print axioms WienerHs.y_hs
#print axioms WienerHs.t_hs
