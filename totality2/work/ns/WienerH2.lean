/-
  ns/WienerH2.lean — T37 goal G795cnR3-L-4 (WienerOfH2, the bridge from eventual H2 smallness to the small-data
  chain): the Wiener size X = sum over the box of |u_p| is bounded by the weighted H2 sum
  S = sum over the box of |p|^4 |u_p|^2, uniformly in the box size R:
      S <= s^2   gives   2 s X <= (135 + 1) s^2                                   (wiener_h2)
  Per mode 2 s x <= s^2 w + K^2 x^2 with w = |p|_inf^(-4), K = |p|^2 and w K^2 >= 1 (ns/LatS.w4_ge), from the
  identity K^2 (s^2 w + K^2 x^2 - 2 s x) = s^2 (w K^2 - 1) + (s - K^2 x)^2 and K^2 > 0; then the sum of w over the
  box is at most 135 (ns/LatS.lat_s).
    k2sq_ne    |p|^4 /= 0 on the box
    mode_ineq  the per-mode inequality
    sum_nn     a sum of nonnegative terms is nonnegative
    sum_lin    the sum of s w + g - c x is s (sum w) + sum g - c (sum x)
    wiener_h2
  Lean 4 core plus ns/LatS, ns/PicardSize. Proofs by hand.
-/
import ns.LatS
import ns.PicardSize

namespace WienerH2
open LibRat LibRing GalerkinQ FlatV VAbs PicardBall

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **|p|^4 /= 0 on the box.** -/
theorem k2sq_ne (R : Nat) (p : K3) (h : inBox R p = true) : M (k2 p) (k2 p) ≠ zeroQ := fun e => by
  have g := LatS.w4_ge R p h
  rw [e] at g
  have g' : ratPos.nn (N ratR.one) := PpLip.nn_eq (show N ratR.one = A (M (LatS.w4 p) ratR.zero) (N ratR.one) by lib_ring) g
  exact Enst2DBound.one_ne (rat_antisymm ratR.one ⟨1, rfl⟩ g')

/-- **Per mode: 2 s x <= s^2 w + K^2 x^2.** -/
theorem mode_ineq (R : Nat) (p : K3) (h : inBox R p = true) (s x : Q) :
    ratPos.nn (A (A (M (M s s) (LatS.w4 p)) (M (M (k2 p) (k2 p)) (M x x))) (N (M (A s s) x))) := by
  have g := LatS.w4_ge R p h
  apply PicardSize.nn_cancel (M (k2 p) (k2 p)) _ (ratPos.nn_sq _) (k2sq_ne R p h)
  exact PpLip.nn_eq (show M (M (k2 p) (k2 p)) (A (A (M (M s s) (LatS.w4 p)) (M (M (k2 p) (k2 p)) (M x x))) (N (M (A s s) x)))
      = A (M (M s s) (A (M (LatS.w4 p) (M (k2 p) (k2 p))) (N ratR.one)))
          (M (A s (N (M (M (k2 p) (k2 p)) x))) (A s (N (M (M (k2 p) (k2 p)) x)))) by lib_ring)
    (ratPos.nn_add _ _ (ratPos.nn_mul _ _ (ratPos.nn_sq s) g) (ratPos.nn_sq _))

/-- A sum of nonnegative terms is nonnegative. -/
theorem sum_nn (f : K3 → Q) : ∀ l : List K3, (∀ p, p ∈ l → ratPos.nn (f p)) → ratPos.nn (lsumK f l)
  | [], _ => ratPos.nn_zero
  | p :: l, h => ratPos.nn_add _ _ (h p (List.Mem.head _)) (sum_nn f l (fun q hq => h q (List.Mem.tail _ hq)))

/-- The sum of s w + g - c x. -/
theorem sum_lin (s c : Q) (w g x : K3 → Q) : ∀ l : List K3,
    lsumK (fun p => A (A (M s (w p)) (g p)) (N (M c (x p)))) l
      = A (A (M s (lsumK w l)) (lsumK g l)) (N (M c (lsumK x l)))
  | [] => by
    show ratR.zero = A (A (M s ratR.zero) ratR.zero) (N (M c ratR.zero))
    lib_ring
  | p :: l => by
    show A (A (A (M s (w p)) (g p)) (N (M c (x p)))) (lsumK (fun p => A (A (M s (w p)) (g p)) (N (M c (x p)))) l)
      = A (A (M s (A (w p) (lsumK w l))) (A (g p) (lsumK g l))) (N (M c (A (x p) (lsumK x l))))
    rw [sum_lin s c w g x l]
    lib_ring

/-- **The Wiener size from the weighted H2 sum, uniformly in R.** -/
theorem wiener_h2 (R : Nat) (u : K3 → V) (s : Q)
    (hS : ratPos.nn (A (M s s) (N (lsumK (fun p => M (M (k2 p) (k2 p)) (M (vabs (u p)) (vabs (u p)))) (box R))))) :
    ratPos.nn (A (M (A (castN ratR 135) ratR.one) (M s s)) (N (M (A s s) (wX R u)))) := by
  have hp := sum_nn (fun p => A (A (M (M s s) (LatS.w4 p)) (M (M (k2 p) (k2 p)) (M (vabs (u p)) (vabs (u p)))))
      (N (M (A s s) (vabs (u p))))) (box R) (fun p hp => mode_ineq R p (BoxGood.box_mem R p hp) s (vabs (u p)))
  rw [sum_lin (M s s) (A s s) LatS.w4 (fun p => M (M (k2 p) (k2 p)) (M (vabs (u p)) (vabs (u p)))) (fun p => vabs (u p))
    (box R)] at hp
  have hl := LatS.lat_s R
  show ratPos.nn (A (M (A (castN ratR 135) ratR.one) (M s s)) (N (M (A s s) (lsumK (fun q => vabs (u q)) (box R)))))
  generalize lsumK LatS.w4 (box R) = W at hp hl
  generalize lsumK (fun p => M (M (k2 p) (k2 p)) (M (vabs (u p)) (vabs (u p)))) (box R) = S at hp hS
  generalize lsumK (fun q => vabs (u q)) (box R) = X at hp
  generalize castN ratR 135 = C at hl
  exact PpLip.nn_eq (show A (M (A C ratR.one) (M s s)) (N (M (A s s) X))
      = A (A (M (M s s) (A C (N W))) (A (M s s) (N S))) (A (A (M (M s s) W) S) (N (M (A s s) X))) by lib_ring)
    (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_mul _ _ (ratPos.nn_sq s) hl) hS) hp)

end WienerH2

#print axioms WienerH2.k2sq_ne
#print axioms WienerH2.mode_ineq
#print axioms WienerH2.sum_nn
#print axioms WienerH2.sum_lin
#print axioms WienerH2.wiener_h2
