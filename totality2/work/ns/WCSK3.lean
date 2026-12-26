/-
  ns/WCSK3.lean — T37 goal G795cnR3-S2c (the weighted Cauchy-Schwarz inequality D^2 <= X W): for f >= 0 and any w on
  modes, over any list of modes,
      (sum f)(sum f w^2) - (sum f w)^2 = sum_{i<j} f_i f_j (w_i - w_j)^2 >= 0                    (lag_eq, wcs)
  (a weighted Lagrange identity, by recursion on the list as lib/CauchySchwarz.lagrange). With f = |u_q| and
  w = |q|^2 this is D^2 <= X W (dxw) for the Wiener sizes X, D, W of ns/NonlinW, so the weighted nonlinear bound
  becomes sum |k|^2 |N_k| <= 192 X W.
    crossW, lagW, cross_eq, lag_eq, cross_nn, lag_nn, wcs, dxw
  Lean 4 core plus ns/EnsXD. Proofs by hand.
-/
import ns.EnsXD

namespace WCSK3
open Open.RQ LibRat LibRing GalerkinQ FlatV VAbs

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- sum_r a f_r (c - w_r)^2. -/
def crossW (f w : K3 → Q) (a c : Q) : List K3 → Q
  | [] => ratR.zero
  | q :: l => A (M (M a (f q)) (M (A c (N (w q))) (A c (N (w q))))) (crossW f w a c l)

/-- sum_{i<j} f_i f_j (w_i - w_j)^2. -/
def lagW (f w : K3 → Q) : List K3 → Q
  | [] => ratR.zero
  | q :: l => A (crossW f w (f q) (w q) l) (lagW f w l)

theorem cross_eq (f w : K3 → Q) (a c : Q) : ∀ l : List K3,
    crossW f w a c l = M a (A (A (M (M c c) (lsumK f l)) (N (M (A c c) (lsumK (fun q => M (f q) (w q)) l))))
      (lsumK (fun q => M (f q) (M (w q) (w q))) l))
  | [] => by
    show ratR.zero = M a (A (A (M (M c c) ratR.zero) (N (M (A c c) ratR.zero))) ratR.zero)
    lib_ring
  | q :: l => by
    show A (M (M a (f q)) (M (A c (N (w q))) (A c (N (w q))))) (crossW f w a c l)
      = M a (A (A (M (M c c) (A (f q) (lsumK f l))) (N (M (A c c) (A (M (f q) (w q)) (lsumK (fun q => M (f q) (w q)) l)))))
          (A (M (f q) (M (w q) (w q))) (lsumK (fun q => M (f q) (M (w q) (w q))) l)))
    rw [cross_eq f w a c l]
    generalize f q = x
    generalize w q = y
    generalize lsumK f l = S0
    generalize lsumK (fun q => M (f q) (w q)) l = S1
    generalize lsumK (fun q => M (f q) (M (w q) (w q))) l = S2
    lib_ring

/-- **The weighted Lagrange identity.** -/
theorem lag_eq (f w : K3 → Q) : ∀ l : List K3,
    A (M (lsumK f l) (lsumK (fun q => M (f q) (M (w q) (w q))) l))
      (N (M (lsumK (fun q => M (f q) (w q)) l) (lsumK (fun q => M (f q) (w q)) l))) = lagW f w l
  | [] => by
    show A (M ratR.zero ratR.zero) (N (M ratR.zero ratR.zero)) = ratR.zero
    lib_ring
  | q :: l => by
    show A (M (A (f q) (lsumK f l)) (A (M (f q) (M (w q) (w q))) (lsumK (fun q => M (f q) (M (w q) (w q))) l)))
        (N (M (A (M (f q) (w q)) (lsumK (fun q => M (f q) (w q)) l)) (A (M (f q) (w q)) (lsumK (fun q => M (f q) (w q)) l))))
      = A (crossW f w (f q) (w q) l) (lagW f w l)
    rw [← lag_eq f w l, cross_eq f w (f q) (w q) l]
    generalize f q = x
    generalize w q = y
    generalize lsumK f l = S0
    generalize lsumK (fun q => M (f q) (w q)) l = S1
    generalize lsumK (fun q => M (f q) (M (w q) (w q))) l = S2
    lib_ring

theorem cross_nn (f w : K3 → Q) (hf : ∀ q, ratPos.nn (f q)) (a c : Q) (ha : ratPos.nn a) :
    ∀ l : List K3, ratPos.nn (crossW f w a c l)
  | [] => ratPos.nn_zero
  | q :: l => ratPos.nn_add _ _ (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ ha (hf q)) (ratPos.nn_sq _))
      (cross_nn f w hf a c ha l)

theorem lag_nn (f w : K3 → Q) (hf : ∀ q, ratPos.nn (f q)) : ∀ l : List K3, ratPos.nn (lagW f w l)
  | [] => ratPos.nn_zero
  | q :: l => ratPos.nn_add _ _ (cross_nn f w hf (f q) (w q) (hf q) l) (lag_nn f w hf l)

/-- **Weighted Cauchy-Schwarz: (sum f w)^2 <= (sum f)(sum f w^2).** -/
theorem wcs (f w : K3 → Q) (hf : ∀ q, ratPos.nn (f q)) (l : List K3) :
    ratPos.nn (A (M (lsumK f l) (lsumK (fun q => M (f q) (M (w q) (w q))) l))
      (N (M (lsumK (fun q => M (f q) (w q)) l) (lsumK (fun q => M (f q) (w q)) l)))) := by
  rw [lag_eq]
  exact lag_nn f w hf l

/-- **D^2 <= X W for the Wiener sizes of ns/NonlinW.** -/
theorem dxw (R : Nat) (u : K3 → V) :
    ratPos.nn (A (M (lsumK (fun q => vabs (u q)) (box R)) (lsumK (fun q => M (k2 q) (M (k2 q) (vabs (u q)))) (box R)))
      (N (M (lsumK (fun q => M (k2 q) (vabs (u q))) (box R)) (lsumK (fun q => M (k2 q) (vabs (u q))) (box R))))) := by
  have e1 : lsumK (fun q => M (k2 q) (M (k2 q) (vabs (u q)))) (box R)
      = lsumK (fun q => M (vabs (u q)) (M (k2 q) (k2 q))) (box R) :=
    lsum_congr _ _ (fun q => by
      show M (k2 q) (M (k2 q) (vabs (u q))) = M (vabs (u q)) (M (k2 q) (k2 q))
      generalize k2 q = a
      generalize vabs (u q) = b
      lib_ring) (box R)
  have e2 : lsumK (fun q => M (k2 q) (vabs (u q))) (box R) = lsumK (fun q => M (vabs (u q)) (k2 q)) (box R) :=
    lsum_congr _ _ (fun q => by
      show M (k2 q) (vabs (u q)) = M (vabs (u q)) (k2 q)
      generalize k2 q = a
      generalize vabs (u q) = b
      lib_ring) (box R)
  rw [e1, e2]
  exact wcs (fun q => vabs (u q)) k2 (fun q => vabs_nn (u q)) (box R)

end WCSK3

#print axioms WCSK3.crossW
#print axioms WCSK3.lagW
#print axioms WCSK3.cross_eq
#print axioms WCSK3.lag_eq
#print axioms WCSK3.cross_nn
#print axioms WCSK3.lag_nn
#print axioms WCSK3.wcs
#print axioms WCSK3.dxw
