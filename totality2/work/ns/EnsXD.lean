/-
  ns/EnsXD.lean — T37 goal G795cnR3-S1 (enstrophy from the two Wiener sizes): for every field u on the box,
      E(u) = sum_box |k|^2 |u_k|^2 <= X(u) D(u),     X = sum_box |u_k|_1,  D = sum_box |k|^2 |u_k|_1
  (|.|^2 = vnorm2, |.|_1 = vabs; X, D are wX, wD of ns/PicardBall). This is the link from the Wiener-norm runs of
  ns/MidRun (which bound X and h nu D) to the enstrophy bound of the open cell MidRunExists (ns/MidRunR3): a run
  with X_t <= B and D(mid) <= c' nu^2 / B at every midpoint has E(mid) <= c' nu^2.
    lsum_prod   sum g <= (sum f)(sum w) when g <= f w termwise and f, w >= 0
    term_le     |k|^2 |v|^2 <= |v|_1 (|k|^2 |v|_1)
    ens_xd      the statement
  Lean 4 core plus ns/ResSq, ns/PicardBall, ns/CNEnergyBox. Proofs by hand.
-/
import ns.ResSq
import ns.PicardBall
import ns.CNEnergyBox

namespace EnsXD
open Open.RQ LibRat LibRing GalerkinQ FlatV VAbs

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **sum g <= (sum f)(sum w) when g <= f w termwise and f, w >= 0.** -/
theorem lsum_prod (f w g : K3 → Q) (hf : ∀ k, ratPos.nn (f k)) (hw : ∀ k, ratPos.nn (w k))
    (hg : ∀ k, ratPos.nn (A (M (f k) (w k)) (N (g k)))) :
    ∀ l : List K3, ratPos.nn (A (M (lsumK f l) (lsumK w l)) (N (lsumK g l)))
  | [] => CxBd.nn_eq _ ratR.zero (by show A (M ratR.zero ratR.zero) (N ratR.zero) = ratR.zero; lib_ring) ratPos.nn_zero
  | k :: l => by
    have ih := lsum_prod f w g hf hw hg l
    have hF := ResSq.lsum_nn f hf l
    have hW := ResSq.lsum_nn w hw l
    show ratPos.nn (A (M (A (f k) (lsumK f l)) (A (w k) (lsumK w l))) (N (A (g k) (lsumK g l))))
    revert ih hF hW
    generalize lsumK f l = F
    generalize lsumK w l = W
    generalize lsumK g l = G
    intro ih hF hW
    exact CxBd.nn_eq _ (A (A (A (M (f k) (w k)) (N (g k))) (A (M F W) (N G))) (A (M (f k) W) (M F (w k))))
      (by lib_ring)
      (ratPos.nn_add _ _ (ratPos.nn_add _ _ (hg k) ih)
        (ratPos.nn_add _ _ (ratPos.nn_mul _ _ (hf k) hW) (ratPos.nn_mul _ _ hF (hw k))))

/-- **|k|^2 |v|^2 <= |v|_1 (|k|^2 |v|_1).** -/
theorem term_le (k : K3) (v : V) : ratPos.nn (A (M (vabs v) (M (k2 k) (vabs v))) (N (M (k2 k) (vnorm2 v)))) :=
  CxBd.nn_eq _ (M (k2 k) (A (M (vabs v) (vabs v)) (N (vnorm2 v)))) (by lib_ring)
    (ratPos.nn_mul _ _ (CNEnergyBox.k2_nn k) (ResSq.vnorm_le v))

/-- **E(u) <= X(u) D(u).** -/
theorem ens_xd (R : Nat) (u : K3 → V) :
    ratPos.nn (A (M (PicardBall.wX R u) (PicardBall.wD R u)) (N (enstrophy R u))) := by
  unfold enstrophy
  rw [qsum_lsum]
  exact lsum_prod (fun q => vabs (u q)) (fun q => M (k2 q) (vabs (u q))) (fun k => mulQ (k2 k) (vnorm2 (u k)))
    (fun q => vabs_nn (u q)) (fun q => ratPos.nn_mul _ _ (CNEnergyBox.k2_nn q) (vabs_nn (u q)))
    (fun q => term_le q (u q)) (box R)

end EnsXD

#print axioms EnsXD.lsum_prod
#print axioms EnsXD.term_le
#print axioms EnsXD.ens_xd
