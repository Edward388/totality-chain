/-
  ns/GridStep.lean — T37 goal NS-CN1c-7 (an approximate zero of a Lipschitz field on the grid): take the step
  y(v) = s(v) − λP(v) with s = gs h K v (ns/GridMap). If P changes by at most Lp between grid neighbours,
  L ≥ 2h + λLp, the acute condition holds at every grid point and the box is large (as in ns/GridAcute), then some
  grid point v has |P_q(v)| ≤ L/λ for every q < m (ns/StepLip, ns/GridAcute, ns/GridZero.step_bound).
    grid_step  the statement
  Lean 4 core plus ns/GridAcute, ns/StepLip, ns/GridZero. Proofs by hand.
-/
import ns.GridAcute
import ns.StepLip
import ns.GridZero

namespace GridStep
open Kuhn3 LibRat LibRing GridMap AcuteSum

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **An approximate zero of a Lipschitz field on the grid.** -/
theorem grid_step (dec : DecidableEq Kuhn10.Cfg) (c K m : Nat) (hc : c + 1 = K + K) (h L Lp lam e Asq : Q)
    (hh : ratPos.nn h) (hLp : ratPos.nn Lp) (hLn : ratPos.nn L) (hlam : ratPos.nn lam) (hl0 : lam ≠ zeroQ)
    (he : ratPos.nn e) (hne : e ≠ zeroQ) (P y : List Nat → Nat → Q)
    (hyd : ∀ v q, y v q = A (gs h K v q) (N (M lam (P v q))))
    (hP : ∀ v w, v.length = m → w.length = m → (∀ q, q < m → atN v q ≤ atN w q + 1 ∧ atN w q ≤ atN v q + 1) →
      ∀ q, q < m → ratPos.nn (A Lp (N (A (P v q) (N (P w q))))) ∧ ratPos.nn (A Lp (A (P v q) (N (P w q)))))
    (hL : ratPos.nn (A (A L (N (A h (M lam Lp)))) (N h)))
    (hρL : ratPos.nn (A (M h (castN ratR K)) (N L)))
    (hac : ∀ v, ratPos.nn (A (A
      (A (sumQ (fun i => M (A (gs h K v i) (N (y v i))) (gs h K v i)) m)
        (sumQ (fun i => M (A (gs h K v i) (N (y v i))) (gs h K v i)) m))
      (N (M lam (sumQ (fun i => M (gs h K v i) (gs h K v i)) m)))) (M lam Asq)))
    (hgap : ratPos.nn (A (A (A
      (M lam (M (A (M h (castN ratR K)) (N L)) (A (M h (castN ratR K)) (N L)))) (N (M lam Asq)))
      (N (A (sumQ (fun _ => M L (M h (castN ratR K))) m) (sumQ (fun _ => M L (M h (castN ratR K))) m)))) (N e))) :
    ∃ v : List Nat, v.length = m ∧ ∀ q, q < m →
      ratPos.nn (A (M L (invQ lam)) (N (P v q))) ∧ ratPos.nn (A (M L (invQ lam)) (P v q)) := by
  have hdY : ratPos.nn (A h (M lam Lp)) := ratPos.nn_add _ _ hh (ratPos.nn_mul _ _ hlam hLp)
  have hy : ∀ v w, v.length = m → w.length = m →
      (∀ q, q < m → atN v q ≤ atN w q + 1 ∧ atN w q ≤ atN v q + 1) →
      ∀ q, q < m → ratPos.nn (A (A h (M lam Lp)) (A (y v q) (N (y w q)))) ∧
        ratPos.nn (A (A h (M lam Lp)) (N (A (y v q) (N (y w q))))) := by
    intro v w hv hw hn q hq
    have hs1 := gs_close h hh K v w q (hn q hq).1
    have hs2' := gs_close h hh K w v q (hn q hq).2
    have hs2 : ratPos.nn (A h (A (gs h K v q) (N (gs h K w q)))) :=
      StepLip.nn_of_eq' hs2' (by lib_ring)
    have hp := hP v w hv hw hn q hq
    rw [hyd v q, hyd w q]
    exact StepLip.step_lip h lam Lp (gs h K v q) (gs h K w q) (P v q) (P w q) hlam hs1 hs2 hp.1 hp.2
  obtain ⟨v, hvl, hv⟩ := GridAcute.grid_acute dec c K m hc h L (A h (M lam Lp)) lam e Asq hh hdY hLn hlam he hne
    y hy hL hρL hac hgap
  refine ⟨v, hvl, fun q hq => ?_⟩
  exact GridZero.step_bound L lam (gs h K v q) (y v q) (P v q) hlam hl0 (hyd v q) (hv q hq).1 (hv q hq).2

end GridStep

#print axioms GridStep.grid_step
