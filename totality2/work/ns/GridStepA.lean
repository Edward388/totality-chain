/-
  ns/GridStepA.lean — T37 goal NS-CN1c-7 (the grid zero from the plain acute condition): ns/GridStep.grid_step with
  its scaled acute hypothesis supplied by ns/AcuteP.acute_p, so the field only needs 2(P, s) ≥ |s|² − A at every
  grid point s = gs h K v.
    grid_step_a  the statement
  Lean 4 core plus ns/GridStep, ns/AcuteP. Proofs by hand.
-/
import ns.GridStep
import ns.AcuteP

namespace GridStepA
open Kuhn3 LibRat LibRing GridMap AcuteSum

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **An approximate zero of a Lipschitz acute field on the grid.** -/
theorem grid_step_a (dec : DecidableEq Kuhn10.Cfg) (c K m : Nat) (hc : c + 1 = K + K) (h L Lp lam e Asq : Q)
    (hh : ratPos.nn h) (hLp : ratPos.nn Lp) (hLn : ratPos.nn L) (hlam : ratPos.nn lam) (hl0 : lam ≠ zeroQ)
    (he : ratPos.nn e) (hne : e ≠ zeroQ) (P : List Nat → Nat → Q)
    (hP : ∀ v w, v.length = m → w.length = m → (∀ q, q < m → atN v q ≤ atN w q + 1 ∧ atN w q ≤ atN v q + 1) →
      ∀ q, q < m → ratPos.nn (A Lp (N (A (P v q) (N (P w q))))) ∧ ratPos.nn (A Lp (A (P v q) (N (P w q)))))
    (hL : ratPos.nn (A (A L (N (A h (M lam Lp)))) (N h)))
    (hρL : ratPos.nn (A (M h (castN ratR K)) (N L)))
    (hacP : ∀ v, ratPos.nn (A (A (A (sumQ (fun i => M (P v i) (gs h K v i)) m)
      (sumQ (fun i => M (P v i) (gs h K v i)) m)) (N (sumQ (fun i => M (gs h K v i) (gs h K v i)) m))) Asq))
    (hgap : ratPos.nn (A (A (A
      (M lam (M (A (M h (castN ratR K)) (N L)) (A (M h (castN ratR K)) (N L)))) (N (M lam Asq)))
      (N (A (sumQ (fun _ => M L (M h (castN ratR K))) m) (sumQ (fun _ => M L (M h (castN ratR K))) m)))) (N e))) :
    ∃ v : List Nat, v.length = m ∧ ∀ q, q < m →
      ratPos.nn (A (M L (invQ lam)) (N (P v q))) ∧ ratPos.nn (A (M L (invQ lam)) (P v q)) :=
  GridStep.grid_step dec c K m hc h L Lp lam e Asq hh hLp hLn hlam hl0 he hne P
    (fun v q => A (gs h K v q) (N (M lam (P v q)))) (fun _ _ => rfl) hP hL hρL
    (fun v => AcuteP.acute_p m lam Asq (fun i => gs h K v i) (fun i => A (gs h K v i) (N (M lam (P v i))))
      (fun i => P v i) hlam (fun _ => rfl) (hacP v))
    hgap

end GridStepA

#print axioms GridStepA.grid_step_a
