/-
  ns/GridStepBIn.lean — T37 goal NS-CN1c-9e4j (3m) (the acute condition only at grid points): ns/GridStepB with the
  acute hypotheses hac, hacP required only at grid lists v of length m with every coordinate at most 2K, which is
  where the proofs use them (the fixed point of ns/GridFix.grid_fix lies in the grid). With the old form the
  condition had to hold also off the grid, which forced the clamp-plus-overshoot extension of ns/GridHP and its loss
  (the sum of the squared box bounds) in the gap condition; on the grid no extension is needed.
    grid_acute_bi, grid_step_bi, grid_step_abi   the statements
  Lean 4 core plus ns/GridStepA. Proofs by hand.
-/
import ns.GridStepA

namespace GridStepBIn
open Kuhn3 LibRat LibRing BoxClamp ClampFix GridMap GridFix GridLip AcuteSum AcuteFix

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem grid_acute_bi (dec : DecidableEq Kuhn10.Cfg) (c K m : Nat) (hc : c + 1 = K + K) (h L dY lam e Asq : Q)
    (hh : ratPos.nn h) (hdY : ratPos.nn dY) (hLn : ratPos.nn L) (hlam : ratPos.nn lam) (he : ratPos.nn e)
    (hne : e ≠ zeroQ) (y : List Nat → Nat → Q)
    (hy : ∀ v w, v.length = m → w.length = m → (∀ q, q < m → atN v q ≤ atN w q + 1 ∧ atN w q ≤ atN v q + 1) →
      ∀ q, q < m → ratPos.nn (A dY (A (y v q) (N (y w q)))) ∧ ratPos.nn (A dY (N (A (y v q) (N (y w q))))))
    (hL : ratPos.nn (A (A L (N dY)) (N h)))
    (hρL : ratPos.nn (A (M h (castN ratR K)) (N L)))
    (hac : ∀ v, v.length = m → (∀ q, q < m → atN v q ≤ K + K) → ratPos.nn (A (A
      (A (sumQ (fun i => M (A (gs h K v i) (N (y v i))) (gs h K v i)) m)
        (sumQ (fun i => M (A (gs h K v i) (N (y v i))) (gs h K v i)) m))
      (N (M lam (sumQ (fun i => M (gs h K v i) (gs h K v i)) m)))) (M lam Asq)))
    (hgap : ratPos.nn (A (A (A
      (M lam (M (A (M h (castN ratR K)) (N L)) (A (M h (castN ratR K)) (N L)))) (N (M lam Asq)))
      (N (A (sumQ (fun _ => M L (M h (castN ratR K))) m) (sumQ (fun _ => M L (M h (castN ratR K))) m)))) (N e))) :
    ∃ v : List Nat, v.length = m ∧ (∀ q, q < m → atN v q ≤ K + K) ∧ ∀ q, q < m →
      ratPos.nn (A L (N (A (y v q) (N (gs h K v q))))) ∧ ratPos.nn (A L (A (y v q) (N (gs h K v q)))) := by
  have hlip : ∀ v w, v.length = m → w.length = m → (∀ q, q < m → atN v q ≤ atN w q + 1 ∧ atN w q ≤ atN v q + 1) →
      ∀ q, q < m → ratPos.nn (A (A L (disp h K y v q)) (N (disp h K y w q))) := by
    intro v w hv hw hn q hq
    have hyq := hy v w hv hw hn q hq
    exact grid_lip h L dY hh hdY K y v w q (hn q hq).1 hyq.1 hyq.2 hL
  obtain ⟨v, hvl, hvb, hD⟩ := grid_fix dec c K m hc h L hh y hlip
  refine ⟨v, hvl, fun q hq => (by rw [← hc]; exact hvb q hq), ?_⟩
  have hb : ∀ q, q < m → atN v q ≤ K + K := fun q hq => by
    rw [← hc]
    exact hvb q hq
  exact all_free m (M h (castN ratR K)) L lam e Asq (fun i => gs h K v i) (fun i => y v i) hLn hρL hlam he hne
    (fun i hi => (gs_box h hh K v i (hb i hi)).1)
    (fun i hi => (gs_box h hh K v i (hb i hi)).2)
    (fun i hi => (hD i hi).2)
    (fun i hi => ratPos.nn_add _ _ hLn (hD i hi).1)
    (hac v hvl hb) hgap

theorem grid_step_bi (dec : DecidableEq Kuhn10.Cfg) (c K m : Nat) (hc : c + 1 = K + K) (h L Lp lam e Asq : Q)
    (hh : ratPos.nn h) (hLp : ratPos.nn Lp) (hLn : ratPos.nn L) (hlam : ratPos.nn lam) (hl0 : lam ≠ zeroQ)
    (he : ratPos.nn e) (hne : e ≠ zeroQ) (P y : List Nat → Nat → Q)
    (hyd : ∀ v q, y v q = A (gs h K v q) (N (M lam (P v q))))
    (hP : ∀ v w, v.length = m → w.length = m → (∀ q, q < m → atN v q ≤ atN w q + 1 ∧ atN w q ≤ atN v q + 1) →
      ∀ q, q < m → ratPos.nn (A Lp (N (A (P v q) (N (P w q))))) ∧ ratPos.nn (A Lp (A (P v q) (N (P w q)))))
    (hL : ratPos.nn (A (A L (N (A h (M lam Lp)))) (N h)))
    (hρL : ratPos.nn (A (M h (castN ratR K)) (N L)))
    (hac : ∀ v, v.length = m → (∀ q, q < m → atN v q ≤ K + K) → ratPos.nn (A (A
      (A (sumQ (fun i => M (A (gs h K v i) (N (y v i))) (gs h K v i)) m)
        (sumQ (fun i => M (A (gs h K v i) (N (y v i))) (gs h K v i)) m))
      (N (M lam (sumQ (fun i => M (gs h K v i) (gs h K v i)) m)))) (M lam Asq)))
    (hgap : ratPos.nn (A (A (A
      (M lam (M (A (M h (castN ratR K)) (N L)) (A (M h (castN ratR K)) (N L)))) (N (M lam Asq)))
      (N (A (sumQ (fun _ => M L (M h (castN ratR K))) m) (sumQ (fun _ => M L (M h (castN ratR K))) m)))) (N e))) :
    ∃ v : List Nat, v.length = m ∧ (∀ q, q < m → atN v q ≤ K + K) ∧ ∀ q, q < m →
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
  obtain ⟨v, hvl, hvb, hv⟩ := grid_acute_bi dec c K m hc h L (A h (M lam Lp)) lam e Asq hh hdY hLn hlam he hne
    y hy hL hρL hac hgap
  refine ⟨v, hvl, hvb, fun q hq => ?_⟩
  exact GridZero.step_bound L lam (gs h K v q) (y v q) (P v q) hlam hl0 (hyd v q) (hv q hq).1 (hv q hq).2

theorem grid_step_abi (dec : DecidableEq Kuhn10.Cfg) (c K m : Nat) (hc : c + 1 = K + K) (h L Lp lam e Asq : Q)
    (hh : ratPos.nn h) (hLp : ratPos.nn Lp) (hLn : ratPos.nn L) (hlam : ratPos.nn lam) (hl0 : lam ≠ zeroQ)
    (he : ratPos.nn e) (hne : e ≠ zeroQ) (P : List Nat → Nat → Q)
    (hP : ∀ v w, v.length = m → w.length = m → (∀ q, q < m → atN v q ≤ atN w q + 1 ∧ atN w q ≤ atN v q + 1) →
      ∀ q, q < m → ratPos.nn (A Lp (N (A (P v q) (N (P w q))))) ∧ ratPos.nn (A Lp (A (P v q) (N (P w q)))))
    (hL : ratPos.nn (A (A L (N (A h (M lam Lp)))) (N h)))
    (hρL : ratPos.nn (A (M h (castN ratR K)) (N L)))
    (hacP : ∀ v, v.length = m → (∀ q, q < m → atN v q ≤ K + K) → ratPos.nn (A (A (A (sumQ (fun i => M (P v i) (gs h K v i)) m)
      (sumQ (fun i => M (P v i) (gs h K v i)) m)) (N (sumQ (fun i => M (gs h K v i) (gs h K v i)) m))) Asq))
    (hgap : ratPos.nn (A (A (A
      (M lam (M (A (M h (castN ratR K)) (N L)) (A (M h (castN ratR K)) (N L)))) (N (M lam Asq)))
      (N (A (sumQ (fun _ => M L (M h (castN ratR K))) m) (sumQ (fun _ => M L (M h (castN ratR K))) m)))) (N e))) :
    ∃ v : List Nat, v.length = m ∧ (∀ q, q < m → atN v q ≤ K + K) ∧ ∀ q, q < m →
      ratPos.nn (A (M L (invQ lam)) (N (P v q))) ∧ ratPos.nn (A (M L (invQ lam)) (P v q)) :=
  grid_step_bi dec c K m hc h L Lp lam e Asq hh hLp hLn hlam hl0 he hne P
    (fun v q => A (gs h K v q) (N (M lam (P v q)))) (fun _ _ => rfl) hP hL hρL
    (fun v hv hb => AcuteP.acute_p m lam Asq (fun i => gs h K v i) (fun i => A (gs h K v i) (N (M lam (P v i))))
      (fun i => P v i) hlam (fun _ => rfl) (hacP v hv hb))
    hgap

end GridStepBIn

#print axioms GridStepBIn.grid_acute_bi
#print axioms GridStepBIn.grid_step_bi
#print axioms GridStepBIn.grid_step_abi
