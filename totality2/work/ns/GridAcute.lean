/-
  ns/GridAcute.lean — T37 goal NS-CN1c-6 (assembly: an approximate zero on the grid): put the grid {0, …, 2K}ᵐ into
  the box [−ρ, ρ]ᵐ (ρ = hK, ns/GridMap) and let y(v) be the unclamped target at the grid point v. If the targets of
  grid neighbours differ by at most dY, L ≥ dY + h, the λ-scaled acute condition holds at every grid point, and the
  box is large (λ((ρ − L)² − A) ≥ 2mLρ + e, e > 0), then some grid point v has |y(v)_q − s(v)_q| ≤ L for every q < m
  (ns/GridFix, ns/GridLip, ns/AcuteFix). With y = s − λP(s) this is |λP_q(s)| ≤ L (then ns/ScaleBack).
    grid_acute  the statement
  Lean 4 core plus ns/GridLip, ns/AcuteFix. Proofs by hand.
-/
import ns.GridLip
import ns.AcuteFix

namespace GridAcute
open Kuhn3 LibRat LibRing BoxClamp ClampFix GridMap GridFix GridLip AcuteSum AcuteFix

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **An approximate zero of the step on the grid.** -/
theorem grid_acute (dec : DecidableEq Kuhn10.Cfg) (c K m : Nat) (hc : c + 1 = K + K) (h L dY lam e Asq : Q)
    (hh : ratPos.nn h) (hdY : ratPos.nn dY) (hLn : ratPos.nn L) (hlam : ratPos.nn lam) (he : ratPos.nn e)
    (hne : e ≠ zeroQ) (y : List Nat → Nat → Q)
    (hy : ∀ v w, v.length = m → w.length = m → (∀ q, q < m → atN v q ≤ atN w q + 1 ∧ atN w q ≤ atN v q + 1) →
      ∀ q, q < m → ratPos.nn (A dY (A (y v q) (N (y w q)))) ∧ ratPos.nn (A dY (N (A (y v q) (N (y w q))))))
    (hL : ratPos.nn (A (A L (N dY)) (N h)))
    (hρL : ratPos.nn (A (M h (castN ratR K)) (N L)))
    (hac : ∀ v, ratPos.nn (A (A
      (A (sumQ (fun i => M (A (gs h K v i) (N (y v i))) (gs h K v i)) m)
        (sumQ (fun i => M (A (gs h K v i) (N (y v i))) (gs h K v i)) m))
      (N (M lam (sumQ (fun i => M (gs h K v i) (gs h K v i)) m)))) (M lam Asq)))
    (hgap : ratPos.nn (A (A (A
      (M lam (M (A (M h (castN ratR K)) (N L)) (A (M h (castN ratR K)) (N L)))) (N (M lam Asq)))
      (N (A (sumQ (fun _ => M L (M h (castN ratR K))) m) (sumQ (fun _ => M L (M h (castN ratR K))) m)))) (N e))) :
    ∃ v : List Nat, v.length = m ∧ ∀ q, q < m →
      ratPos.nn (A L (N (A (y v q) (N (gs h K v q))))) ∧ ratPos.nn (A L (A (y v q) (N (gs h K v q)))) := by
  have hlip : ∀ v w, v.length = m → w.length = m → (∀ q, q < m → atN v q ≤ atN w q + 1 ∧ atN w q ≤ atN v q + 1) →
      ∀ q, q < m → ratPos.nn (A (A L (disp h K y v q)) (N (disp h K y w q))) := by
    intro v w hv hw hn q hq
    have hyq := hy v w hv hw hn q hq
    exact grid_lip h L dY hh hdY K y v w q (hn q hq).1 hyq.1 hyq.2 hL
  obtain ⟨v, hvl, hvb, hD⟩ := grid_fix dec c K m hc h L hh y hlip
  refine ⟨v, hvl, ?_⟩
  have hb : ∀ q, q < m → atN v q ≤ K + K := fun q hq => by
    rw [← hc]
    exact hvb q hq
  exact all_free m (M h (castN ratR K)) L lam e Asq (fun i => gs h K v i) (fun i => y v i) hLn hρL hlam he hne
    (fun i hi => (gs_box h hh K v i (hb i hi)).1)
    (fun i hi => (gs_box h hh K v i (hb i hi)).2)
    (fun i hi => (hD i hi).2)
    (fun i hi => ratPos.nn_add _ _ hLn (hD i hi).1)
    (hac v) hgap

end GridAcute

#print axioms GridAcute.grid_acute
