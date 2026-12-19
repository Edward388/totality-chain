/-
  hodge/RsumCloseC.lean — HODGE goal HC-T3c-3g4c (the two Riemann sums are close, bounds on the corners only):
  hodge/RsumGrid.rsum_close with the bounds |F| <= B, |G| <= B asked only at the corners read by the two sums,
  F = ptK (k m) on corners d (k m) and G = ptK k on corners d k (by hodge/CellCountC.total_cnt_c). These are the
  points c / k of the simplex, where the uniform bound of hodge/UnifBd applies.
    rsum_close_c    the statement
  Lean 4 core plus hodge/RsumGrid, hodge/CellCountC. Proofs by hand.
-/
import hodge.RsumGrid
import hodge.CellCountC

namespace RsumCloseC
open Open.HodgeF LibRat Open.RQ LibRing BdLip CornerSum CubeList CornerLift CubeRegroup CornerCube FineSplit GBd
  CellDiff CellTotal CellCount CornerCnt RsumGrid

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **The two Riemann sums are close**, with the bounds asked on the corners only. -/
theorem rsum_close_c (σ : SSimplex) (ω : Form) (k m n : Nat) (hm : 0 < m)
    (hr : M (powQ (invQ (qN (k * m))) σ.d) (castN ratR (m ^ σ.d)) = powQ (invQ (qN k)) σ.d)
    (hP : ratPos.nn (powQ (invQ (qN (k * m))) σ.d)) (w B : Q) (hB : ratPos.nn B)
    (hw : ∀ c, c ∈ cube σ.d (k + 1) → sumN c + σ.d ≤ k → ∀ j, j ∈ cube σ.d m →
      GBd (gsub (ptK σ ω (k * m) n (liftC m c j)) (ptK σ ω k n c)) w)
    (hF : ∀ x, x ∈ corners σ.d (k * m) → GBd (ptK σ ω (k * m) n x) B)
    (hG : ∀ x, x ∈ corners σ.d k → GBd (ptK σ ω k n x) B) :
    ∃ nb : Nat, bin σ.d k + nb = bin σ.d (k + σ.d) ∧
      GBd (gsub (rsumS σ ω (k * m) n) (rsumS σ ω k n))
        (M (powQ (invQ (qN (k * m))) σ.d)
          (A (M (castN ratR (bin σ.d k)) (M (castN ratR (m ^ σ.d)) w))
            (M (castN ratR nb) (M (castN ratR (m ^ σ.d)) (A B B))))) := by
  obtain ⟨nb, hnb, t⟩ := CellCountC.total_cnt_c σ.d k m hm (ptK σ ω (k * m) n) (ptK σ ω k n) w B hB hw hF hG
  refine ⟨nb, hnb, ?_⟩
  rw [diff_scaled σ ω k m n hr]
  exact gbd_sc _ hP _ _ t

end RsumCloseC

#print axioms RsumCloseC.rsum_close_c
