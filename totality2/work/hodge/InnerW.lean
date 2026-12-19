/-
  hodge/InnerW.lean — HODGE goal HC-T3c-3g4e4 (the inner-cell bound w of hodge/RsumCloseC from one index on): if
  the pulled-back form has a modulus on the simplex, i.e. for the bound W there is delta' such that any two points
  of the simplex at distance at most delta' (coordinatewise) give pulled-back forms eventually within W, and the
  grid is fine (1/k <= delta'), then for all the finitely many inner cells c of the grid k and sub-cells j of
  side 1/(k m) the lifted point (m c + j)/(k m) and the corner c/k give values within W from one index on (the
  hypothesis hw of hodge/RsumCloseC.rsum_close_c and hodge/CornerBd.rsum_close_ev).
    inner_one   one inner cell, all its sub-cells
    inner_w     all inner cells
  Lean 4 core plus hodge/CornerBd, hodge/CellClose, hodge/CornerLift, hodge/OkClose, hodge/CubeList. Proofs by hand.
-/
import hodge.CornerBd
import hodge.CellClose
import hodge.CornerLift
import hodge.OkClose
import hodge.CubeList

namespace InnerW
open Open.HodgeF LibRat Open.RQ LibRing BdLip CornerSum CubeList CornerLift CubeRegroup CornerCube FineSplit GBd
  CellDiff CellTotal CellCount CornerCnt RsumGrid

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **One inner cell: all sub-cells from one index on.** -/
theorem inner_one (σ : SSimplex) (ω : Form) (k m : Nat) (hk : 0 < k) (hm : 0 < m) (hkm : 0 < k * m) (W δ' : Q)
    (hδ : ratPos.nn (A δ' (N (invQ (qN k)))))
    (hU : ∀ t t', InSimplex σ.d t → InSimplex σ.d t' → CloseL t t' δ' → ∃ n0, ∀ n, n0 ≤ n →
      GBd (gsub (pullForm σ ω t n) (pullForm σ ω t' n)) W)
    (c : List Nat) (hc : c ∈ corners σ.d k) :
    ∃ n0, ∀ j, j ∈ cube σ.d m → ∀ n, n0 ≤ n → GBd (gsub (ptK σ ω (k * m) n (liftC m c j)) (ptK σ ω k n c)) W :=
  FinN.fin_N (fun j n => GBd (gsub (ptK σ ω (k * m) n (liftC m c j)) (ptK σ ω k n c)) W) (cube σ.d m)
    (fun j hj => by
      obtain ⟨hjl, hjm⟩ := cube_mem σ.d m j hj
      have hcl : c.length = j.length := (CornerMem.corners_mem σ.d k c hc).1.trans hjl.symm
      have hl := lift_mem σ.d k m c j hc hjl hjm
      exact hU _ _ (CornerSimp.corner_simp σ.d (k * m) hkm _ hl) (CornerSimp.corner_simp σ.d k hk c hc)
        (OkClose.close_mono _ _ δ' _ hδ (CellClose.close_lift k m hk hm c j hcl hjm)))

/-- **All inner cells from one index on** (the hypothesis hw of hodge/RsumCloseC). -/
theorem inner_w (σ : SSimplex) (ω : Form) (k m : Nat) (hk : 0 < k) (hm : 0 < m) (hkm : 0 < k * m) (W δ' : Q)
    (hδ : ratPos.nn (A δ' (N (invQ (qN k)))))
    (hU : ∀ t t', InSimplex σ.d t → InSimplex σ.d t' → CloseL t t' δ' → ∃ n0, ∀ n, n0 ≤ n →
      GBd (gsub (pullForm σ ω t n) (pullForm σ ω t' n)) W) :
    ∃ n0, ∀ n, n0 ≤ n → ∀ c, c ∈ cube σ.d (k + 1) → sumN c + σ.d ≤ k → ∀ j, j ∈ cube σ.d m →
      GBd (gsub (ptK σ ω (k * m) n (liftC m c j)) (ptK σ ω k n c)) W := by
  obtain ⟨n0, h⟩ := FinN.fin_N (fun c n => sumN c + σ.d ≤ k → ∀ j, j ∈ cube σ.d m →
      GBd (gsub (ptK σ ω (k * m) n (liftC m c j)) (ptK σ ω k n c)) W) (cube σ.d (k + 1))
    (fun c hc => by
      cases Nat.lt_or_ge k (sumN c + σ.d) with
      | inl hlt => exact ⟨0, fun _ _ hs => absurd (Nat.lt_of_lt_of_le hlt hs) (Nat.lt_irrefl k)⟩
      | inr hs =>
        have hcc : c ∈ corners σ.d k := CornerMem.corners_of σ.d k c (cube_mem σ.d (k + 1) c hc).1 hs
        obtain ⟨n1, h1⟩ := inner_one σ ω k m hk hm hkm W δ' hδ hU c hcc
        exact ⟨n1, fun n hn _ j hj => h1 j hj n hn⟩)
  exact ⟨n0, fun n hn c hc hs j hj => h c hc n hn hs j hj⟩

end InnerW

#print axioms InnerW.inner_one
#print axioms InnerW.inner_w
