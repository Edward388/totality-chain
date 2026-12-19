/-
  hodge/CornerBd.lean — HODGE goal HC-T3c-3g4e3 (the Riemann-sum comparison from index n0 on): a bound L of the
  pulled-back form on the simplex (eventually in n at each point, hodge/FormBd) holds at all the finitely many corner
  points c / k of the grid k from one index on (hodge/CornerSimp puts c / k in the simplex, hodge/FinN gives one
  index for the finite corner list). With the inner-cell bound w also from some index on, the two Riemann sums of
  the grids k and k m are close from one index on (hodge/RsumCloseC.rsum_close_c at every later n).
    corner_bd       the corner bound from one index on
    rsum_close_ev   the comparison from one index on
  Lean 4 core plus hodge/RsumCloseC, hodge/CornerSimp, hodge/FinN. Proofs by hand.
-/
import hodge.RsumCloseC
import hodge.CornerSimp
import hodge.FinN

namespace CornerBd
open Open.HodgeF LibRat Open.RQ LibRing BdLip CornerSum CubeList CornerLift CubeRegroup CornerCube FineSplit GBd
  CellDiff CellTotal CellCount CornerCnt RsumGrid

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **One index for the bound at all corners of the grid k.** -/
theorem corner_bd (σ : SSimplex) (ω : Form) (L : Q)
    (hL : ∀ t, InSimplex σ.d t → ∃ n0, ∀ n, n0 ≤ n → GBd (pullForm σ ω t n) L) (k : Nat) (hk : 0 < k) :
    ∃ n0, ∀ c, c ∈ corners σ.d k → ∀ n, n0 ≤ n → GBd (ptK σ ω k n c) L :=
  FinN.fin_N (fun c n => GBd (ptK σ ω k n c) L) (corners σ.d k)
    (fun c hc => hL (CornerSimp.cornerPt k c) (CornerSimp.corner_simp σ.d k hk c hc))

/-- **The two Riemann sums are close from one index on.** -/
theorem rsum_close_ev (σ : SSimplex) (ω : Form) (k m : Nat) (hk : 0 < k) (hkm : 0 < k * m) (hm : 0 < m)
    (hr : M (powQ (invQ (qN (k * m))) σ.d) (castN ratR (m ^ σ.d)) = powQ (invQ (qN k)) σ.d)
    (hP : ratPos.nn (powQ (invQ (qN (k * m))) σ.d)) (w L : Q) (hLn : ratPos.nn L)
    (hL : ∀ t, InSimplex σ.d t → ∃ n0, ∀ n, n0 ≤ n → GBd (pullForm σ ω t n) L)
    (hw : ∃ n0, ∀ n, n0 ≤ n → ∀ c, c ∈ cube σ.d (k + 1) → sumN c + σ.d ≤ k → ∀ j, j ∈ cube σ.d m →
      GBd (gsub (ptK σ ω (k * m) n (liftC m c j)) (ptK σ ω k n c)) w) :
    ∃ n0, ∀ n, n0 ≤ n → ∃ nb : Nat, bin σ.d k + nb = bin σ.d (k + σ.d) ∧
      GBd (gsub (rsumS σ ω (k * m) n) (rsumS σ ω k n))
        (M (powQ (invQ (qN (k * m))) σ.d)
          (A (M (castN ratR (bin σ.d k)) (M (castN ratR (m ^ σ.d)) w))
            (M (castN ratR nb) (M (castN ratR (m ^ σ.d)) (A L L))))) := by
  obtain ⟨n1, h1⟩ := corner_bd σ ω L hL (k * m) hkm
  obtain ⟨n2, h2⟩ := corner_bd σ ω L hL k hk
  obtain ⟨n3, h3⟩ := hw
  refine ⟨n1 + n2 + n3, fun n hn => ?_⟩
  have e1 : n1 ≤ n := Nat.le_trans (Nat.le_trans (Nat.le_add_right n1 n2) (Nat.le_add_right (n1 + n2) n3)) hn
  have e2 : n2 ≤ n := Nat.le_trans (Nat.le_trans (Nat.le_add_left n2 n1) (Nat.le_add_right (n1 + n2) n3)) hn
  have e3 : n3 ≤ n := Nat.le_trans (Nat.le_add_left n3 (n1 + n2)) hn
  exact RsumCloseC.rsum_close_c σ ω k m n hm hr hP w L hLn (h3 n e3) (fun x hx => h1 x hx n e1)
    (fun x hx => h2 x hx n e2)

end CornerBd

#print axioms CornerBd.corner_bd
#print axioms CornerBd.rsum_close_ev
