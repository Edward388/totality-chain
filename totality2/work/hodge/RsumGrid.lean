/-
  hodge/RsumGrid.lean — HC-T3d-11 (the Riemann sums of two grids): the Riemann sum rsumS sigma omega k n of
  stmt/hodgef is (1/k)^d times the plain sum of the pulled-back form over the corners of the grid k, so with
  P = (1/(k m))^d and P m^d = (1/k)^d
      rsumS (k m) - rsumS k = P (sum over corners d (k m) - m^d sum over corners d k),
  and by hodge/CellCount the difference is bounded componentwise by P (C(k, d) m^d w + nband m^d (B + B)).
    gmul_real, gbd_sc, gsub_sc, gsc_mul     real scalars
    ptK, rsum_sc                            rsumS as a scaled plain sum
    diff_scaled                             the difference of the two Riemann sums
    rsum_close                              the bound
  Lean 4 core plus hodge/CellCount. Proofs by hand.
-/
import hodge.CellCount

namespace RsumGrid
open Open.HodgeF LibRat Open.RQ LibRing BdLip CornerSum CubeList CornerLift CubeRegroup CornerCube FineSplit GBd
  CellDiff CellTotal CellCount CornerCnt

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem gmul_real (r : Q) (z : GQ) : gmul (r, zeroQ) z = gsc r z := by
  have e1 : A (M r z.1) (N (M ratR.zero z.2)) = M r z.1 := by lib_ring
  have e2 : A (M r z.2) (M ratR.zero z.1) = M r z.2 := by lib_ring
  show (A (M r z.1) (N (M ratR.zero z.2)), A (M r z.2) (M ratR.zero z.1)) = (M r z.1, M r z.2)
  rw [e1, e2]

/-- **A nonnegative scalar scales the bound.** -/
theorem gbd_sc (r : Q) (hr : ratPos.nn r) (z : GQ) (L : Q) (h : GBd z L) : GBd (gsc r z) (M r L) := by
  have e1 : ∀ x : Q, A (M r L) (N (M r x)) = M r (A L (N x)) := fun x => by lib_ring
  have e2 : ∀ x : Q, A (M r L) (M r x) = M r (A L x) := fun x => by lib_ring
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · show ratPos.nn (A (M r L) (N (M r z.1))); rw [e1]; exact ratPos.nn_mul _ _ hr h.1.1
  · show ratPos.nn (A (M r L) (M r z.1)); rw [e2]; exact ratPos.nn_mul _ _ hr h.1.2
  · show ratPos.nn (A (M r L) (N (M r z.2))); rw [e1]; exact ratPos.nn_mul _ _ hr h.2.1
  · show ratPos.nn (A (M r L) (M r z.2)); rw [e2]; exact ratPos.nn_mul _ _ hr h.2.2

theorem gsub_sc (r : Q) (a b : GQ) : gsub (gsc r a) (gsc r b) = gsc r (gsub a b) := by
  have e1 : A (M r a.1) (N (M r b.1)) = M r (A a.1 (N b.1)) := by lib_ring
  have e2 : A (M r a.2) (N (M r b.2)) = M r (A a.2 (N b.2)) := by lib_ring
  show (A (M r a.1) (N (M r b.1)), A (M r a.2) (N (M r b.2))) = (M r (A a.1 (N b.1)), M r (A a.2 (N b.2)))
  rw [e1, e2]

theorem gsc_mul (r s : Q) (z : GQ) : gsc r (gsc s z) = gsc (M r s) z := by
  have e1 : M r (M s z.1) = M (M r s) z.1 := by lib_ring
  have e2 : M r (M s z.2) = M (M r s) z.2 := by lib_ring
  show (M r (M s z.1), M r (M s z.2)) = (M (M r s) z.1, M (M r s) z.2)
  rw [e1, e2]

/-- The pulled-back form at the corner c / k. -/
def ptK (σ : SSimplex) (ω : Form) (k n : Nat) (c : List Nat) : GQ :=
  pullForm σ ω (c.map (fun i => mulQ (qN i) (invQ (qN k)))) n

/-- **rsumS is (1/k)^d times the plain sum.** -/
theorem rsum_sc (σ : SSimplex) (ω : Form) (k n : Nat) :
    rsumS σ ω k n = gsc (powQ (invQ (qN k)) σ.d) (gsumL (ptK σ ω k n) (corners σ.d k)) := by
  rw [← gsum_sc (powQ (invQ (qN k)) σ.d) (ptK σ ω k n) (corners σ.d k)]
  show gsumL (fun c => gmul (powQ (invQ (qN k)) σ.d, zeroQ) (ptK σ ω k n c)) (corners σ.d k) = _
  exact gsum_congr_mem _ _ (corners σ.d k) (fun c _ => gmul_real _ _)

/-- **The difference of the two Riemann sums**, given P m^d = (1/k)^d. -/
theorem diff_scaled (σ : SSimplex) (ω : Form) (k m n : Nat)
    (hr : M (powQ (invQ (qN (k * m))) σ.d) (castN ratR (m ^ σ.d)) = powQ (invQ (qN k)) σ.d) :
    gsub (rsumS σ ω (k * m) n) (rsumS σ ω k n)
      = gsc (powQ (invQ (qN (k * m))) σ.d)
          (gsub (gsumL (ptK σ ω (k * m) n) (corners σ.d (k * m)))
            (gsc (castN ratR (m ^ σ.d)) (gsumL (ptK σ ω k n) (corners σ.d k)))) := by
  rw [rsum_sc σ ω (k * m) n, rsum_sc σ ω k n, ← hr, ← gsc_mul, gsub_sc]

/-- **The two Riemann sums are close**: with |F| <= B everywhere and |F(m c + j) - G(c)| <= w on the inner cells,
    the difference is at most P (C(k, d) m^d w + nband m^d (B + B)) with C(k, d) + nband = C(k + d, d). -/
theorem rsum_close (σ : SSimplex) (ω : Form) (k m n : Nat) (hm : 0 < m)
    (hr : M (powQ (invQ (qN (k * m))) σ.d) (castN ratR (m ^ σ.d)) = powQ (invQ (qN k)) σ.d)
    (hP : ratPos.nn (powQ (invQ (qN (k * m))) σ.d)) (w B : Q) (hB : ratPos.nn B)
    (hw : ∀ c, c ∈ cube σ.d (k + 1) → sumN c + σ.d ≤ k → ∀ j, j ∈ cube σ.d m →
      GBd (gsub (ptK σ ω (k * m) n (liftC m c j)) (ptK σ ω k n c)) w)
    (hF : ∀ x, GBd (ptK σ ω (k * m) n x) B) (hG : ∀ x, GBd (ptK σ ω k n x) B) :
    ∃ nb : Nat, bin σ.d k + nb = bin σ.d (k + σ.d) ∧
      GBd (gsub (rsumS σ ω (k * m) n) (rsumS σ ω k n))
        (M (powQ (invQ (qN (k * m))) σ.d)
          (A (M (castN ratR (bin σ.d k)) (M (castN ratR (m ^ σ.d)) w))
            (M (castN ratR nb) (M (castN ratR (m ^ σ.d)) (A B B))))) := by
  obtain ⟨nb, hnb, t⟩ := total_cnt σ.d k m hm (ptK σ ω (k * m) n) (ptK σ ω k n) w B hB hw hF hG
  refine ⟨nb, hnb, ?_⟩
  rw [diff_scaled σ ω k m n hr]
  exact gbd_sc _ hP _ _ t

end RsumGrid

#print axioms RsumGrid.gmul_real
#print axioms RsumGrid.gbd_sc
#print axioms RsumGrid.gsub_sc
#print axioms RsumGrid.gsc_mul
#print axioms RsumGrid.rsum_sc
#print axioms RsumGrid.diff_scaled
#print axioms RsumGrid.rsum_close
