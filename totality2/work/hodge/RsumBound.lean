/-
  hodge/RsumBound.lean — HODGE goal HC-T3d-14 (the Riemann sums of the grids k and k m are close): for a simplex of
  dimension e + 1, k, m > 0, if the points of the inner cells differ by at most w >= 0 and all points are bounded by
  B >= 0, then
      |R_{k m} - R_k| <= w + (e + 1) (e + 2)^e (1/k) 2B
  componentwise. From hodge/RsumGrid.rsum_close with hodge/RsumScale.scale_id, scale_nn and hodge/BandQ.inner_q,
  band_q.
    rsum_bound      the statement
  Lean 4 core plus hodge/RsumGrid, hodge/BandQ. Proofs by hand.
-/
import hodge.RsumGrid
import hodge.BandQ

namespace RsumBound
open Open.HodgeF LibRat Open.RQ LibRing NSChain RatModel BdLip CornerSum CubeList CornerLift CubeRegroup CornerCube
  FineSplit GBd CellDiff CellTotal CellCount RsumGrid RsumScale BandQ CornerCnt

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **|R_{k m} - R_k| <= w + (e + 1) (e + 2)^e (1/k) 2B.** -/
theorem rsum_bound (σ : SSimplex) (ω : Form) (k m n e : Nat) (hd : σ.d = e + 1) (hk : 0 < k) (hm : 0 < m)
    (w B : Q) (hw0 : ratPos.nn w) (hB : ratPos.nn B)
    (hw : ∀ c, c ∈ cube σ.d (k + 1) → sumN c + σ.d ≤ k → ∀ j, j ∈ cube σ.d m →
      GBd (gsub (ptK σ ω (k * m) n (liftC m c j)) (ptK σ ω k n c)) w)
    (hF : ∀ x, GBd (ptK σ ω (k * m) n x) B) (hG : ∀ x, GBd (ptK σ ω k n x) B) :
    GBd (gsub (rsumS σ ω (k * m) n) (rsumS σ ω k n))
      (A w (M (M (castN ratR ((e + 1) * (e + 2) ^ e)) (invQ (qN k))) (A B B))) := by
  obtain ⟨nb, hnb, t⟩ := rsum_close σ ω k m n hm (scale_id k m σ.d hk hm) (scale_nn k m σ.d hk hm) w B hB hw hF hG
  have hnb' : bin (e + 1) k + nb = bin (e + 1) (k + (e + 1)) := by
    rw [← hd]
    exact hnb
  obtain ⟨δ1, h1, q1⟩ := inner_q σ.d k hk
  obtain ⟨δ2, h2, q2⟩ := band_q e k nb hk hnb'
  have hp : powQ (invQ (qN k)) σ.d = powQ (invQ (qN k)) (e + 1) := by rw [hd]
  rw [hp] at q1
  have sid := scale_id k m σ.d hk hm
  apply gbd_mono _ _ _ t
  generalize powQ (invQ (qN (k * m))) σ.d = P at sid ⊢
  generalize castN ratR (m ^ σ.d) = cm at sid ⊢
  have e0 : ∀ (cb cn : Q), M P (A (M cb (M cm w)) (M cn (M cm (A B B))))
      = A (M (M (M P cm) cb) w) (M (M (M P cm) cn) (A B B)) := fun cb cn => by lib_ring
  rw [e0, sid, hp]
  generalize powQ (invQ (qN k)) (e + 1) = p at q1 q2 ⊢
  generalize castN ratR (bin σ.d k) = cb at q1 ⊢
  generalize castN ratR nb = cn at q2 ⊢
  generalize M (castN ratR ((e + 1) * (e + 2) ^ e)) (invQ (qN k)) = C at q2 ⊢
  have r : A (A w (M C (A B B))) (N (A (M (M p cb) w) (M (M p cn) (A B B))))
      = A (A (M ratR.one w) (M C (A B B))) (N (A (M (M p cb) w) (M (M p cn) (A B B)))) := by lib_ring
  rw [r, ← q1, ← q2]
  have ex : A (A (M (A (M p cb) δ1) w) (M (A (M p cn) δ2) (A B B))) (N (A (M (M p cb) w) (M (M p cn) (A B B))))
      = A (M δ1 w) (M δ2 (A B B)) := by lib_ring
  rw [ex]
  exact ratPos.nn_add _ _ (ratPos.nn_mul _ _ h1 hw0) (ratPos.nn_mul _ _ h2 (ratPos.nn_add _ _ hB hB))

end RsumBound

#print axioms RsumBound.rsum_bound
