/-
  hodge/RsumSmall.lean — HODGE goal HC-T3c-3g4e7 (the assembled comparison bound is small in k): for a form omega
  over a simplex sigma of dimension e' + 1 with the hypotheses of hodge/RsumPair there are constants L, K >= 0 such
  that for every e > 0 there is delta > 0 with: for every grid k with 1/k <= delta and every m > 0, from some index on
      |rsum_{k m} - rsum_k| <= e K + (e' + 1) (e' + 2)^e' (1/k) 2L      (each real coordinate).
  From hodge/RsumPair.rsum_pair (the constant K made nonnegative as K0 + |K0|), hodge/RsumScale.scale_id, scale_nn
  and hodge/BandQ.inner_q, band_q (the inner cells weigh at most 1, the band O(1/k)), as in hodge/RsumBound.
    rsum_small   the statement
  Lean 4 core plus hodge/RsumPair, hodge/BandQ, hodge/TriangPt0, hodge/LoDir1. Proofs by hand.
-/
import hodge.RsumPair
import hodge.BandQ
import hodge.TriangPt0
import hodge.LoDir1

namespace RsumSmall
open Open.HodgeF LibRat Open.RQ LibRing NSChain RatModel BdLip CornerCnt CornerSum CubeList CornerLift CubeRegroup
  CornerCube FineSplit GBd RsumScale BandQ

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **The two Riemann sums differ by at most e K + C (1/k) 2L from some index on.** -/
theorem rsum_small (σ : SSimplex) (ω : Form) (Nn e' : Nat) (hdim : σ.d = e' + 1)
    (hd : ∀ τ, τ ∈ ω → τ.I.length + τ.J.length = σ.d)
    (hm : UnifCont σ.d Nn σ.map) (hder : ∀ b, b < σ.d → UnifCont σ.d Nn (σ.der b))
    (hco : ∀ τ, τ ∈ ω → ∀ R e, PosQ R → PosQ e → ∃ δ, PosQ δ ∧ ∀ z w : List GQ, z.length = Nn + 1 →
      w.length = Nn + 1 →
      (∀ i, i ≤ Nn → leQ (gnorm2 (nthD z i gzero)) (mulQ R R)) →
      (∀ i, i ≤ Nn → leQ (gnorm2 (gsub (nthD z i gzero) (nthD w i gzero))) (mulQ δ δ)) →
      leQ (gnorm2 (gsub (τ.coef z) (τ.coef w))) (mulQ e e)) :
    ∃ L K : Q, ratPos.nn L ∧ ratPos.nn K ∧ ∀ e, PosQ e → ∃ δ, PosQ δ ∧ ∀ k m : Nat, 0 < k → 0 < m → 0 < k * m →
      ratPos.nn (A δ (N (invQ (qN k)))) →
      ∃ n0, ∀ n, n0 ≤ n →
        GBd (gsub (rsumS σ ω (k * m) n) (rsumS σ ω k n))
          (A (M e K) (M (M (castN ratR ((e' + 1) * (e' + 2) ^ e')) (invQ (qN k))) (A L L))) := by
  obtain ⟨L, K0, hL, hP⟩ := RsumPair.rsum_pair σ ω Nn hd hm hder hco
  have hKn : ratPos.nn (A K0 (absQ K0)) :=
    GNormBd.nn_eq _ (A (absQ K0) K0) (by
      generalize absQ K0 = a
      lib_ring) (LoClamp.abs_ge K0).2
  refine ⟨L, A K0 (absQ K0), hL, hKn, fun e he => ?_⟩
  have hen : ratPos.nn e := TriangPt0.nn_of_pos e he
  obtain ⟨δ, hδ, h⟩ := hP e he
  refine ⟨δ, hδ, fun k m hk hm' hkm hkδ => ?_⟩
  obtain ⟨n0, hn0⟩ := h k m hk hm' hkm hkδ (scale_id k m σ.d hk hm') (scale_nn k m σ.d hk hm')
  refine ⟨n0, fun n hn => ?_⟩
  obtain ⟨nb, hnb, t⟩ := hn0 n hn
  have hnb' : bin (e' + 1) k + nb = bin (e' + 1) (k + (e' + 1)) := by
    rw [← hdim]
    exact hnb
  obtain ⟨δ1, h1, q1⟩ := inner_q σ.d k hk
  obtain ⟨δ2, h2, q2⟩ := band_q e' k nb hk hnb'
  have hp : powQ (invQ (qN k)) σ.d = powQ (invQ (qN k)) (e' + 1) := by rw [hdim]
  rw [hp] at q1
  have hpn : ratPos.nn (powQ (invQ (qN k)) (e' + 1)) := pow_nn _ (inv_nn k hk) (e' + 1)
  have hcb : ratPos.nn (castN ratR (bin σ.d k)) := LoDir1.cast_nn _
  have han : ratPos.nn (absQ K0) := QAbs.abs_nn K0
  have sid := scale_id k m σ.d hk hm'
  apply gbd_mono _ _ _ t
  generalize powQ (invQ (qN (k * m))) σ.d = P at sid ⊢
  generalize castN ratR (m ^ σ.d) = cm at sid ⊢
  have e0 : ∀ (cb cn w : Q), M P (A (M cb (M cm w)) (M cn (M cm (A L L))))
      = A (M (M (M P cm) cb) w) (M (M (M P cm) cn) (A L L)) := fun cb cn w => by lib_ring
  rw [e0, sid, hp]
  generalize powQ (invQ (qN k)) (e' + 1) = p at q1 q2 hpn ⊢
  generalize castN ratR (bin σ.d k) = cb at q1 hcb ⊢
  generalize castN ratR nb = cn at q2 ⊢
  generalize M (castN ratR ((e' + 1) * (e' + 2) ^ e')) (invQ (qN k)) = C at q2 ⊢
  have r : A (A (M e (A K0 (absQ K0))) (M C (A L L))) (N (A (M (M p cb) (M e K0)) (M (M p cn) (A L L))))
      = A (A (M ratR.one (M e (A K0 (absQ K0)))) (M C (A L L)))
          (N (A (M (M p cb) (M e K0)) (M (M p cn) (A L L)))) := by
    generalize absQ K0 = a
    lib_ring
  rw [r, ← q1, ← q2]
  generalize absQ K0 = a at hKn han ⊢
  have ex : A (A (M (A (M p cb) δ1) (M e (A K0 a))) (M (A (M p cn) δ2) (A L L)))
        (N (A (M (M p cb) (M e K0)) (M (M p cn) (A L L))))
      = A (A (M δ1 (M e (A K0 a))) (M (M p cb) (M e a))) (M δ2 (A L L)) := by lib_ring
  rw [ex]
  exact ratPos.nn_add _ _
    (ratPos.nn_add _ _ (ratPos.nn_mul _ _ h1 (ratPos.nn_mul _ _ hen hKn))
      (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hpn hcb) (ratPos.nn_mul _ _ hen han)))
    (ratPos.nn_mul _ _ h2 (ratPos.nn_add _ _ hL hL))

end RsumSmall

#print axioms RsumSmall.rsum_small
