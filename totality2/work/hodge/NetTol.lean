/-
  hodge/NetTol.lean — HODGE goal HC-T3f-1 (the Riemann net is Cauchy along the grids): from the tolerance choice of
  hodge/RsumTol (componentwise bounds GBd) to the distance DistC of stmt/hodgef: if from some index on both parts of
  z n - w n are at most e/2 in absolute value, then |lim z - lim w| <= e (dist_of_gbd); so for every e > 0 there is a
  grid K0 > 0 with DistC (intNet σ ω k1) (intNet σ ω k2) e for all k1, k2 >= K0 (net_grid), the second half of
  NetCauchy (stmt/hodgef/Net).
    half_pos      e/2 > 0
    dist_of_gbd   componentwise e/2 bounds give the distance e
    net_grid      the Riemann net is Cauchy along the grids
  Lean 4 core plus hodge/RsumTol, hodge/GNormBd, hodge/QLe, stmt/hodgef/Net, ns/MidNext. Proofs by hand.
-/
import hodge.RsumTol
import hodge.GNormBd
import hodge.QLe
import stmt.hodgef.Net
import ns.MidNext

namespace NetTol
open Open.HodgeF LibRat Open.RQ LibRing GBd

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem half_two : A GalerkinCN.halfQ GalerkinCN.halfQ = ratR.one := rfl

/-- **e/2 > 0 for e > 0.** -/
theorem half_pos (e : Q) (he : PosQ e) : PosQ (M e GalerkinCN.halfQ) := by
  have hn : ratPos.nn (M e GalerkinCN.halfQ) := ratPos.nn_mul _ _ (CauchyBr.nn_of_posQ e he) MidNext.hf_nn
  have hz : M e GalerkinCN.halfQ ≠ zeroQ := fun h0 => by
    apply QAbs.ne_of_pos e he
    calc e = M e (A GalerkinCN.halfQ GalerkinCN.halfQ) := by
          rw [half_two]
          lib_ring
      _ = A (M e GalerkinCN.halfQ) (M e GalerkinCN.halfQ) := by lib_ring
      _ = A ratR.zero ratR.zero := by
          rw [h0]
          all_goals rfl
      _ = ratR.zero := by lib_ring
  exact QAbs.pos_of _ hn hz

/-- **Componentwise e/2 bounds from some index on give |lim z - lim w| <= e.** -/
theorem dist_of_gbd (z w : CR) (e : Q) (he : PosQ e) (K : Nat)
    (h : ∀ n, K ≤ n → GBd (gsub (z n) (w n)) (M e GalerkinCN.halfQ)) : DistC z w e := fun η hη =>
  ⟨K, fun n hn => by
    have b := QLe.nn_sub_of_le (GNormBd.norm_of_gbd _ _ (h n hn))
    have hL : A (M e GalerkinCN.halfQ) (M e GalerkinCN.halfQ) = e := by
      calc A (M e GalerkinCN.halfQ) (M e GalerkinCN.halfQ) = M e (A GalerkinCN.halfQ GalerkinCN.halfQ) := by lib_ring
        _ = e := by
          rw [half_two]
          lib_ring
    rw [hL] at b
    have en := CauchyBr.nn_of_posQ e he
    have ηn := CauchyBr.nn_of_posQ η hη
    apply QLe.le_of_nn_sub
    show ratPos.nn (A (M (A e η) (A e η)) (N (gnorm2 (gsub (z n) (w n)))))
    have b' : ratPos.nn (A (M e e) (N (gnorm2 (gsub (z n) (w n))))) := b
    exact GNormBd.nn_eq _ (A (A (M e e) (N (gnorm2 (gsub (z n) (w n))))) (M η (A (A e e) η))) (by
        generalize gnorm2 (gsub (z n) (w n)) = g
        lib_ring)
      (ratPos.nn_add _ _ b' (ratPos.nn_mul _ _ ηn (ratPos.nn_add _ _ (ratPos.nn_add _ _ en en) ηn)))⟩

/-- **The Riemann net is Cauchy along the grids.** -/
theorem net_grid (σ : SSimplex) (ω : Form) (Nn e' : Nat) (hdim : σ.d = e' + 1)
    (hd : ∀ τ, τ ∈ ω → τ.I.length + τ.J.length = σ.d)
    (hm : UnifCont σ.d Nn σ.map) (hder : ∀ b, b < σ.d → UnifCont σ.d Nn (σ.der b))
    (hco : ∀ τ, τ ∈ ω → ∀ R e, PosQ R → PosQ e → ∃ δ, PosQ δ ∧ ∀ z w : List GQ, z.length = Nn + 1 →
      w.length = Nn + 1 →
      (∀ i, i ≤ Nn → leQ (gnorm2 (nthD z i gzero)) (mulQ R R)) →
      (∀ i, i ≤ Nn → leQ (gnorm2 (gsub (nthD z i gzero) (nthD w i gzero))) (mulQ δ δ)) →
      leQ (gnorm2 (gsub (τ.coef z) (τ.coef w))) (mulQ e e)) :
    ∀ e, PosQ e → ∃ K0, 0 < K0 ∧ ∀ k1 k2, K0 ≤ k1 → K0 ≤ k2 →
      DistC (intNet σ ω k1) (intNet σ ω k2) e := by
  intro e he
  obtain ⟨k0, hk0, hK⟩ := RsumTol.rsum_tol σ ω Nn e' hdim hd hm hder hco (M e GalerkinCN.halfQ) (half_pos e he)
  refine ⟨k0, hk0, fun k1 k2 h1 h2 => ?_⟩
  obtain ⟨n0, hn0⟩ := hK k1 k2 h1 h2
  exact dist_of_gbd (intNet σ ω k1) (intNet σ ω k2) e he n0 hn0

end NetTol

#print axioms NetTol.half_two
#print axioms NetTol.half_pos
#print axioms NetTol.dist_of_gbd
#print axioms NetTol.net_grid
