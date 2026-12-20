/-
  hodge/RsumPair.lean — HODGE goal HC-T3c-3g4e6 (the Riemann sums of the grids k and k m are close, assembled):
  for a form omega whose terms have continuous coefficients over a simplex sigma with uniformly continuous map and
  derivatives (the hypotheses of hodge/PullUnif) there are constants L >= 0 and K such that for every e > 0 there is
  delta > 0 with: for every grid k with 1/k <= delta and every m > 0, from some index on
      |rsum_{k m} - rsum_k| <= (1/(k m))^d (C(k, d) m^d e K + nb m^d 2L)      (each real coordinate),
  where C(k, d) + nb = C(k + d, d) (nb counts the boundary band). From hodge/FormBd (the bound, made nonnegative
  as L0 + |L0|), hodge/FormMod (the modulus e K), hodge/InnerW (the inner cells) and hodge/CornerBd.
    rsum_pair   the statement
  Lean 4 core plus hodge/CornerBd, hodge/InnerW, hodge/FormBd, hodge/FormMod. Proofs by hand.
-/
import hodge.CornerBd
import hodge.InnerW
import hodge.FormBd
import hodge.FormMod
import hodge.LoClamp

namespace RsumPair
open Open.HodgeF LibRat Open.RQ LibRing BdLip CornerCnt CornerSum CubeList CornerLift CubeRegroup CornerCube FineSplit GBd

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **The two Riemann sums are close, with constants from the form.** -/
theorem rsum_pair (σ : SSimplex) (ω : Form) (Nn : Nat)
    (hd : ∀ τ, τ ∈ ω → τ.I.length + τ.J.length = σ.d)
    (hm : UnifCont σ.d Nn σ.map) (hder : ∀ b, b < σ.d → UnifCont σ.d Nn (σ.der b))
    (hco : ∀ τ, τ ∈ ω → ∀ R e, PosQ R → PosQ e → ∃ δ, PosQ δ ∧ ∀ z w : List GQ, z.length = Nn + 1 →
      w.length = Nn + 1 →
      (∀ i, i ≤ Nn → leQ (gnorm2 (nthD z i gzero)) (mulQ R R)) →
      (∀ i, i ≤ Nn → leQ (gnorm2 (gsub (nthD z i gzero) (nthD w i gzero))) (mulQ δ δ)) →
      leQ (gnorm2 (gsub (τ.coef z) (τ.coef w))) (mulQ e e)) :
    ∃ L K : Q, ratPos.nn L ∧ ∀ e, PosQ e → ∃ δ, PosQ δ ∧ ∀ k m : Nat, 0 < k → 0 < m → 0 < k * m →
      ratPos.nn (A δ (N (invQ (qN k)))) →
      M (powQ (invQ (qN (k * m))) σ.d) (castN ratR (m ^ σ.d)) = powQ (invQ (qN k)) σ.d →
      ratPos.nn (powQ (invQ (qN (k * m))) σ.d) →
      ∃ n0, ∀ n, n0 ≤ n → ∃ nb : Nat, bin σ.d k + nb = bin σ.d (k + σ.d) ∧
        GBd (gsub (rsumS σ ω (k * m) n) (rsumS σ ω k n))
          (M (powQ (invQ (qN (k * m))) σ.d)
            (A (M (castN ratR (bin σ.d k)) (M (castN ratR (m ^ σ.d)) (M e K)))
              (M (castN ratR nb) (M (castN ratR (m ^ σ.d)) (A L L))))) := by
  obtain ⟨L0, hL0⟩ := FormBd.pull_form_bd σ ω Nn hd hm hder hco
  have hLn : ratPos.nn (A L0 (absQ L0)) :=
    GNormBd.nn_eq _ (A (absQ L0) L0) (by
      generalize absQ L0 = a
      lib_ring) (LoClamp.abs_ge L0).2
  have hup : ratPos.nn (A (A L0 (absQ L0)) (N L0)) :=
    GNormBd.nn_eq _ (absQ L0) (by
      generalize absQ L0 = a
      lib_ring) (QAbs.abs_nn L0)
  have hL : ∀ t, InSimplex σ.d t → ∃ n0, ∀ n, n0 ≤ n → GBd (pullForm σ ω t n) (A L0 (absQ L0)) := fun t ht => by
    obtain ⟨n0, h0⟩ := hL0 t ht
    exact ⟨n0, fun n hn => gbd_mono _ _ _ (h0 n hn) hup⟩
  obtain ⟨K, hK⟩ := FormMod.form_mod σ ω (fun τ hτ => FormMod.term_mod σ τ Nn (hd τ hτ) hm hder (hco τ hτ))
  refine ⟨A L0 (absQ L0), K, hLn, fun e he => ?_⟩
  obtain ⟨δ, hδ, hU⟩ := hK e he
  refine ⟨δ, hδ, fun k m hk hm' hkm hkδ hr hP => ?_⟩
  exact CornerBd.rsum_close_ev σ ω k m hk hkm hm' hr hP (M e K) (A L0 (absQ L0)) hLn hL
    (InnerW.inner_w σ ω k m hk hm' hkm (M e K) δ hkδ hU)

end RsumPair

#print axioms RsumPair.rsum_pair
