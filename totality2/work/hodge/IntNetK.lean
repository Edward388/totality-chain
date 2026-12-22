/-
  hodge/IntNetK.lean — HODGE goal HC-T3s-2 (the Riemann net converges, under the abstract coefficient clause): for a
  C^1 simplex sigma (UnifCont of the map and of the derivatives) and a form omega of the right degree whose terms
  satisfy CoefOK along sigma (hodge/CoefOK), the Riemann net intNet sigma omega converges: rows Cauchy by
  hodge/RsumCauchy with hodge/PullCauchyL and CoefOK.coef_cauchy_k at the corners (hodge/CornerSimp), rows Cauchy
  along the grids by hodge/NetTolK.net_grid.
    int_net_k    the statement
  Lean 4 core plus hodge/NetTolK, hodge/RsumCauchy, hodge/PullCauchyL, hodge/CornerSimp, hodge/CoefOK. Proofs by hand.
-/
import hodge.NetTolK
import hodge.RsumCauchy
import hodge.PullCauchyL
import hodge.CornerSimp
import hodge.CoefOK

namespace IntNetK
open Open.HodgeF LibRat Open.RQ

/-- **The Riemann net of a form whose coefficients satisfy CoefOK over a C^1 simplex converges.** -/
theorem int_net_k (σ : SSimplex) (ω : Form) (Nn e' : Nat) (hdim : σ.d = e' + 1)
    (hd : ∀ τ, τ ∈ ω → τ.I.length + τ.J.length = σ.d)
    (hm : UnifCont σ.d Nn σ.map) (hder : ∀ b, b < σ.d → UnifCont σ.d Nn (σ.der b))
    (hco : ∀ τ, τ ∈ ω → CoefOK.CoefOK σ τ) : NetCauchy (intNet σ ω) :=
  ⟨fun k hk => RsumCauchy.rsum_cauchy σ ω k (fun c hc τ hτ =>
      PullCauchyL.pull_cauchy_lt σ τ _
        (CoefOK.coef_cauchy_k σ τ (hco τ hτ) _ (CornerSimp.corner_simp σ.d k hk c hc))
        (fun b hb j => CauchyDet.nth_cauchy _ j ((hder b hb).1 _ (CornerSimp.corner_simp σ.d k hk c hc)).2)),
   NetTolK.net_grid σ ω Nn e' hdim hd hm hder hco⟩

end IntNetK

#print axioms IntNetK.int_net_k
