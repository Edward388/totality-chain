/-
  hodge/IntNet.lean — HODGE goal HC-T3f (existence of the integral as a Riemann net): for a C^1 simplex sigma
  (UnifCont of the map and of the derivatives) and a form omega of the right degree whose coefficients satisfy
  ContCoef, the Riemann net intNet sigma omega (stmt/hodgef/Net) converges: every row k > 0 is a complex Cauchy
  number (hodge/RsumCauchy, hodge/PullCauchyL, hodge/CoefCauchyU at the corners, which lie in the simplex by
  hodge/CornerSimp), and the rows are Cauchy along the grids (hodge/NetTol.net_grid).
    int_net    the statement
  Lean 4 core plus hodge/NetTol, hodge/RsumCauchy, hodge/PullCauchyL, hodge/CoefCauchyU, hodge/CornerSimp.
  Proofs by hand.
-/
import hodge.NetTol
import hodge.RsumCauchy
import hodge.PullCauchyL
import hodge.CoefCauchyU
import hodge.CornerSimp

namespace IntNet
open Open.HodgeF LibRat Open.RQ

/-- **The Riemann net of a form with continuous coefficients over a C^1 simplex converges.** -/
theorem int_net (σ : SSimplex) (ω : Form) (Nn e' : Nat) (hdim : σ.d = e' + 1)
    (hd : ∀ τ, τ ∈ ω → τ.I.length + τ.J.length = σ.d)
    (hm : UnifCont σ.d Nn σ.map) (hder : ∀ b, b < σ.d → UnifCont σ.d Nn (σ.der b))
    (hco : ContCoef Nn ω) : NetCauchy (intNet σ ω) :=
  ⟨fun k hk => RsumCauchy.rsum_cauchy σ ω k (fun c hc τ hτ =>
      PullCauchyL.pull_cauchy_lt σ τ _
        (CoefCauchyU.coef_cauchy_u Nn ω hco τ hτ _ (hm.1 _ (CornerSimp.corner_simp σ.d k hk c hc)).1
          (hm.1 _ (CornerSimp.corner_simp σ.d k hk c hc)).2)
        (fun b hb j => CauchyDet.nth_cauchy _ j ((hder b hb).1 _ (CornerSimp.corner_simp σ.d k hk c hc)).2)),
   NetTol.net_grid σ ω Nn e' hdim hd hm hder hco⟩

end IntNet

#print axioms IntNet.int_net
