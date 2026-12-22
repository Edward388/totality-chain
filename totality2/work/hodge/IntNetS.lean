/-
  hodge/IntNetS.lean — HODGE goal HC-T3s (the integrals of the statement exist as Riemann nets): for a C^1 simplex
  sigma that stays uniformly away from 0 (ShellOn, stmt/hodgef/TriangS) and a form omega of the right degree whose
  coefficients are continuous on shells (ContCoefS, the continuity clause of BasicForm2), the Riemann net
  intNet sigma omega converges: hodge/CoefOKS gives the clause CoefOK for every term and hodge/IntNetK.int_net_k
  the convergence. These are the integrals of stmt/HodgeConjR4 over the simplices of a triangulation (IsTriangS).
    int_net_s    the statement
  Lean 4 core plus hodge/IntNetK, hodge/CoefOKS. Proofs by hand.
-/
import hodge.IntNetK
import hodge.CoefOKS

namespace IntNetS
open Open.HodgeF LibRat Open.RQ

/-- **The Riemann net of a shell-continuous form over a C^1 simplex away from 0 converges.** -/
theorem int_net_s (σ : SSimplex) (ω : Form) (Nn e' : Nat) (hdim : σ.d = e' + 1)
    (hd : ∀ τ, τ ∈ ω → τ.I.length + τ.J.length = σ.d)
    (hm : UnifCont σ.d Nn σ.map) (hder : ∀ b, b < σ.d → UnifCont σ.d Nn (σ.der b))
    (hsh : ShellOn σ) (hco : ContCoefS Nn ω) : NetCauchy (intNet σ ω) :=
  IntNetK.int_net_k σ ω Nn e' hdim hd hm hder (fun τ hτ => CoefOKS.coef_oks σ τ Nn hm hsh (hco τ hτ))

end IntNetS

#print axioms IntNetS.int_net_s
