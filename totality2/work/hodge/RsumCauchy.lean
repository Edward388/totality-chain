/-
  hodge/RsumCauchy.lean — HODGE goal HC-T3c0 (the Riemann sum at a fixed grid size is Cauchy): if at every lattice
  corner c of corners d k every term of the form pulls back to a Cauchy number (hodge/PullCauchy), then
  n => rsumS sigma omega k n (stmt/hodgef/Simplex) is a complex Cauchy number: a finite sum (hodge/CauchyFold) of
  constant multiples of finite sums.
    form_cauchy    n => pullForm sigma omega t n is Cauchy
    fold_cmul      folds of constant multiples
    rsum_fold      the Riemann sum written out
    rsum_cauchy    the statement
  Lean 4 core plus hodge/CauchyFold. Proofs by hand.
-/
import hodge.CauchyFold

namespace RsumCauchy
open Open.HodgeF LibRat Open.RQ

/-- **The pulled-back form at a point is Cauchy.** -/
theorem form_cauchy (σ : SSimplex) (ω : Form) (t : List Q)
    (h : ∀ τ, τ ∈ ω → CauchyC (fun n => pullTerm σ τ t n)) : CauchyC (fun n => pullForm σ ω t n) :=
  CauchyFold.cauchy_fold (fun τ n => pullTerm σ τ t n) ω (fun _ => gzero) (P1OctPt.cauchy_cst gzero) h

/-- **A fold of constant multiples of Cauchy numbers is Cauchy.** -/
theorem fold_cmul (l : List (List Nat)) (a : GQ) (G : List Nat → CR) (h : ∀ c, c ∈ l → CauchyC (G c)) :
    CauchyC (fun n => l.foldl (fun s c => gadd s (gmul a (G c n))) gzero) :=
  CauchyFold.cauchy_fold (fun c n => gmul a (G c n)) l (fun _ => gzero) (P1OctPt.cauchy_cst gzero)
    (fun c hc => CauchyFold.cauchy_cmul a (G c) (h c hc))

/-- **The Riemann sum at a fixed grid size, written out, is Cauchy.** -/
theorem rsum_fold (σ : SSimplex) (ω : Form) (k : Nat)
    (h : ∀ c, c ∈ corners σ.d k → CauchyC (fun n => pullForm σ ω (c.map (fun i => mulQ (qN i) (invQ (qN k)))) n)) :
    CauchyC (fun n => (corners σ.d k).foldl (fun s c =>
      gadd s (gmul (powQ (invQ (qN k)) σ.d, zeroQ) (pullForm σ ω (c.map (fun i => mulQ (qN i) (invQ (qN k)))) n))) gzero) :=
  fold_cmul (corners σ.d k) (powQ (invQ (qN k)) σ.d, zeroQ)
    (fun c n => pullForm σ ω (c.map (fun i => mulQ (qN i) (invQ (qN k)))) n) h

/-- **The Riemann sum at a fixed grid size is Cauchy.** -/
theorem rsum_cauchy (σ : SSimplex) (ω : Form) (k : Nat)
    (h : ∀ c, c ∈ corners σ.d k → ∀ τ, τ ∈ ω →
      CauchyC (fun n => pullTerm σ τ (c.map (fun i => mulQ (qN i) (invQ (qN k)))) n)) :
    CauchyC (fun n => rsumS σ ω k n) :=
  rsum_fold σ ω k (fun c hc => form_cauchy σ ω _ (h c hc))

end RsumCauchy

#print axioms RsumCauchy.form_cauchy
#print axioms RsumCauchy.fold_cmul
#print axioms RsumCauchy.rsum_fold
#print axioms RsumCauchy.rsum_cauchy
