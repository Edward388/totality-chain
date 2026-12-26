/-
  ns/Enst2DG.lean — T37 goal G795cnB2-c (viii) (the bound part of G795cnR2 for runs that stay two-dimensional):
      G795cnB2_2D: for every finite datum L, viscosity nu > 0 and time T there is B such that for every N > 0 and
      every truncation R, every good approximate Crank-Nicolson run (stmt/NSCNR2.CNRunG) that stays
      two-dimensional has enstrophy <= B up to time T (t <= T N).
  B = 2^{|L|} S + T / (2 nu) with S = sum_{(k, v) in L} |k|^2 |v|^2 (ns/Enst2DBound.enst2d_bound), with the box
  enstrophy as the chain's left fold (ns/FlatV.qsum_lsum).
    G795cnB2_2D   the two-dimensional bound part
    g2d           its proof
  Lean 4 core plus ns/Enst2DBound, hodge/QLe. Proofs by hand.
-/
import ns.Enst2DBound
import hodge.QLe

namespace Enst2DG
open LibRat LibRing GalerkinQ FlatV GalerkinCN Triad2D Plane2DS Open.NS

/-- The bound part of G795cnR2 for runs that stay two-dimensional. -/
def G795cnB2_2D : Prop :=
  ∀ (L : List (K3 × V)) (ν : Q) (T : Nat), 0 < ν.num →
    ∃ B : Q, ∃ N0 : Nat, ∀ (N R : Nat), N0 ≤ N → 0 < N →
      ∀ (a : Nat → K3 → V) (ψ : Nat → K3 → Cx), CNRunG R N ν L a → (∀ t, TwoD (a t) (ψ t)) →
        ∀ t, t ≤ T * N → leQ (enstrophy R (a t)) B

/-- **Two-dimensional runs: the enstrophy stays below 2^{|L|} S + T / (2 nu).** -/
theorem g2d : G795cnB2_2D := fun L ν T hν =>
  ⟨ratR.add (ratR.mul (E0Bound.pw L.length) (BoxDelta.lsumG (fun e => ratR.mul (k2 e.1) (vnorm2 e.2)) L))
      (ratR.mul (qI (Int.ofNat T)) (invQ (ratR.mul (qI 2) ν))), 0,
    fun N R _ hN a ψ hrun h2 t ht => QLe.le_of_nn_sub (by
      unfold enstrophy
      rw [FlatV.qsum_lsum (fun k => mulQ (k2 k) (vnorm2 (a t k))) (box R)]
      exact Enst2DBound.enst2d_bound R N T hN ν hν L a ψ hrun h2 t ht)⟩

end Enst2DG

#print axioms Enst2DG.G795cnB2_2D
#print axioms Enst2DG.g2d
