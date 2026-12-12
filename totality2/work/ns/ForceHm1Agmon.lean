/-
  ns/ForceHm1Agmon.lean — T37 G795-P, lemma P5b-c (second part): the H^(-1) norm of the Galerkin force with the
  Agmon cut, uniform in the truncation, over an ordered field. For integer modes (nonzero, distinct on l,
  |k|_∞ ≤ M + 1), a cut Kc + 1 ≤ M, a divergence-free u and weights ν'_r|k_r|² = 1:
      Σ_r ν'_r|N_r(u, v)|² ≤ ι²·(Z(u) + A(u)/(Kc+2)²)·((108(Kc+1) + 108(Kc+2))·‖v‖²)
  (ForceHm1Mu.hm1_mu with the cut weights μ, ν of ForceAgmon: mu_le, nu_sum, munu; triad condition CNSmallData.tri_int).
  Compared with ForceAgmon.force_agmon the last factor is ‖v‖² instead of Z(v): with (Kc+2)² ≈ A/Z this is
  ‖N(u,v)‖²_{H⁻¹} ≲ ι²√(Z A)·‖v‖², the B of CNHighForce.

  Lean 4 core plus ns/ForceAgmon, ns/ForceHm1Mu, ns/CNSmallData. Proofs by hand.
-/
import ns.ForceAgmon
import ns.ForceHm1Mu
import ns.CNSmallData

namespace ForceHm1Agmon
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstGalerkin ForceTwoScale ForceSobW CastZAdd WeightH2 LatticeSum
  LatticeBound LatticeStep LatticeStep2 LatticeSum2 LatticeBound2 LatticeTail4 ForceAgmon

variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
/-- **‖N(u,v)‖²_{H⁻¹} ≤ ι²(Z + A/(Kc+2)²)·108(2Kc+3)·‖v‖²**, truncation-uniform. -/
theorem hm1_agmon (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (ι : R) (u v : I → V3 R) (Kc M : Nat) (hKM : Kc + 1 ≤ M)
    (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (νr : I → R)
    (hdiv : ∀ p, dot3 K (u p) (kv K kz p) = K.zero)
    (hνn : ∀ r, O.nn (νr r)) (hν : ∀ r, K.mul (νr r) (dot3 K (kv K kz r) (kv K kz r)) = K.one) :
    Le K O.toCone (lsum K (fun r => K.mul (νr r) (dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) u v r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) u v r))) l)
      (K.mul (K.mul ι ι)
        (K.mul (K.add (lsum K (fun p => K.mul (wt K kz p) (dot3 K (u p) (u p))) l)
            (K.mul (K.mul (iv K inv (Kc + 2)) (iv K inv (Kc + 2)))
              (lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (u p) (u p))) l)))
          (K.mul (K.add (K.mul (castN K 108) (castN K (Kc + 1))) (K.mul (castN K 108) (castN K (Kc + 2))))
            (lsum K (fun q => dot3 K (v q) (v q)) l)))) := by
  have T := ForceHm1Mu.hm1_mu K O.toCone l (TriadSparse.delta K kz) ι (kv K kz) u v νr (mu K inv kz Kc) (nu K inv kz Kc)
    (fun p q r => CNSmallData.tri_int K kz p q r) hdiv
    (fun p r => TriadSparse.spA K O.toCone kz l hd p r) (fun p q => TriadSparse.spB K O.toCone kz l hd p q)
    hνn hν (munu K O inv mul_inv h10 kz h1 Kc)
  refine le_trans' K O.toCone _ _ _ T ?_
  have hH := ForceBound.lsum_le K O.toCone _ _ (fun p => mu_le K O inv kz Kc u p) l
  rw [NSChain.lsum_add, NSChain.lsum_mul_left] at hH
  have hN := nu_sum K O inv mul_inv h10 l kz hd h1 Kc M hKM hM
  have hE : O.nn (lsum K (fun q => dot3 K (v q) (v q)) l) :=
    ForceBound.lsum_nn K O.toCone _ (fun q => dot3_nn K O.toCone _) l
  have hSE := le_mul_right' K O.toCone hN hE
  have hHn : O.nn (lsum K (fun p => K.mul (K.mul (mu K inv kz Kc p) (mu K inv kz Kc p)) (dot3 K (u p) (u p))) l) :=
    ForceBound.lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _)) l
  have hS'n : O.nn (K.mul (K.add (K.mul (castN K 108) (castN K (Kc + 1))) (K.mul (castN K 108) (castN K (Kc + 2))))
      (lsum K (fun q => dot3 K (v q) (v q)) l)) :=
    O.nn_mul _ _ (O.nn_add _ _ (O.nn_mul _ _ (RatModel.nn_cast K O.toCone 108) (RatModel.nn_cast K O.toCone _))
      (O.nn_mul _ _ (RatModel.nn_cast K O.toCone 108) (RatModel.nn_cast K O.toCone _))) hE
  have hB := WeightedCS.le_mul_both' K O.toCone _ _ _ _ hHn hS'n hH hSE
  exact le_mul_nn K O.toCone _ _ _ (O.nn_sq ι) hB

end ForceHm1Agmon

#print axioms ForceHm1Agmon.hm1_agmon
