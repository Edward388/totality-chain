/-
  ns/ProdComm.lean — T37 map step 2½D-H1 (second piece): the weighted production term of the z-part θ = s_z,
      P_W = Σ_r W_r s_z(r) (Nl(s, s))_z(r),
  is a commutator: by the antisymmetry B(u, v, w) + B(u, w, v) = 0 of the Galerkin trilinear form,
      2 P_W = Σ_{p,q,r} δ_{pqr} ι (s_p · k_q) θ_q θ_r (W_r − W_q).
  For W = 1 the right side vanishes (ns/PassiveZ); for W_r = |k_r|² the weight difference W_r − W_q carries the
  gradient that the size bound (step -3) estimates.
    wz        the weighted z-field (0, 0, W s_z)
    prod_B    P_W = B(k, s, zf s, wz W s)
    prod_comm the commutator identity
    prod_proj the same term with the Leray projection on every mode (proj_z)
  Lean 4 core plus ns/PassiveZ. Proofs by hand.
-/
import ns.PassiveZ

namespace ProdComm
open DetChain NSChain LibRing FourierGalerkin Enstrophy2D Embed2D GalerkinForce LerayProj LerayProj2 PlanarCN
  PlanarInv PassiveZ

section Ring
variable {R : Type} (K : CRing R) {I : Type}

/-- The weighted z-field (0, 0, W_q s_z(q)). -/
def wz (W : I → R) (s : I → V3 R) (q : I) : V3 R := ⟨K.zero, K.zero, K.mul (W q) (s q).z⟩

theorem wz_dot (W : I → R) (s : I → V3 R) (N : V3 R) (r : I) :
    dot3 K (wz K W s r) N = K.mul (W r) (K.mul (s r).z N.z) := by
  show K.add (K.add (K.mul K.zero N.x) (K.mul K.zero N.y)) (K.mul (K.mul (W r) (s r).z) N.z)
    = K.mul (W r) (K.mul (s r).z N.z)
  generalize N.x = x
  generalize N.y = y
  generalize N.z = z
  generalize (s r).z = c
  generalize W r = w
  lib_ring

/-- The weighted production term is a value of the trilinear form. -/
theorem prod_B (l : List I) (δ : I → I → I → R) (ι : R) (k s : I → V3 R) (W : I → R) :
    lsum K (fun r => K.mul (W r) (K.mul (s r).z (Nl K l δ ι k s (zf K s) r).z)) l
    = B K l δ ι k s (zf K s) (wz K W s) := by
  rw [B_eq]
  exact lsum_ext K _ _ (fun r => (wz_dot K W s _ r).symm) l

/-- Pointwise: the two orders of the weighted pair differ by the weight difference. -/
theorem pt (c : R) (W : I → R) (s : I → V3 R) (q r : I) :
    K.add (K.mul c (dot3 K (zf K s q) (wz K W s r))) (K.neg (K.mul c (dot3 K (wz K W s q) (zf K s r))))
    = K.mul c (K.mul (K.mul (s q).z (s r).z) (K.add (W r) (K.neg (W q)))) := by
  show K.add (K.mul c (K.add (K.add (K.mul K.zero K.zero) (K.mul K.zero K.zero))
      (K.mul (s q).z (K.mul (W r) (s r).z))))
    (K.neg (K.mul c (K.add (K.add (K.mul K.zero K.zero) (K.mul K.zero K.zero))
      (K.mul (K.mul (W q) (s q).z) (s r).z))))
    = K.mul c (K.mul (K.mul (s q).z (s r).z) (K.add (W r) (K.neg (W q))))
  generalize (s q).z = a
  generalize (s r).z = b
  generalize W r = x
  generalize W q = y
  lib_ring

/-- **Commutator form of the weighted production term.** -/
theorem prod_comm (l : List I) (δ : I → I → I → R) (ι : R) (k s : I → V3 R) (W : I → R)
    (hdiv : ∀ p, dot3 K (s p) (k p) = K.zero)
    (htri : ∀ p q r, δ p q r = K.zero ∨ (δ p q r = K.one ∧ add3 K (k q) (k r) = neg3 K (k p)))
    (hsym : ∀ p q r, δ p q r = δ p r q) :
    K.add (lsum K (fun r => K.mul (W r) (K.mul (s r).z (Nl K l δ ι k s (zf K s) r).z)) l)
      (lsum K (fun r => K.mul (W r) (K.mul (s r).z (Nl K l δ ι k s (zf K s) r).z)) l)
    = lsum K (fun p => lsum K (fun q => lsum K (fun r =>
        K.mul (K.mul (δ p q r) (K.mul ι (dot3 K (s p) (k q))))
          (K.mul (K.mul (s q).z (s r).z) (K.add (W r) (K.neg (W q))))) l) l) l := by
  rw [prod_B]
  have a := antisym K l δ ι k s (zf K s) (wz K W s) hdiv htri hsym
  have e := neg_unique K _ _ a
  refine (congrArg (K.add (B K l δ ι k s (zf K s) (wz K W s))) e).trans ?_
  unfold B
  rw [← lsum_neg, ← lsum_add]
  apply lsum_ext
  intro p
  rw [← lsum_neg, ← lsum_add]
  apply lsum_ext
  intro q
  rw [← lsum_neg, ← lsum_add]
  apply lsum_ext
  intro r
  exact pt K _ W s q r

/-- The production term with the Leray projection on every mode (planar wave vectors) is the same sum. -/
theorem prod_proj (l : List I) (δ : I → I → I → R) (ι : R) (k2 : I → V2 R) (κ' W : I → R) (s : I → V3 R) :
    lsum K (fun r => K.mul (W r) (K.mul (s r).z
      (proj K (κ' r) (emb K (k2 r)) (Nl K l δ ι (fun p => emb K (k2 p)) s s r)).z)) l
    = lsum K (fun r => K.mul (W r) (K.mul (s r).z (Nl K l δ ι (fun p => emb K (k2 p)) s (zf K s) r).z)) l :=
  lsum_ext K _ _ (fun r => by rw [proj_z]; try rfl) l

end Ring
end ProdComm

#print axioms ProdComm.wz_dot
#print axioms ProdComm.prod_B
#print axioms ProdComm.pt
#print axioms ProdComm.prod_comm
#print axioms ProdComm.prod_proj
