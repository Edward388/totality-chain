/-
  ns/NlHoriz.lean — T37 map step 2½D-H1 (piece -3a): with planar wave vectors k_p = (k2_p, 0) the Galerkin force
  Nl(s, v) sees only the horizontal part (s_x, s_y, 0) of the advecting field s, so the size bound of the
  production term can use the norms of the planar flow alone (not of θ = s_z).
    hz, dot_h, coef_h, nl_congr, nl_horiz
  Lean 4 core plus ns/PassiveZ. Proofs by hand.
-/
import ns.PassiveZ

namespace NlHoriz
open DetChain NSChain LibRing FourierGalerkin Enstrophy2D Embed2D GalerkinForce

section Ring
variable {R : Type} (K : CRing R) {I : Type}

/-- The horizontal part (s_x, s_y, 0) of a field. -/
def hz (s : I → V3 R) (p : I) : V3 R := ⟨(s p).x, (s p).y, K.zero⟩

theorem dot_h (s : I → V3 R) (p : I) (k : V2 R) : dot3 K (s p) (emb K k) = dot3 K (hz K s p) (emb K k) := by
  show K.add (K.add (K.mul (s p).x k.x) (K.mul (s p).y k.y)) (K.mul (s p).z K.zero)
    = K.add (K.add (K.mul (s p).x k.x) (K.mul (s p).y k.y)) (K.mul K.zero K.zero)
  generalize (s p).x = a
  generalize (s p).y = b
  generalize (s p).z = c
  generalize k.x = d
  generalize k.y = e
  lib_ring

theorem coef_h (δ : I → I → I → R) (ι : R) (k2 : I → V2 R) (s : I → V3 R) (p q r : I) :
    coef K δ ι (fun p => emb K (k2 p)) s p q r = coef K δ ι (fun p => emb K (k2 p)) (hz K s) p q r := by
  unfold coef
  rw [dot_h K s p (k2 q)]
  try rfl

/-- The force depends on the advecting field only through the coefficients. -/
theorem nl_congr (l : List I) (δ : I → I → I → R) (ι : R) (k u u' v : I → V3 R) (r : I)
    (hc : ∀ p q, coef K δ ι k u p q r = coef K δ ι k u' p q r) :
    Nl K l δ ι k u v r = Nl K l δ ι k u' v r := by
  have e : ∀ f : I → R, lsum K (fun p => lsum K (fun q => K.mul (coef K δ ι k u p q r) (f q)) l) l
      = lsum K (fun p => lsum K (fun q => K.mul (coef K δ ι k u' p q r) (f q)) l) l :=
    fun f => lsum_ext K _ _ (fun p => lsum_ext K _ _ (fun q => congrArg (fun c => K.mul c (f q)) (hc p q)) l) l
  unfold Nl
  exact congr (congr (congrArg V3.mk (e (fun q => (v q).x))) (e (fun q => (v q).y))) (e (fun q => (v q).z))

/-- **Horizontal force**: with planar wave vectors Nl(s, v) = Nl((s_x, s_y, 0), v). -/
theorem nl_horiz (l : List I) (δ : I → I → I → R) (ι : R) (k2 : I → V2 R) (s v : I → V3 R) (r : I) :
    Nl K l δ ι (fun p => emb K (k2 p)) s v r = Nl K l δ ι (fun p => emb K (k2 p)) (hz K s) v r :=
  nl_congr K l δ ι _ s (hz K s) v r (fun p q => coef_h K δ ι k2 s p q r)

end Ring
end NlHoriz

#print axioms NlHoriz.dot_h
#print axioms NlHoriz.coef_h
#print axioms NlHoriz.nl_congr
#print axioms NlHoriz.nl_horiz
