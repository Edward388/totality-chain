/-
  lang/PDCone — SC_MAP step S4d (Poincaré duality by Mayer–Vietoris induction), the base case on the homology
  side for cone pairs. If X and Y are both cones on the same vertex v (X σ ⇒ X (v :: σ), Y σ ⇒ Y (v :: σ)), the
  relative homology rel X Y m vanishes in every degree: for a cycle F the chain G χ = F (H_v χ) satisfies
      F ψ − G (δ ψ) = F (δ (H_v ψ))                       (lib/ConeVertex.cone_htpy, the cone homotopy)
  and the right side is local to Y because F ∘ δ is and H_v preserves agreement on Y (rel_acyc). In the ordered
  model the empty word is the augmentation simplex, so this is the reduced statement and holds also in degree 0.
  Hence the cap product with any relative cycle onto rel X Y is surjective on classes (cone_epi, with the zero
  cocycle coc_zero), and with lang/PDBall.cone_mono an isomorphism on classes (cone_iso). For the closed simplex
  wordB s this covers the pairs (wordB s, wordB t) with a common vertex v of s and t (face_iso) and the absolute
  case Y = ∅ (abs_iso).
    coc_zero, rel_acyc, cone_epi, cone_iso, empty_closed, face_iso, abs_iso
  Lean 4 core plus lang/PDBall; proofs by hand (lib_ring), no axioms.
-/
import lang.PDBall
import lib.RingTac

namespace PDCone

open DetChain LibRing LibSum SimpCup SimpCob MVGlue LibSimpCap MVCap FiveLemF PDLoc PDRel PDCapRel LibConeVertex
  PDBall

section
variable {R : Type} (K : CRing R)

/-- the zero cochain is a cocycle on every complex. -/
theorem coc_zero (X : List Nat → Bool) (m : Nat) : CocOn K X (m + 1) (fun _ => K.zero) := fun τ _ =>
  (cob_on K (m + 1) (fun _ => K.zero) (fun σ => K.mul K.zero ((fun _ : List Nat => K.zero) σ)) τ (fun _ => by
    show K.zero = K.mul K.zero K.zero
    lib_ring)).trans ((PDRel.cob_mul K (m + 1) K.zero (fun _ => K.zero) τ).trans (by
      show K.mul K.zero (cob K (m + 1) (fun _ => K.zero) τ) = K.zero
      lib_ring))

/-- **a pair of cones on the same vertex has no relative homology**: every cycle is a boundary. -/
theorem rel_acyc (X Y : List Nat → Bool) (v : Nat) (hX : ∀ σ, X σ = true → X (v :: σ) = true)
    (hY : ∀ σ, Y σ = true → Y (v :: σ) = true) (m : Nat) (F : (List Nat → R) → R) (hF : (rel K X Y m).Z F) :
    (rel K X Y m).Bd F := by
  have lF : Lin K F := hF.1.1
  have xF : Loc X F := hF.1.2
  have e : ∀ ψ : List Nat → R, K.add (F ψ) (K.neg (F (hc v (cob K (m + 1) ψ)))) = F (cob K m (hc v ψ)) :=
    fun ψ => by
      have h1 : F ψ = F (fun σ => K.add (hc v (cob K (m + 1) ψ) σ) (cob K m (hc v ψ) σ)) :=
        xF ψ _ (fun σ _ => (cone_htpy K v m ψ σ).symm)
      rw [h1, lF.1 (hc v (cob K (m + 1) ψ)) (cob K m (hc v ψ))]
      lib_ring
  refine ⟨hF.1, fun χ => F (hc v χ), ⟨⟨fun a b => lF.1 (hc v a) (hc v b), fun c a => lF.2 c (hc v a)⟩,
    fun χ χ' h => xF _ _ (fun σ hσ => h _ (hX σ hσ))⟩, fun ψ ψ' h => ?_⟩
  show K.add (F ψ) (K.neg (F (hc v (cob K (m + 1) ψ)))) = K.add (F ψ') (K.neg (F (hc v (cob K (m + 1) ψ'))))
  rw [e ψ, e ψ']
  exact hF.2 (hc v ψ) (hc v ψ') (fun σ hσ => h _ (hY σ hσ))

/-- **the cap product onto the homology of a cone pair is surjective on classes.** -/
theorem cone_epi (X Y : List Nat → Bool) (cX : Closed X) (cY : Closed Y) (v : Nat)
    (hX : ∀ σ, X σ = true → X (v :: σ) = true) (hY : ∀ σ, Y σ = true → Y (v :: σ) = true) (p r : Nat)
    (γ : Chn R) (hS : SuppIn X γ) (hbd : SuppIn Y (bdc K (p + 1 + (r + 1)) γ)) :
    Epi (capR K X Y cX cY p r γ hS hbd) := fun y hy =>
  ⟨fun _ => K.zero, coc_zero K X (p + 1),
    (rel K X Y (r + 1)).bext y _ (fun ψ => by
      show y ψ = K.add (y ψ) (K.neg (ev K ψ (capc K (p + 1) (fun _ => K.zero) γ)))
      rw [PDHom.ev_cap_zero K (p + 1) ψ γ]
      lib_ring) (rel_acyc K X Y v hX hY (r + 1) y hy)⟩

/-- **on a cone pair the cap product is an isomorphism on classes.** -/
theorem cone_iso (X Y : List Nat → Bool) (cX : Closed X) (cY : Closed Y) (v : Nat)
    (hX : ∀ σ, X σ = true → X (v :: σ) = true) (hY : ∀ σ, Y σ = true → Y (v :: σ) = true) (p r : Nat)
    (γ : Chn R) (hS : SuppIn X γ) (hbd : SuppIn Y (bdc K (p + 1 + (r + 1)) γ)) :
    Mono (capR K X Y cX cY p r γ hS hbd) ∧ Epi (capR K X Y cX cY p r γ hS hbd) :=
  ⟨cone_mono K X Y cX cY v hX p r γ hS hbd, cone_epi K X Y cX cY v hX hY p r γ hS hbd⟩

/-- the empty complex. -/
theorem empty_closed : Closed (fun _ : List Nat => false) := fun _ _ h => h

/-- **the closed simplex relative to a closed face with a common vertex.** -/
theorem face_iso (s t : List Nat) (v : Nat) (hs : inL v s = true) (ht : inL v t = true) (p r : Nat) (γ : Chn R)
    (hS : SuppIn (wordB s) γ) (hbd : SuppIn (wordB t) (bdc K (p + 1 + (r + 1)) γ)) :
    Mono (capR K (wordB s) (wordB t) (closed_word s) (closed_word t) p r γ hS hbd)
      ∧ Epi (capR K (wordB s) (wordB t) (closed_word s) (closed_word t) p r γ hS hbd) :=
  cone_iso K (wordB s) (wordB t) (closed_word s) (closed_word t) v (cone_word s v hs) (cone_word t v ht) p r γ hS hbd

/-- **the closed simplex, absolute (relative to the empty complex).** -/
theorem abs_iso (s : List Nat) (v : Nat) (hs : inL v s = true) (p r : Nat) (γ : Chn R)
    (hS : SuppIn (wordB s) γ) (hbd : SuppIn (fun _ => false) (bdc K (p + 1 + (r + 1)) γ)) :
    Mono (capR K (wordB s) (fun _ => false) (closed_word s) empty_closed p r γ hS hbd)
      ∧ Epi (capR K (wordB s) (fun _ => false) (closed_word s) empty_closed p r γ hS hbd) :=
  cone_iso K (wordB s) (fun _ => false) (closed_word s) empty_closed v (cone_word s v hs) (fun _ h => h) p r γ hS hbd

end

end PDCone

#print axioms PDCone.coc_zero
#print axioms PDCone.rel_acyc
#print axioms PDCone.cone_epi
#print axioms PDCone.cone_iso
#print axioms PDCone.empty_closed
#print axioms PDCone.face_iso
#print axioms PDCone.abs_iso
