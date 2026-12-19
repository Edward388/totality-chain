/-
  lang/PDConnIso — SC_MAP step S4d (Poincaré duality by Mayer–Vietoris induction): the connecting map of a triple
  is an isomorphism on classes when the outer pair is acyclic. For maps g : S1 → S2, h : S2 → S3, k : S3 → S4 of
  cochain objects (lang/FiveLemF) with the sequence exact at S2 and at S3,
      S1 acyclic ⇒ h injective on classes (mono_mid),     S4 acyclic ⇒ h surjective on classes (epi_mid).
  For a triple V ⊆ Y ⊆ X (lang/PDRel) with X and V cones on the same vertex v, rel X V vanishes in every degree
  (lang/PDCone.rel_acyc), so the boundary map
      bdy : H_(m+1)(X, Y) → H_m(Y, V)
  is an isomorphism on classes (bdy_iso), in particular for V = ∅ (bdy_abs) and for the closed simplex X = wordB s
  (simplex_bdy): the homology of the closed simplex relative to any closed subcomplex Y, for instance its
  boundary, is the reduced homology of Y shifted by one. This is the homology side of the base case (Δ, ∂Δ),
  reduced to the reduced homology of the sphere ∂Δ.
    mono_mid, epi_mid, bdy_iso, empty_cone, bdy_abs, simplex_bdy
  Lean 4 core plus lang/PDCone; proofs by hand, no axioms.
-/
import lang.PDCone

namespace PDConnIso

open DetChain FiveLemF PDRel PDCone PDBall MVGlue

section
variable {R : Type} {K : CRing R}

/-- **acyclic first term: the middle map of an exact pair is injective on classes.** -/
theorem mono_mid {D1 D2 D3 : Type} {S1 : SQ K D1} {S2 : SQ K D2} {S3 : SQ K D3} (g : Hom S1 S2) (h : Hom S2 S3)
    (ex : Exact g h) (ac : ∀ x, S1.Z x → S1.Bd x) : Mono h := fun x hx hb => by
  obtain ⟨x1, hz, he⟩ := ex.ker x hx hb
  exact bd_of_eqv S2 x (g.f x1) he (g.mb x1 (ac x1 hz))

/-- **acyclic last term: the first map of an exact pair is surjective on classes.** -/
theorem epi_mid {D2 D3 D4 : Type} {S2 : SQ K D2} {S3 : SQ K D3} {S4 : SQ K D4} (h : Hom S2 S3) (k : Hom S3 S4)
    (ex : Exact h k) (ac : ∀ y, S4.Z y → S4.Bd y) : Epi h := fun y hy => ex.ker y hy (ac _ (k.mz y hy))

end

section
variable {R : Type} (K : CRing R)

/-- **the connecting map of a triple V ⊆ Y ⊆ X with X, V cones on the same vertex is an isomorphism.** -/
theorem bdy_iso (X Y V : List Nat → Bool) (cY : Closed Y) (hY : ∀ σ, Y σ = true → X σ = true)
    (hV : ∀ σ, V σ = true → Y σ = true) (v : Nat) (hX : ∀ σ, X σ = true → X (v :: σ) = true)
    (hVc : ∀ σ, V σ = true → V (v :: σ) = true) (m : Nat) :
    Mono (bdy K X Y V cY m) ∧ Epi (bdy K X Y V cY m) :=
  ⟨mono_mid (quo K X Y V hV (m + 1)) (bdy K X Y V cY m) (ex_bdy K X Y V cY hY hV m)
      (rel_acyc K X V v hX hVc (m + 1)),
    epi_mid (bdy K X Y V cY m) (inc K X Y V hY m) (ex_inc K X Y V cY hY hV m) (rel_acyc K X V v hX hVc m)⟩

/-- the empty complex is a cone on every vertex. -/
theorem empty_cone (v : Nat) : ∀ σ, (fun _ : List Nat => false) σ = true → (fun _ : List Nat => false) (v :: σ) = true :=
  fun _ h => h

/-- **H_(m+1)(X, Y) ≅ H_m(Y, ∅) for a cone X.** -/
theorem bdy_abs (X Y : List Nat → Bool) (cY : Closed Y) (hY : ∀ σ, Y σ = true → X σ = true) (v : Nat)
    (hX : ∀ σ, X σ = true → X (v :: σ) = true) (m : Nat) :
    Mono (bdy K X Y (fun _ => false) cY m) ∧ Epi (bdy K X Y (fun _ => false) cY m) :=
  bdy_iso K X Y (fun _ => false) cY hY (fun _ h => nomatch h) v hX (empty_cone v) m

/-- **the closed simplex relative to a closed subcomplex Y: H_(m+1)(Δ, Y) ≅ H_m(Y, ∅).** -/
theorem simplex_bdy (s : List Nat) (v : Nat) (hs : inL v s = true) (Y : List Nat → Bool) (cY : Closed Y)
    (hY : ∀ σ, Y σ = true → wordB s σ = true) (m : Nat) :
    Mono (bdy K (wordB s) Y (fun _ => false) cY m) ∧ Epi (bdy K (wordB s) Y (fun _ => false) cY m) :=
  bdy_abs K (wordB s) Y cY hY v (cone_word s v hs) m

end

end PDConnIso

#print axioms PDConnIso.mono_mid
#print axioms PDConnIso.epi_mid
#print axioms PDConnIso.bdy_iso
#print axioms PDConnIso.empty_cone
#print axioms PDConnIso.bdy_abs
#print axioms PDConnIso.simplex_bdy
