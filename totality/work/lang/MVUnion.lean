/-
  lang/MVUnion — SC_MAP step S4d (Poincaré duality by Mayer–Vietoris induction): exactness of the Mayer–Vietoris
  sequence of simplicial cochains at H^(n+1)(A ∪ B), for closed complexes A, B.
  (i) restriction after the connecting map is zero: for a cocycle χ on A ∩ B, conn χ = δ(ext0 χ) on A
      (conn_res_A) and conn χ = 0 on B (conn_res_B);
  (ii) a cochain ω on A ∪ B whose restrictions are coboundaries, ω = δα on A and ω = δβ on B, is
      conn χ + δΘ on A ∪ B with χ = α − β a cocycle on A ∩ B and Θ = glue A (α − ext0 χ) β (mv_union).
    conn_res_A, conn_res_B, mv_union
  Lean 4 core plus lang/MVKer; proofs by hand (lib_ring), no axioms.
-/
import lang.MVKer
import lib.RingTac

namespace MVUnion

open DetChain LibRing SimpCob MVGlue MVExact MVConn

section
variable {R : Type} (K : CRing R)

/-- on A the connecting cochain is the coboundary δ(ext0 χ). -/
theorem conn_res_A (A B : List Nat → Bool) (n : Nat) (χ : List Nat → R) (τ : List Nat) (h : A τ = true) :
    conn K A B n χ τ = cob K n (ext0 K (inter A B) χ) τ :=
  glue_left A _ _ τ h

/-- **on B the connecting cochain of a cocycle vanishes.** -/
theorem conn_res_B (A B : List Nat → Bool) (hA : Closed A) (hB : Closed B) (n : Nat) (χ : List Nat → R)
    (hχ : CocOn K (inter A B) n χ) (τ : List Nat) (h : B τ = true) : conn K A B n χ τ = K.zero := by
  show cond (A τ) (cob K n (ext0 K (inter A B) χ) τ) K.zero = K.zero
  cases hAt : A τ with
  | true =>
    show cob K n (ext0 K (inter A B) χ) τ = K.zero
    rw [cob_ext0 K (inter A B) (inter_closed A B hA hB) n χ τ (and_tt' _ _ hAt h)]
    exact hχ τ (and_tt' _ _ hAt h)
  | false => rfl

/-- **Mayer–Vietoris exactness at H(A ∪ B).** -/
theorem mv_union (A B : List Nat → Bool) (hA : Closed A) (hB : Closed B) (n : Nat) (ω α β : List Nat → R)
    (hα : ∀ τ, A τ = true → ω τ = cob K n α τ) (hβ : ∀ τ, B τ = true → ω τ = cob K n β τ) :
    Exists fun χ : List Nat → R => Exists fun Θ : List Nat → R =>
      CocOn K (inter A B) n χ ∧ ∀ τ, union A B τ = true → ω τ = K.add (conn K A B n χ τ) (cob K n Θ τ) := by
  refine ⟨fun σ => K.add (α σ) (K.neg (β σ)),
    glue A (fun σ => K.add (α σ) (K.neg (ext0 K (inter A B) (fun σ => K.add (α σ) (K.neg (β σ))) σ))) β, ?_, ?_⟩
  · intro τ hτ
    rw [cob_sub K n α β τ, ← hα τ (and_l' _ _ hτ), ← hβ τ (and_r' _ _ hτ)]
    lib_ring
  · have hag : ∀ σ, A σ = true → B σ = true →
        K.add (α σ) (K.neg (ext0 K (inter A B) (fun σ => K.add (α σ) (K.neg (β σ))) σ)) = β σ := fun σ ha hb => by
      rw [ext0_on K (inter A B) _ σ (and_tt' _ _ ha hb)]
      show K.add (α σ) (K.neg (K.add (α σ) (K.neg (β σ)))) = β σ
      lib_ring
    intro τ hτ
    cases hAt : A τ with
    | true =>
      rw [cob_on K n _ (fun σ => K.add (α σ) (K.neg (ext0 K (inter A B) (fun σ => K.add (α σ) (K.neg (β σ))) σ))) τ
        (fun i => glue_left A _ _ _ (hA τ i hAt)), cob_sub K n α _ τ, conn_res_A K A B n _ τ hAt, ← hα τ hAt]
      lib_ring
    | false =>
      have hBt : B τ = true := by
        have h2 : (A τ || B τ) = true := hτ
        rw [hAt] at h2
        exact h2
      rw [cob_on K n _ β τ (fun i => glue_right A B _ _ hag _ (hB τ i hBt)), ← hβ τ hBt]
      show ω τ = K.add (cond (A τ) _ K.zero) (ω τ)
      rw [hAt]
      show ω τ = K.add K.zero (ω τ)
      lib_ring

end

end MVUnion

#print axioms MVUnion.conn_res_A
#print axioms MVUnion.conn_res_B
#print axioms MVUnion.mv_union
