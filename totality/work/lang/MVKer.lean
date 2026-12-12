/-
  lang/MVKer — SC_MAP step S4d (Poincaré duality by Mayer–Vietoris induction): exactness of the Mayer–Vietoris
  sequence of simplicial cochains at H(A ∩ B). For closed complexes A, B and a cocycle χ on A ∩ B whose connecting
  cochain (lang/MVConn) is a coboundary on A ∪ B, conn χ = δΘ, the cochains
      φ = ext0 χ − Θ   (on A),        ψ = −Θ   (on B)
  are cocycles and χ = φ − ψ on A ∩ B (mv_ker): the kernel of the connecting map is the image of H(A) ⊕ H(B).
    or_l, or_r, mv_ker
  Lean 4 core plus lang/MVConn; proofs by hand (lib_ring), no axioms.
-/
import lang.MVConn
import lib.RingTac

namespace MVKer

open DetChain LibRing SimpCob MVGlue MVExact MVConn

theorem or_l : ∀ a b : Bool, a = true → (a || b) = true
  | true, _, _ => rfl
  | false, _, h => Bool.noConfusion h

theorem or_r : ∀ a b : Bool, b = true → (a || b) = true
  | true, _, _ => rfl
  | false, _, h => h

section
variable {R : Type} (K : CRing R)

/-- **Mayer–Vietoris exactness at H(A ∩ B).** -/
theorem mv_ker (A B : List Nat → Bool) (hA : Closed A) (hB : Closed B) (n : Nat) (χ Θ : List Nat → R)
    (hχ : CocOn K (inter A B) n χ)
    (hΘ : ∀ τ, union A B τ = true → conn K A B n χ τ = cob K n Θ τ) :
    Exists fun φ : List Nat → R => Exists fun ψ : List Nat → R =>
      CocOn K A n φ ∧ CocOn K B n ψ ∧ ∀ σ, A σ = true → B σ = true → χ σ = K.add (φ σ) (K.neg (ψ σ)) := by
  refine ⟨fun σ => K.add (ext0 K (inter A B) χ σ) (K.neg (Θ σ)), fun σ => K.neg (Θ σ), ?_, ?_, ?_⟩
  · intro τ hτ
    have e1 : conn K A B n χ τ = cob K n (ext0 K (inter A B) χ) τ := glue_left A _ _ τ hτ
    have e2 := hΘ τ (or_l _ _ hτ)
    rw [cob_sub K n (ext0 K (inter A B) χ) Θ τ, ← e2, e1]
    lib_ring
  · intro τ hτ
    rw [cob_neg K n Θ τ, ← hΘ τ (or_r _ _ hτ)]
    show K.neg (cond (A τ) (cob K n (ext0 K (inter A B) χ) τ) K.zero) = K.zero
    cases hAt : A τ with
    | true =>
      show K.neg (cob K n (ext0 K (inter A B) χ) τ) = K.zero
      rw [cob_ext0 K (inter A B) (inter_closed A B hA hB) n χ τ (and_tt' _ _ hAt hτ),
        hχ τ (and_tt' _ _ hAt hτ)]
      lib_ring
    | false =>
      show K.neg K.zero = K.zero
      lib_ring
  · intro σ ha hb
    show χ σ = K.add (K.add (ext0 K (inter A B) χ σ) (K.neg (Θ σ))) (K.neg (K.neg (Θ σ)))
    rw [ext0_on K (inter A B) χ σ (and_tt' _ _ ha hb)]
    lib_ring

end

end MVKer

#print axioms MVKer.or_l
#print axioms MVKer.or_r
#print axioms MVKer.mv_ker
