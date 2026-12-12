/-
  lang/SphereLow — SC_MAP steps S4c–S4d (Poincaré duality for the Betti Weil cohomology), the sphere below the top
  degree: the reduced cohomology of ∂Δ vanishes in degrees i < d. For Δ = x :: t (x not among the vertices t,
  |t| = d + 1) and an i-cochain φ (i + 1 < |t|) that is a cocycle on the (i + 1)-faces of ∂Δ,
      φ(σ) = δ(cone x φ)(σ)   for every i-face σ of Δ                                              (sphere_low)
  (for i = 0, δ of a (−1)-cochain: φ is constant on the vertices). The (i + 1)-faces used, x :: σ with σ ⊆ t, have
  at most |t| vertices, so they are faces of ∂Δ. With lang/SphereTop (H^d(∂Δ) ≅ R through ∂Δ) this computes the
  cohomology of the sphere: R in degrees 0 and d, 0 in between, as Poincaré duality H^i ≅ H^(d−i) requires.
    Sub, memB_sub, sub_nil, sub_cases, sphere_low
  Lean 4 core plus lang/SphereTop; proofs by hand (lib_ring), no axioms.
-/
import lang.SphereTop

namespace SphereLow

open DetChain SimpCob SphereTop

/-- σ is a face (sublist) of l. -/
def Sub : List Nat → List Nat → Prop
  | [], _ => True
  | _ :: _, [] => False
  | a :: s, b :: l => (a = b ∧ Sub s l) ∨ Sub (a :: s) l

theorem memB_sub (x : Nat) : ∀ σ l : List Nat, Sub σ l → memB x l = false → memB x σ = false
  | [], _, _, _ => rfl
  | _ :: _, [], h, _ => False.elim h
  | a :: s, b :: l, h, hx =>
    match cond_false _ _ hx with
    | ⟨h1, h2⟩ =>
      have h' : (a = b ∧ Sub s l) ∨ Sub (a :: s) l := h
      match h' with
      | Or.inl ⟨e, hs⟩ => by
        show cond (Nat.beq x a) true (memB x s) = false
        rw [e, h2]
        exact memB_sub x s l hs h1
      | Or.inr hs => memB_sub x (a :: s) l hs h1

theorem sub_nil : ∀ t : List Nat, Sub [] t
  | [] => trivial
  | _ :: _ => trivial

/-- a face of x :: t either is a face of t or is x :: s with s a face of t. -/
theorem sub_cases (x : Nat) (t : List Nat) : ∀ σ : List Nat, Sub σ (x :: t) →
    Sub σ t ∨ Exists fun s => σ = x :: s ∧ Sub s t
  | [], _ => Or.inl (sub_nil t)
  | a :: s, h =>
    have h' : (a = x ∧ Sub s t) ∨ Sub (a :: s) t := h
    match h' with
    | Or.inl ⟨e, hs⟩ => Or.inr (Exists.intro s (And.intro (congrArg (fun b => b :: s) e) hs))
    | Or.inr hs => Or.inl hs

variable {R : Type} (K : CRing R)

/-- **the reduced cohomology of ∂Δ vanishes below the top degree**: a cocycle on the (i + 1)-faces of ∂Δ is
    δ(cone x φ) on every i-face. -/
theorem sphere_low (i x : Nat) (t : List Nat) (hx : memB x t = false) (hi : i + 1 < t.length) (φ : List Nat → R)
    (hφ : ∀ τ, Sub τ (x :: t) → τ.length = i + 1 + 1 → τ.length ≤ t.length → cob K (i + 1) φ τ = K.zero)
    (σ : List Nat) (hσ : Sub σ (x :: t)) (hl : σ.length = i + 1) : φ σ = cob K i (cone K x φ) σ :=
  match sub_cases x t σ hσ with
  | Or.inl hs => by
    have h0 : cob K (i + 1) φ (x :: σ) = K.zero :=
      hφ (x :: σ) (Or.inl (And.intro rfl hs)) (congrArg Nat.succ hl)
        (Nat.le_trans (Nat.le_of_eq (congrArg Nat.succ hl)) (Nat.succ_le_of_lt hi))
    rw [sphere_top K i x σ (memB_sub x σ t hs hx) φ, h0]
    lib_ring
  | Or.inr ⟨s, e, hs⟩ => by
    rw [e]
    exact (cone_cob K i x φ s (memB_sub x s t hs hx)).symm

end SphereLow

#print axioms SphereLow.Sub
#print axioms SphereLow.memB_sub
#print axioms SphereLow.sub_nil
#print axioms SphereLow.sub_cases
#print axioms SphereLow.sphere_low
