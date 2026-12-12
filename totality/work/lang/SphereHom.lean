/-
  lang/SphereHom — SC_MAP steps S4c–S4d (fundamental class and Poincaré duality for the Betti Weil cohomology),
  top homology of a sphere: every d-cycle on ∂Δ is a multiple of the fundamental cycle ∂Δ. For Δ = x :: y :: t'
  (x not among y :: t', d = |t'|) and a d-chain γ supported on the faces of Δ that is a cycle in the paired form
  (⟨δχ, γ⟩ = 0 for every (d − 1)-cochain χ),
      ⟨φ, γ⟩ = ⟨φ, ∂Δ⟩ · ⟨1_t, γ⟩   for every d-cochain φ   (t = y :: t'),                        (sphere_hom)
  i.e. γ = ⟨1_t, γ⟩ ∂Δ as chains paired with cochains. With lib/SphereFund (⟨1_t, ∂Δ⟩ = 1, ∂Δ is a cycle) this is
  H_d(S^d; R) = R · [∂Δ], the homology side of Poincaré duality in the top degree; the cochain identity
  φ = ⟨φ, ∂Δ⟩ 1_t + δ(cone_x φ) on the faces of Δ comes from lang/SphereTop.
    ev_ext_on, ind_self, ind_cons, ev_bdD, face_split, sphere_hom
  Lean 4 core plus lang/SphereLow and lib/SphereFund; proofs by hand (lib_ring), no axioms.
-/
import lang.SphereLow
import lib.SphereFund

namespace SphereHom

open DetChain SimpCob SphereTop LibSimpCap LibSphereFund

variable {R : Type} (K : CRing R)

/-- the pairing only sees the simplices of the chain. -/
theorem ev_ext_on (φ ψ : List Nat → R) : ∀ γ : Chn R, (∀ e, e ∈ γ → φ e.1 = ψ e.1) → ev K φ γ = ev K ψ γ
  | [], _ => rfl
  | e :: γ, h => by
    rw [ev_cons, ev_cons, h e (List.Mem.head _), ev_ext_on φ ψ γ (fun e' he' => h e' (List.Mem.tail _ he'))]

theorem ind_self (t : List Nat) : ind K t t = K.one := by
  show cond (lbeq t t) K.one K.zero = K.one
  rw [lbeq_refl]
  rfl

theorem ind_cons (x y : Nat) (s t' : List Nat) (hxy : Nat.beq x y = false) : ind K (y :: t') (x :: s) = K.zero := by
  show cond (Nat.beq x y && lbeq s t') K.one K.zero = K.zero
  rw [hxy]
  rfl

/-- ⟨φ, ∂Δ⟩ = (δφ)(Δ). -/
theorem ev_bdD (φ : List Nat → R) (d : Nat) (Δ : List Nat) : ev K φ (bdD K d Δ) = cob K (d + 1) φ Δ := by
  show ev K φ (bdc K (d + 1) [(Δ, K.one)]) = _
  rw [ev_bd]
  show K.add (K.mul K.one (cob K (d + 1) φ Δ)) K.zero = _
  lib_ring

/-- on every face of Δ: φ = (δφ)(Δ) · 1_t + δ(cone_x φ). -/
theorem face_split (x y : Nat) (t' : List Nat) (hx : memB x (y :: t') = false) (φ : List Nat → R) :
    ∀ i, φ (del (x :: y :: t') i) = K.add (K.mul (cob K (t'.length + 1) φ (x :: y :: t')) (ind K (y :: t') (del (x :: y :: t') i)))
      (cob K t'.length (cone K x φ) (del (x :: y :: t') i))
  | 0 => by
    show φ (y :: t') = K.add (K.mul (cob K (t'.length + 1) φ (x :: y :: t')) (ind K (y :: t') (y :: t')))
      (cob K t'.length (cone K x φ) (y :: t'))
    rw [ind_self, sphere_top K t'.length x (y :: t') hx φ]
    lib_ring
  | k + 1 => by
    show φ (x :: del (y :: t') k) = K.add (K.mul (cob K (t'.length + 1) φ (x :: y :: t')) (ind K (y :: t') (x :: del (y :: t') k)))
      (cob K t'.length (cone K x φ) (x :: del (y :: t') k))
    rw [ind_cons K x y _ t' (cond_false _ _ hx).2, sphere_rest K t'.length x (y :: t') hx φ k]
    lib_ring

/-- **a d-cycle on ∂Δ is ⟨1_t, γ⟩ times the fundamental cycle**: ⟨φ, γ⟩ = ⟨φ, ∂Δ⟩ ⟨1_t, γ⟩. -/
theorem sphere_hom (x y : Nat) (t' : List Nat) (hx : memB x (y :: t') = false) (γ : Chn R)
    (hsupp : ∀ e, e ∈ γ → Exists fun i => e.1 = del (x :: y :: t') i)
    (hcyc : ∀ χ : List Nat → R, ev K (cob K t'.length χ) γ = K.zero) (φ : List Nat → R) :
    ev K φ γ = K.mul (ev K φ (bdD K t'.length (x :: y :: t'))) (ev K (ind K (y :: t')) γ) := by
  rw [ev_bdD, ev_ext_on K φ (fun σ => K.add (K.mul (cob K (t'.length + 1) φ (x :: y :: t')) (ind K (y :: t') σ))
      (cob K t'.length (cone K x φ) σ)) γ (fun e he => by
        obtain ⟨i, ei⟩ := hsupp e he
        rw [ei]
        exact face_split K x y t' hx φ i),
    ev_add, ev_mul, hcyc (cone K x φ)]
  lib_ring

end SphereHom

#print axioms SphereHom.ev_ext_on
#print axioms SphereHom.ind_self
#print axioms SphereHom.ind_cons
#print axioms SphereHom.ev_bdD
#print axioms SphereHom.face_split
#print axioms SphereHom.sphere_hom
