/-
  lang/PDHom — SC_MAP step S4d (Poincaré duality by Mayer–Vietoris induction): the cap product with a fundamental
  cycle as a map of the pointwise five-lemma framework (lang/FiveLemF). The homology side is read through the
  pairing with cochains: dualH r has as elements the functionals F on (r+2)-cochains, as cycles those killing every
  coboundary δθ, and as boundaries those vanishing on every cocycle (a chain β gives F = ⟨−, β⟩; it is a cycle iff
  ⟨δθ, β⟩ = ⟨θ, ∂β⟩ = 0, a boundary ∂b gives ⟨ψ, ∂b⟩ = ⟨δψ, b⟩ = 0 on cocycles). For a face-closed complex X and a
  cycle γ supported in X,
      capH :  coc X (p+1) → dualH r,     φ ↦ (ψ ↦ ⟨ψ, γ ∩_(p+1) φ⟩)
  is additive (cap_add, cap_neg), sends cocycles on X to cycles (mz_cap: lib/SimpCap.cap_bd, the term with δφ
  vanishing because γ only sees φ on X, lang/MVCap.cap_restr) and coboundaries on X to boundaries (mb_cap:
  lib/CapCohom.cap_cobd). These are the duality maps of the Mayer–Vietoris ladder of lang/MVRow.
    dualH, ev_cap_zero, cap_add, cap_neg, mz_cap, mb_cap, capH
  Lean 4 core plus lang/MVRow, lang/MVCap and lib/CapCohom; proofs by hand (lib_ring), no axioms.
-/
import lang.MVRow
import lang.MVCap
import lib.CapCohom
import lib.RingTac

namespace PDHom

open DetChain LibRing LibSum SimpCup SimpCob MVGlue LibSimpCap MVCap FiveLemF

section
variable {R : Type} (K : CRing R)

/-- functionals on (r+2)-cochains: cycles kill coboundaries, boundaries kill cocycles. -/
def dualH (r : Nat) : SQ K (List Nat → R) where
  Z := fun F => ∀ θ : List Nat → R, F (cob K (r + 1) θ) = K.zero
  Bd := fun F => ∀ ψ : List Nat → R, (∀ σ, cob K (r + 1 + 1) ψ σ = K.zero) → F ψ = K.zero
  zadd := fun a b ha hb θ => by
    show K.add (a (cob K (r + 1) θ)) (b (cob K (r + 1) θ)) = K.zero
    rw [ha θ, hb θ]
    lib_ring
  zneg := fun a ha θ => by
    show K.neg (a (cob K (r + 1) θ)) = K.zero
    rw [ha θ]
    lib_ring
  badd := fun a b ha hb ψ hψ => by
    show K.add (a ψ) (b ψ) = K.zero
    rw [ha ψ hψ, hb ψ hψ]
    lib_ring
  bneg := fun a ha ψ hψ => by
    show K.neg (a ψ) = K.zero
    rw [ha ψ hψ]
    lib_ring
  bext := fun a b h ha ψ hψ => by
    rw [← h ψ]
    exact ha ψ hψ

/-- the cap product with the zero cochain pairs to zero. -/
theorem ev_cap_zero (p : Nat) (ψ : List Nat → R) (γ : Chn R) : ev K ψ (capc K p (fun _ => K.zero) γ) = K.zero := by
  rw [ev_cap]
  exact LibCapCohom.ev_zero_of K _ (fun σ => by
    show K.mul K.zero (ψ (σ.drop p)) = K.zero
    lib_ring) γ

theorem cap_add (p : Nat) (φ φ' ψ : List Nat → R) (γ : Chn R) :
    ev K ψ (capc K p (fun d => K.add (φ d) (φ' d)) γ) = K.add (ev K ψ (capc K p φ γ)) (ev K ψ (capc K p φ' γ)) := by
  rw [ev_cap, ev_cap, ev_cap, ← ev_add]
  exact ev_ext K (φ := cup K p (fun d => K.add (φ d) (φ' d)) ψ)
    (ψ := fun σ => K.add (cup K p φ ψ σ) (cup K p φ' ψ σ)) (fun σ => by
      show K.mul (K.add (φ (σ.take (p + 1))) (φ' (σ.take (p + 1)))) (ψ (σ.drop p))
        = K.add (K.mul (φ (σ.take (p + 1))) (ψ (σ.drop p))) (K.mul (φ' (σ.take (p + 1))) (ψ (σ.drop p)))
      lib_ring) γ

theorem cap_neg (p : Nat) (φ ψ : List Nat → R) (γ : Chn R) :
    ev K ψ (capc K p (fun d => K.neg (φ d)) γ) = K.neg (ev K ψ (capc K p φ γ)) := by
  rw [ev_cap, ev_cap]
  rw [ev_ext K (φ := cup K p (fun d => K.neg (φ d)) ψ) (ψ := fun σ => K.mul (K.neg K.one) (cup K p φ ψ σ)) (fun σ => by
      show K.mul (K.neg (φ (σ.take (p + 1)))) (ψ (σ.drop p))
        = K.mul (K.neg K.one) (K.mul (φ (σ.take (p + 1))) (ψ (σ.drop p)))
      lib_ring) γ, ev_mul]
  lib_ring

/-- **cocycles go to cycles**: for a cocycle φ on X, ⟨δθ, γ ∩ φ⟩ = 0. -/
theorem mz_cap (X : List Nat → Bool) (hX : Closed X) (p r : Nat) (γ : Chn R) (hS : SuppIn X γ)
    (hγ : ∀ χ : List Nat → R, ev K χ (bdc K (p + 1 + (r + 1)) γ) = K.zero) (φ : List Nat → R)
    (hφ : CocOn K X (p + 1 + 1) φ) (θ : List Nat → R) :
    ev K (cob K (r + 1) θ) (capc K (p + 1) φ γ) = K.zero := by
  rw [← ev_bd]
  have h := cap_bd K (p + 1) r φ θ γ
  have h1 : ev K θ (capc K (p + 1) φ (bdc K (p + 1 + 1 + r) γ)) = K.zero := by
    rw [ev_cap, show p + 1 + 1 + r = p + 1 + (r + 1) from Nat.succ_add (p + 1) r]
    exact hγ _
  have h2 : ev K θ (capc K (p + 1 + 1) (cob K (p + 1 + 1) φ) γ) = K.zero := by
    rw [cap_restr K X hX (p + 1 + 1) (cob K (p + 1 + 1) φ) (fun _ => K.zero) (fun σ hσ => hφ σ hσ) γ hS]
    exact ev_cap_zero K _ θ γ
  rw [h1, h2] at h
  rw [LibCapCohom.cancel_sg K h]
  unfold sub
  lib_ring

/-- **coboundaries go to boundaries**: for φ = δθ on X, ⟨ψ, γ ∩ φ⟩ = 0 on every cocycle ψ. -/
theorem mb_cap (X : List Nat → Bool) (hX : Closed X) (p r : Nat) (γ : Chn R) (hS : SuppIn X γ)
    (hγ : ∀ χ : List Nat → R, ev K χ (bdc K (p + 1 + (r + 1)) γ) = K.zero) (φ θ : List Nat → R)
    (hθ : ∀ τ, X τ = true → φ τ = cob K (p + 1) θ τ) (ψ : List Nat → R)
    (hψ : ∀ σ, cob K (r + 1 + 1) ψ σ = K.zero) :
    ev K ψ (capc K (p + 1) φ γ) = K.zero := by
  rw [cap_restr K X hX (p + 1) φ (cob K (p + 1) θ) hθ γ hS, LibCapCohom.cap_cobd K p (r + 1) θ γ hγ ψ,
    LibCapCohom.ev_zero_of K _ hψ]
  lib_ring

/-- **the cap product with a fundamental cycle as a map of the five-lemma framework.** -/
def capH (X : List Nat → Bool) (hX : Closed X) (p r : Nat) (γ : Chn R) (hS : SuppIn X γ)
    (hγ : ∀ χ : List Nat → R, ev K χ (bdc K (p + 1 + (r + 1)) γ) = K.zero) :
    Hom (MVRow.coc K X (p + 1)) (dualH K r) where
  f := fun φ ψ => ev K ψ (capc K (p + 1) φ γ)
  add := fun a b ψ => cap_add K (p + 1) a b ψ γ
  neg := fun a ψ => cap_neg K (p + 1) a ψ γ
  mz := fun φ hφ θ => mz_cap K X hX p r γ hS hγ φ hφ θ
  mb := fun φ hφ ψ hψ => by
    obtain ⟨θ, hθ⟩ := hφ
    exact mb_cap K X hX p r γ hS hγ φ θ hθ ψ hψ

end

end PDHom

#print axioms PDHom.dualH
#print axioms PDHom.ev_cap_zero
#print axioms PDHom.cap_add
#print axioms PDHom.cap_neg
#print axioms PDHom.mz_cap
#print axioms PDHom.mb_cap
#print axioms PDHom.capH
