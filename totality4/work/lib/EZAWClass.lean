/-
  lib/EZAWClass.lean — T46 shared library: on cocycles, (EZ ∘ AW)^* θ and θ differ by a coboundary
  (agent1 SC S4e, Künneth).
    hs_zero          Hs n 0 = 0
    ezaw_class       global cocycle: (EZ ∘ AW)^* θ (σ) − θ (σ) = δ(Hs (n−1) θ)(σ)
    ezaw_class_car   the same when δθ only vanishes on the grid paths of σ (θ a cocycle of the product)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.GridCarrier

namespace LibEZAWClass
open DetChain LibRing LibSum SimpCup SimpCob LibEZAWCob LibAcycHtpy LibEZAWHtpy LibGridCarrier

variable {R : Type} (K : CRing R)

theorem hs_zero (Ts : Nat → (List Nat → R) → List Nat → R) (vtx : List Nat → Nat)
    (hext : ∀ n (f g : List Nat → R), (∀ τ, f τ = g τ) → ∀ σ, Ts n f σ = Ts n g σ)
    (hsub : ∀ n (f g : List Nat → R) σ, Ts n (fun τ => sub K (f τ) (g τ)) σ = sub K (Ts n f σ) (Ts n g σ))
    (n : Nat) (σ : List Nat) : Hs K Ts vtx n (fun _ => K.zero) σ = K.zero := by
  have e1 := hs_sub K Ts vtx hsub n (fun _ => K.zero) (fun _ => K.zero) σ
  have e2 := hs_ext K Ts vtx hext n (fun τ => sub K ((fun _ => K.zero) τ) ((fun _ => K.zero) τ)) (fun _ => K.zero)
    (fun _ => by show K.add K.zero (K.neg K.zero) = K.zero; lib_ring) σ
  rw [e2] at e1
  have e3 : sub K (Hs K Ts vtx n (fun _ => K.zero) σ) (Hs K Ts vtx n (fun _ => K.zero) σ) = K.zero := by
    show K.add _ (K.neg _) = K.zero; lib_ring
  exact e1.trans e3

variable (pr : Nat → Nat → Nat) (p1 p2 : Nat → Nat)

/-- **a cocycle and its (EZ ∘ AW)^* image are cohomologous.** -/
theorem ezaw_class (vtx : List Nat → Nat) (hpr : ∀ v, pr (p1 v) (p2 v) = v) (n : Nat) (θ : List Nat → R)
    (hθ : ∀ τ, cob K (n + 1) θ τ = K.zero) (σ : List Nat) (hσ : σ.length = n + 1) :
    sub K (ezawP K pr p1 p2 n θ σ) (θ σ) = Lo K (ezawP K pr p1 p2) vtx n θ σ := by
  rw [ezaw_htpy K pr p1 p2 vtx hpr n θ σ hσ]
  rw [hs_ext K (ezawP K pr p1 p2) vtx (ezaw_ext K pr p1 p2) n _ (fun _ => K.zero) hθ σ,
    hs_zero K (ezawP K pr p1 p2) vtx (ezaw_ext K pr p1 p2) (ezaw_sub K pr p1 p2) n σ]
  show K.add K.zero _ = _; lib_ring

/-- **the same for a cocycle of the product**: δθ only has to vanish on the grid paths of σ. -/
theorem ezaw_class_car (hpr : ∀ v, pr (p1 v) (p2 v) = v) (n : Nat) (θ : List Nat → R)
    (σ : List Nat) (hσ : σ.length = n + 1) (hθ : ∀ τ, Car pr p1 p2 σ τ → cob K (n + 1) θ τ = K.zero) :
    sub K (ezawP K pr p1 p2 n θ σ) (θ σ) = Lo K (ezawP K pr p1 p2) (gv pr p1 p2) n θ σ := by
  rw [ezaw_htpy K pr p1 p2 (gv pr p1 p2) hpr n θ σ hσ]
  rw [grid_carrier pr K p1 p2 hpr n _ (fun _ => K.zero) σ hσ hθ,
    hs_zero K (ezawP K pr p1 p2) (gv pr p1 p2) (ezaw_ext K pr p1 p2) (ezaw_sub K pr p1 p2) n σ]
  show K.add K.zero _ = _; lib_ring

end LibEZAWClass

#print axioms LibEZAWClass.hs_zero
#print axioms LibEZAWClass.ezaw_class
#print axioms LibEZAWClass.ezaw_class_car
