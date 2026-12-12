/-
  ns/InterpGrid.lean — T37 cycle 1724 (goal G850c): from the grid Hölder bound of the scheme
  (GlobalHolder: |a_{k+j} − a_k|² ≤ j·G for all k, j) to the continuous-time interpolant
  u(k + θ) = a_k + θ(a_{k+1} − a_k): for θ + e = 1, θ' + e' = 1 (all ≥ 0) and every k, j,
      |u(k + 1 + j + θ') − u(k + θ)|² ≤ 3(e·G + j·G + θ'·G) = 3·|s' − s|·G,
  and inside one step |u(k + θ) − a_k|² ≤ θ·G. Over any cone; Lean 4 core, hand proofs, no axioms.
-/
import ns.InterpCross

namespace InterpGrid
open DetChain NSChain LibRing InterpStep InterpCross

section Gen
variable {R : Type} (K : CRing R) (P : Cone K)

/-- j · x as a repeated sum. -/
def nm : Nat → R → R
  | 0, _ => K.zero
  | j + 1, x => K.add x (nm j x)

/-- The interpolant at k + θ. -/
def interp (a : Nat → R) (k : Nat) (θ : R) : R := K.add (a k) (K.mul θ (sub K (a (k + 1)) (a k)))

theorem nm_one (x : R) : nm K 1 x = x := by
  show K.add x K.zero = x
  lib_ring

theorem grid_interp (a : Nat → R) (G : R)
    (hH : ∀ k j, Le K P (K.mul (sub K (a (k + j)) (a k)) (sub K (a (k + j)) (a k))) (nm K j G))
    (k j : Nat) (θ e θ' e' : R) (hθ : P.nn θ) (he : P.nn e) (hθe : K.add θ e = K.one)
    (hθ' : P.nn θ') (he' : P.nn e') (hθe' : K.add θ' e' = K.one) :
    Le K P (K.mul (sub K (interp K a (k + 1 + j) θ') (interp K a k θ)) (sub K (interp K a (k + 1 + j) θ') (interp K a k θ)))
      (K.mul (three K) (K.add (K.mul e G) (K.add (nm K j G) (K.mul θ' G)))) := by
  have ha := hH k 1
  rw [nm_one] at ha
  have hb := hH (k + 1 + j) 1
  rw [nm_one] at hb
  exact cross_step K P (a k) (a (k + 1)) (a (k + 1 + j)) (a (k + 1 + j + 1)) θ e θ' e' G (nm K j G)
    hθ he hθe hθ' he' hθe' ha hb (hH (k + 1) j)

theorem step_interp (a : Nat → R) (G : R)
    (hH : ∀ k j, Le K P (K.mul (sub K (a (k + j)) (a k)) (sub K (a (k + j)) (a k))) (nm K j G))
    (k : Nat) (θ e : R) (hθ : P.nn θ) (he : P.nn e) (hθe : K.add θ e = K.one) :
    Le K P (K.mul (sub K (interp K a k θ) (a k)) (sub K (interp K a k θ) (a k))) (K.mul θ G) := by
  have ha := hH k 1
  rw [nm_one] at ha
  have e1 : sub K (interp K a k θ) (a k) = K.mul θ (sub K (a (k + 1)) (a k)) := by
    unfold interp; lib_ring
  rw [e1]
  exact interp_step K P θ _ G hθ ⟨e, he, hθe⟩ ha

end Gen
end InterpGrid

#print axioms InterpGrid.nm_one
#print axioms InterpGrid.grid_interp
#print axioms InterpGrid.step_interp
