/-
  ym/VTel — T45, G56e-4b5f (a), large L: telescoping and the one-signed alternating bound used for the Boole remainder.
      tel        Σ_{j<n} (g(j+1) − g j) = g n − g 0
      alt_one    0 ≤ d j for all j  ⇒  |Alt_n(d)| ≤ Σ_{j<n} d j
      alt_mono   g nondecreasing  ⇒  |Alt_n(Δg)| ≤ g n − g 0
  Lean 4 core only, no axioms.
-/
import ym.R2aBoole
import ym.R2aAbs
import ym.N0Close
import ym.B2Box

namespace VTel

open YMChain LinkIntegral SU2Char QBinom

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem tel (g : Nat → R) : ∀ n, sumN K (BooleAlt.dlt K g) n = K.add (g n) (K.neg (g 0))
  | 0 => by show K.zero = K.add (g 0) (K.neg (g 0)); lib_ring
  | n + 1 => by
    show K.add (sumN K (BooleAlt.dlt K g) n) (K.add (g (n + 1)) (K.neg (g n))) = _
    rw [tel g n]
    generalize g 0 = a; generalize g n = b; generalize g (n + 1) = c
    lib_ring

theorem alt_one (d : Nat → R) (h : ∀ j, O.le K.zero (d j)) (n : Nat) :
    O.le (K.neg (sumN K d n)) (BooleAlt.alt K d n) ∧ O.le (BooleAlt.alt K d n) (sumN K d n) :=
  R2aBoole.alt_abs K O d d (fun i => ⟨O.le_trans _ _ _ (R2aAbs.negle K O _ _ (h i))
    (O.le_trans _ _ _ (N0Close.le_eq K O _ K.zero (by lib_ring)) (h i)), O.le_refl _⟩) n

theorem alt_mono (g : Nat → R) (h : ∀ j, O.le (g j) (g (j + 1))) (n : Nat) :
    O.le (K.neg (K.add (g n) (K.neg (g 0)))) (BooleAlt.alt K (BooleAlt.dlt K g) n) ∧
      O.le (BooleAlt.alt K (BooleAlt.dlt K g) n) (K.add (g n) (K.neg (g 0))) := by
  rw [← tel K g n]
  exact alt_one K O _ (fun j => B2Box.sub_nn K O _ _ (h j)) n

end VTel

#print axioms VTel.tel
#print axioms VTel.alt_one
#print axioms VTel.alt_mono
