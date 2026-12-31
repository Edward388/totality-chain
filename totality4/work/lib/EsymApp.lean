/-
  lib/EsymApp.lean — T46 shared library: elementary symmetric sums of a concatenation (Vandermonde-type convolution).

    cv_smul_l    cv (c·f) g = c·cv f g
    cv_sh_l'     cv (sh f) g k = sh (cv f g) k     (all k)
    esym_app     e_k(l₁ ++ l₂) = Σ_{i ≤ k} e_i(l₁) e_{k−i}(l₂)   (= LibNewton.cv)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Newton

namespace LibEsymApp
open DetChain LibRing LibNewton

variable {R : Type} (K : CRing R)

theorem cv_smul_l : ∀ (k : Nat) (c : R) (f g : Nat → R), cv K (fun i => K.mul c (f i)) g k = K.mul c (cv K f g k)
  | 0, c, f, g => by show K.mul (K.mul c (f 0)) (g 0) = K.mul c (K.mul (f 0) (g 0)); lib_ring
  | k + 1, c, f, g => by
    show K.add (K.mul (K.mul c (f 0)) (g (k + 1))) (cv K (fun i => K.mul c (f (i + 1))) g k)
      = K.mul c (K.add (K.mul (f 0) (g (k + 1))) (cv K (fun i => f (i + 1)) g k))
    rw [cv_smul_l k c (fun i => f (i + 1)) g]; lib_ring

theorem cv_sh_l' (f g : Nat → R) : ∀ k, cv K (sh K f) g k = sh K (cv K f g) k
  | 0 => cv_sh_l0 K f g
  | k + 1 => cv_sh_l K f g k

theorem esym_nil_cv (g : Nat → R) : ∀ k, cv K (esym K []) g k = g k
  | 0 => by show K.mul K.one (g 0) = g 0; lib_ring
  | k + 1 => by
    show K.add (K.mul K.one (g (k + 1))) (cv K (fun i => esym K [] (i + 1)) g k) = g (k + 1)
    rw [cv_ext K k (fun i => esym K [] (i + 1)) (fun _ => K.zero) g g (fun _ => rfl) (fun _ => rfl), cv_zero_l]; lib_ring

/-- **e_k(l₁ ++ l₂) = Σ_{i ≤ k} e_i(l₁) e_{k−i}(l₂).** -/
theorem esym_app (l2 : List R) : ∀ (l1 : List R) (k : Nat), esym K (l1 ++ l2) k = cv K (esym K l1) (esym K l2) k
  | [], k => (esym_nil_cv K (esym K l2) k).symm
  | a :: l1, k => by
    show esym K (a :: (l1 ++ l2)) k = _
    rw [esym_cons, esym_app l2 l1 k]
    rw [cv_ext K k (esym K (a :: l1)) (fun i => K.add (esym K l1 i) (K.mul a (sh K (esym K l1) i))) _ _ (fun i => esym_cons K a l1 i) (fun _ => rfl),
      cv_add_l, cv_smul_l, cv_sh_l']
    have : ∀ j, sh K (esym K (l1 ++ l2)) j = sh K (cv K (esym K l1) (esym K l2)) j := fun j => by
      cases j with
      | zero => rfl
      | succ j => exact esym_app l2 l1 j
    rw [this]

end LibEsymApp

#print axioms LibEsymApp.esym_app

#print axioms LibEsymApp.cv_smul_l
#print axioms LibEsymApp.cv_sh_l'
#print axioms LibEsymApp.esym_nil_cv
