/-
  lib/CvAlg.lean — T46 shared library, cycle 733 (G628): algebra of the convolution cv (basis of the truncated polynomial ring).

    dl c         (c, 0, 0, …)
    cv_dl_r      f ∗ (c,0,…) = c·f
    cv_comm      f ∗ g = g ∗ f
    cv_smul_l    (c·f) ∗ g = c·(f ∗ g)
    cv_assoc     (f ∗ g) ∗ h = f ∗ (g ∗ h)
  (LibNewton.cv: cv f g k = Σ_{i ≤ k} f i · g (k − i), a subtraction-free recursion.)
  Lean 4 core only, no axioms.
-/
import lib.E2KronCor
import lib.Newton

namespace LibCvAlg
open DetChain LibRing LibNewton

variable {R : Type} (K : CRing R)

def dl (c : R) : Nat → R
  | 0 => c
  | _ + 1 => K.zero

theorem cv_dl_r (c : R) : ∀ (k : Nat) (f : Nat → R), cv K f (dl K c) k = K.mul (f k) c
  | 0, f => rfl
  | k + 1, f => by
    show K.add (K.mul (f 0) K.zero) (cv K (fun i => f (i + 1)) (dl K c) k) = _
    rw [cv_dl_r c k (fun i => f (i + 1))]; generalize f 0 = a; generalize f (k + 1) = b; lib_ring

theorem split_g (g : Nat → R) (j : Nat) : g j = K.add (dl K (g 0) j) (sh K (fun i => g (i + 1)) j) := by
  cases j with
  | zero => show g 0 = K.add (g 0) K.zero; generalize g 0 = a; lib_ring
  | succ j => show g (j + 1) = K.add K.zero (g (j + 1)); generalize g (j + 1) = a; lib_ring

/-- **Commutativity.** -/
theorem cv_comm : ∀ (k : Nat) (f g : Nat → R), cv K f g k = cv K g f k
  | 0, f, g => by show K.mul (f 0) (g 0) = K.mul (g 0) (f 0); lib_ring
  | k + 1, f, g => by
    rw [cv_ext K (k + 1) f f g (fun j => K.add (dl K (g 0) j) (sh K (fun i => g (i + 1)) j)) (fun _ => rfl) (split_g K g),
      cv_add_r, cv_dl_r, cv_sh_r, cv_comm k f (fun i => g (i + 1))]
    show _ = K.add (K.mul (g 0) (f (k + 1))) (cv K (fun i => g (i + 1)) f k)
    generalize cv K (fun i => g (i + 1)) f k = x; generalize f (k + 1) = a; generalize g 0 = b; lib_ring

theorem cv_smul_l (c : R) (k : Nat) (f g : Nat → R) : cv K (fun i => K.mul c (f i)) g k = K.mul c (cv K f g k) := by
  rw [cv_comm, cv_smul_r, cv_comm]

/-- **Associativity.** -/
theorem cv_assoc : ∀ (k : Nat) (f g h : Nat → R),
    cv K (fun i => cv K f g i) h k = cv K f (fun i => cv K g h i) k
  | 0, f, g, h => by show K.mul (K.mul (f 0) (g 0)) (h 0) = K.mul (f 0) (K.mul (g 0) (h 0)); lib_ring
  | k + 1, f, g, h => by
    show K.add (K.mul (K.mul (f 0) (g 0)) (h (k + 1))) (cv K (fun i => cv K f g (i + 1)) h k)
      = K.add (K.mul (f 0) (K.add (K.mul (g 0) (h (k + 1))) (cv K (fun i => g (i + 1)) h k))) (cv K (fun i => f (i + 1)) (fun i => cv K g h i) k)
    have e : ∀ i, cv K f g (i + 1) = K.add (K.mul (f 0) (g (i + 1))) (cv K (fun i => f (i + 1)) g i) := fun i => rfl
    rw [cv_ext K k _ (fun i => K.add (K.mul (f 0) (g (i + 1))) (cv K (fun i => f (i + 1)) g i)) h h e (fun _ => rfl),
      cv_add_l, cv_smul_l, cv_assoc k (fun i => f (i + 1)) g h]
    generalize cv K (fun i => f (i + 1)) (fun i => cv K g h i) k = x
    generalize cv K (fun i => g (i + 1)) h k = y
    generalize f 0 = a; generalize g 0 = b; generalize h (k + 1) = c; lib_ring

end LibCvAlg

#print axioms LibCvAlg.cv_comm
#print axioms LibCvAlg.cv_assoc

#print axioms LibCvAlg.cv_dl_r
#print axioms LibCvAlg.split_g
#print axioms LibCvAlg.cv_smul_l
