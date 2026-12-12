/-
  lib/WittRingLaw.lean — T46 shared library: ring laws of truncated Witt vectors from the ghost map (agent1 LGL
  P2d: W(R) as a ring). When q = p·1 is not a zero divisor, coordinates are determined by their ghost components
  (lib/WittUniq), so each ring law holds for coordinates as soon as both sides have the ghost components the law
  predicts. Here A, B, C, … are coordinate vectors whose ghost components up to n are given (e.g. A = x + y means
  w_m(A) = w_m(x) + w_m(y)).
    same_ghost              two coordinate vectors with equal ghost components up to n agree up to n
    add_comm_w, mul_comm_w  x + y = y + x, x·y = y·x
    add_assoc_w, mul_assoc_w, distrib_w
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.WittUniq

namespace LibWittRingLaw
open DetChain LibRing LibSum LibGhostInt LibWittUniq

variable {R : Type} (K : CRing R) (k : Nat) (hq : ∀ a, K.mul (castN K (k + 2)) a = K.zero → a = K.zero)

local notation "w" => ghost K k

include hq in
theorem same_ghost (n : Nat) (S S' : Nat → R) (g : Nat → R) (h1 : ∀ m, m < n + 1 → w S m = g m)
    (h2 : ∀ m, m < n + 1 → w S' m = g m) : ∀ m, m < n + 1 → S m = S' m :=
  witt_uniq K k hq S S' n (fun m hm => (h1 m hm).trans (h2 m hm).symm)

include hq in
theorem add_comm_w (n : Nat) (x y A B : Nat → R) (hA : ∀ m, m < n + 1 → w A m = K.add (w x m) (w y m))
    (hB : ∀ m, m < n + 1 → w B m = K.add (w y m) (w x m)) : ∀ m, m < n + 1 → A m = B m :=
  same_ghost K k hq n A B _ hA (fun m hm => (hB m hm).trans (by lib_ring))

include hq in
theorem mul_comm_w (n : Nat) (x y A B : Nat → R) (hA : ∀ m, m < n + 1 → w A m = K.mul (w x m) (w y m))
    (hB : ∀ m, m < n + 1 → w B m = K.mul (w y m) (w x m)) : ∀ m, m < n + 1 → A m = B m :=
  same_ghost K k hq n A B _ hA (fun m hm => (hB m hm).trans (by lib_ring))

include hq in
/-- (x + y) + z = x + (y + z): A = x + y, B = A + z, C = y + z, D = x + C. -/
theorem add_assoc_w (n : Nat) (x y z A B C D : Nat → R)
    (hA : ∀ m, m < n + 1 → w A m = K.add (w x m) (w y m)) (hB : ∀ m, m < n + 1 → w B m = K.add (w A m) (w z m))
    (hC : ∀ m, m < n + 1 → w C m = K.add (w y m) (w z m)) (hD : ∀ m, m < n + 1 → w D m = K.add (w x m) (w C m)) :
    ∀ m, m < n + 1 → B m = D m :=
  same_ghost K k hq n B D (fun m => K.add (K.add (w x m) (w y m)) (w z m))
    (fun m hm => by rw [hB m hm, hA m hm])
    (fun m hm => by rw [hD m hm, hC m hm]; lib_ring)

include hq in
theorem mul_assoc_w (n : Nat) (x y z A B C D : Nat → R)
    (hA : ∀ m, m < n + 1 → w A m = K.mul (w x m) (w y m)) (hB : ∀ m, m < n + 1 → w B m = K.mul (w A m) (w z m))
    (hC : ∀ m, m < n + 1 → w C m = K.mul (w y m) (w z m)) (hD : ∀ m, m < n + 1 → w D m = K.mul (w x m) (w C m)) :
    ∀ m, m < n + 1 → B m = D m :=
  same_ghost K k hq n B D (fun m => K.mul (K.mul (w x m) (w y m)) (w z m))
    (fun m hm => by rw [hB m hm, hA m hm])
    (fun m hm => by rw [hD m hm, hC m hm]; lib_ring)

include hq in
/-- x·(y + z) = x·y + x·z: A = y + z, B = x·A, C = x·y, D = x·z, E = C + D. -/
theorem distrib_w (n : Nat) (x y z A B C D E : Nat → R)
    (hA : ∀ m, m < n + 1 → w A m = K.add (w y m) (w z m)) (hB : ∀ m, m < n + 1 → w B m = K.mul (w x m) (w A m))
    (hC : ∀ m, m < n + 1 → w C m = K.mul (w x m) (w y m)) (hD : ∀ m, m < n + 1 → w D m = K.mul (w x m) (w z m))
    (hE : ∀ m, m < n + 1 → w E m = K.add (w C m) (w D m)) : ∀ m, m < n + 1 → B m = E m :=
  same_ghost K k hq n B E (fun m => K.mul (w x m) (K.add (w y m) (w z m)))
    (fun m hm => by rw [hB m hm, hA m hm])
    (fun m hm => by rw [hE m hm, hC m hm, hD m hm]; lib_ring)

end LibWittRingLaw

#print axioms LibWittRingLaw.same_ghost
#print axioms LibWittRingLaw.add_comm_w
#print axioms LibWittRingLaw.mul_comm_w
#print axioms LibWittRingLaw.add_assoc_w
#print axioms LibWittRingLaw.mul_assoc_w
#print axioms LibWittRingLaw.distrib_w
