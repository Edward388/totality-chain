/-
  lib/WittOps.lean — T46 shared library: operations on truncated Witt vectors in coordinates (agent1 LGL P2d).
  When q = p·1 is not a zero divisor, coordinates are fixed by ghost components (lib/WittUniq), so identities of
  ghost components give identities of coordinates.
    teich_mul_w     [a]·[b] = [ab]
    ghost_one, mul_one_w   the unit vector [1] has ghost components 1, and x·[1] = x
    vsh_add_w       V(x + y) = V x + V y
    frob_add_w, frob_mul_w   F(x + y) = F x + F y,  F(x·y) = F x · F y
    proj_formula_w  x · V y = V(F x · y)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.WittFV

namespace LibWittOps
open DetChain LibRing LibSum LibGhostInt LibWittVT

variable {R : Type} (K : CRing R) (k : Nat) (hq : ∀ a, K.mul (castN K (k + 2)) a = K.zero → a = K.zero)

local notation "w" => ghost K k

theorem pw_one : ∀ m, pw K K.one m = K.one
  | 0 => rfl
  | m + 1 => by show K.mul (pw K K.one m) K.one = K.one; rw [pw_one m]; lib_ring

include hq in
/-- **[a]·[b] = [ab]** in coordinates up to n. -/
theorem teich_mul_w (n : Nat) (a b : R) (A : Nat → R)
    (hA : ∀ m, m < n + 1 → w A m = K.mul (w (teich K a) m) (w (teich K b) m)) :
    ∀ m, m < n + 1 → A m = teich K (K.mul a b) m :=
  LibWittRingLaw.same_ghost K k hq n A (teich K (K.mul a b)) (fun m => w (teich K (K.mul a b)) m)
    (fun m hm => (hA m hm).trans (ghost_teich_mul K k a b m).symm) (fun _ _ => rfl)

theorem ghost_one (n : Nat) : w (teich K K.one) n = K.one := by
  rw [ghost_teich, pw_one]

include hq in
/-- **x·[1] = x.** -/
theorem mul_one_w (n : Nat) (x A : Nat → R) (hA : ∀ m, m < n + 1 → w A m = K.mul (w x m) (w (teich K K.one) m)) :
    ∀ m, m < n + 1 → A m = x m :=
  LibWittRingLaw.same_ghost K k hq n A x (fun m => w x m)
    (fun m hm => by rw [hA m hm, ghost_one]; lib_ring) (fun _ _ => rfl)

include hq in
/-- **V(x + y) = V x + V y**: A = x + y (up to n), B = V x + V y (up to n + 1). -/
theorem vsh_add_w (n : Nat) (x y A B : Nat → R) (hA : ∀ m, m < n + 1 → w A m = K.add (w x m) (w y m))
    (hB : ∀ m, m < n + 2 → w B m = K.add (w (vsh K x) m) (w (vsh K y) m)) :
    ∀ m, m < n + 2 → vsh K A m = B m :=
  LibWittRingLaw.same_ghost K k hq (n + 1) (vsh K A) B (fun m => K.add (w (vsh K x) m) (w (vsh K y) m))
    (fun m hm => match m, hm with
      | 0, _ => by rw [ghost_vsh0, ghost_vsh0, ghost_vsh0]; lib_ring
      | m + 1, hm => by
        rw [ghost_vsh, ghost_vsh, ghost_vsh, hA m (Nat.lt_of_succ_lt_succ hm)]; lib_ring)
    hB

include hq in
/-- **F(x + y) = F x + F y**: A = x + y (up to n + 1), F A, F x, F y with w_m(F z) = w_(m+1)(z), B = F x + F y. -/
theorem frob_add_w (n : Nat) (x y A FA Fx Fy B : Nat → R)
    (hA : ∀ m, m < n + 2 → w A m = K.add (w x m) (w y m))
    (hFA : ∀ m, m < n + 1 → w FA m = w A (m + 1)) (hFx : ∀ m, m < n + 1 → w Fx m = w x (m + 1))
    (hFy : ∀ m, m < n + 1 → w Fy m = w y (m + 1)) (hB : ∀ m, m < n + 1 → w B m = K.add (w Fx m) (w Fy m)) :
    ∀ m, m < n + 1 → FA m = B m :=
  LibWittRingLaw.same_ghost K k hq n FA B (fun m => K.add (w x (m + 1)) (w y (m + 1)))
    (fun m hm => (hFA m hm).trans (hA (m + 1) (Nat.succ_lt_succ hm)))
    (fun m hm => by rw [hB m hm, hFx m hm, hFy m hm])

include hq in
/-- **F(x·y) = F x · F y.** -/
theorem frob_mul_w (n : Nat) (x y A FA Fx Fy B : Nat → R)
    (hA : ∀ m, m < n + 2 → w A m = K.mul (w x m) (w y m))
    (hFA : ∀ m, m < n + 1 → w FA m = w A (m + 1)) (hFx : ∀ m, m < n + 1 → w Fx m = w x (m + 1))
    (hFy : ∀ m, m < n + 1 → w Fy m = w y (m + 1)) (hB : ∀ m, m < n + 1 → w B m = K.mul (w Fx m) (w Fy m)) :
    ∀ m, m < n + 1 → FA m = B m :=
  LibWittRingLaw.same_ghost K k hq n FA B (fun m => K.mul (w x (m + 1)) (w y (m + 1)))
    (fun m hm => (hFA m hm).trans (hA (m + 1) (Nat.succ_lt_succ hm)))
    (fun m hm => by rw [hB m hm, hFx m hm, hFy m hm])

include hq in
/-- **Projection formula x · V y = V(F x · y)**: A = x · V y (up to n + 1), Fx with w_m(Fx) = w_(m+1)(x) and
    C = F x · y (up to n); then A = V C up to n + 1. -/
theorem proj_formula_w (n : Nat) (x y A Fx C : Nat → R)
    (hA : ∀ m, m < n + 2 → w A m = K.mul (w x m) (w (vsh K y) m))
    (hFx : ∀ m, m < n + 1 → w Fx m = w x (m + 1)) (hC : ∀ m, m < n + 1 → w C m = K.mul (w Fx m) (w y m)) :
    ∀ m, m < n + 2 → A m = vsh K C m :=
  LibWittRingLaw.same_ghost K k hq (n + 1) A (vsh K C) (fun m => w (vsh K C) m)
    (fun m hm => match m, hm with
      | 0, hm => by rw [hA 0 hm, ghost_vsh0, ghost_vsh0]; lib_ring
      | m + 1, hm => by
        have hm' := Nat.lt_of_succ_lt_succ hm
        rw [hA (m + 1) hm, ghost_vsh, ghost_vsh, hC m hm', hFx m hm']; lib_ring)
    (fun _ _ => rfl)

end LibWittOps

#print axioms LibWittOps.pw_one
#print axioms LibWittOps.teich_mul_w
#print axioms LibWittOps.ghost_one
#print axioms LibWittOps.mul_one_w
#print axioms LibWittOps.vsh_add_w
#print axioms LibWittOps.frob_add_w
#print axioms LibWittOps.frob_mul_w
#print axioms LibWittOps.proj_formula_w
