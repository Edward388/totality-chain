/-
  lib/WittOps2.lean — T46 shared library: further identities of truncated Witt vectors (agent1 LGL P2d).
    ghost_decomp, decomp_w   x = [x_0] + V(x_1, x_2, …)  (exact on ghost components, so in coordinates)
    ghost_frob_teich, frob_teich_w   F[a] = [a^p]
    vf_w            V(F x) = x · V[1]
    vv_mul_w        V x · V y = V(C) with w(C) = q w(x) w(y)
    ghost_vshN, ghost_vshN_low   w_(n+r)(V^r x) = q^r w_n(x),  w_m(V^r x) = 0 for m < r
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.WittOps

namespace LibWittOps2
open DetChain LibRing LibSum LibBinom LibGhostInt LibWittVT LibWittOps

variable {R : Type} (K : CRing R) (k : Nat) (hq : ∀ a, K.mul (castN K (k + 2)) a = K.zero → a = K.zero)

local notation "w" => ghost K k

/-- **Teichmüller decomposition on ghost components: w_m(x) = w_m([x_0]) + w_m(V(x_1, x_2, …)).** -/
theorem ghost_decomp (x : Nat → R) (m : Nat) :
    w x m = K.add (w (teich K (x 0)) m) (w (vsh K (fun i => x (i + 1))) m) := by
  rw [ghost_teich]
  unfold ghost
  rw [show m + 1 = 1 + m by lib_nat, sum_rng_add, sum_rng_add, sum_rng_one, sum_rng_one]
  have h0 : K.mul (pw K (castN K (k + 2)) 0) (pw K (vsh K (fun i => x (i + 1)) 0) (Nat.pow (k + 2) (m - 0))) = K.zero := by
    show K.mul K.one (pw K K.zero (Nat.pow (k + 2) m)) = K.zero
    rw [pw_zero_pos K _ (pow_pos' k m)]; lib_ring
  rw [h0]
  have body : ∀ j, j < m → K.mul (pw K (castN K (k + 2)) (1 + j)) (pw K (vsh K (fun i => x (i + 1)) (1 + j)) (Nat.pow (k + 2) (m - (1 + j))))
      = K.mul (pw K (castN K (k + 2)) (1 + j)) (pw K (x (1 + j)) (Nat.pow (k + 2) (m - (1 + j)))) := by
    intro j _
    rw [show 1 + j = j + 1 by lib_nat]
    rfl
  rw [sum_rng_ext K _ _ m body]
  show K.add (K.mul K.one (pw K (x 0) (Nat.pow (k + 2) m))) _ = K.add (pw K (x 0) (Nat.pow (k + 2) m)) (K.add K.zero _)
  lib_ring

include hq in
/-- **x = [x_0] + V(x_1, x_2, …)** in coordinates: A with ghost components w([x_0]) + w(V(sx)) equals x. -/
theorem decomp_w (n : Nat) (x A : Nat → R)
    (hA : ∀ m, m < n + 1 → w A m = K.add (w (teich K (x 0)) m) (w (vsh K (fun i => x (i + 1))) m)) :
    ∀ m, m < n + 1 → A m = x m :=
  LibWittRingLaw.same_ghost K k hq n A x (fun m => w x m)
    (fun m hm => (hA m hm).trans (ghost_decomp K k x m).symm) (fun _ _ => rfl)

theorem ghost_frob_teich (a : R) (m : Nat) : w (teich K a) (m + 1) = w (teich K (pw K a (k + 2))) m := by
  rw [ghost_teich, ghost_teich, ← LibEuler.pw_mul_r]
  show pw K a (Nat.pow (k + 2) m * (k + 2)) = _
  rw [Nat.mul_comm]

include hq in
/-- **F[a] = [a^p].** -/
theorem frob_teich_w (n : Nat) (a : R) (FA : Nat → R) (hFA : ∀ m, m < n + 1 → w FA m = w (teich K a) (m + 1)) :
    ∀ m, m < n + 1 → FA m = teich K (pw K a (k + 2)) m :=
  LibWittRingLaw.same_ghost K k hq n FA _ (fun m => w (teich K (pw K a (k + 2))) m)
    (fun m hm => (hFA m hm).trans (ghost_frob_teich K k a m)) (fun _ _ => rfl)

include hq in
/-- **V(F x) = x · V[1]**: A = x · V[1] (up to n + 1), Fx with w_m(Fx) = w_(m+1)(x) (up to n). -/
theorem vf_w (n : Nat) (x A Fx : Nat → R)
    (hA : ∀ m, m < n + 2 → w A m = K.mul (w x m) (w (vsh K (teich K K.one)) m))
    (hFx : ∀ m, m < n + 1 → w Fx m = w x (m + 1)) :
    ∀ m, m < n + 2 → A m = vsh K Fx m :=
  proj_formula_w K k hq n x (teich K K.one) A Fx Fx hA hFx
    (fun m _ => by rw [ghost_one]; lib_ring)

include hq in
/-- **V x · V y = V C** where w(C) = q · w(x) · w(y). -/
theorem vv_mul_w (n : Nat) (x y A C : Nat → R)
    (hA : ∀ m, m < n + 2 → w A m = K.mul (w (vsh K x) m) (w (vsh K y) m))
    (hC : ∀ m, m < n + 1 → w C m = K.mul (castN K (k + 2)) (K.mul (w x m) (w y m))) :
    ∀ m, m < n + 2 → A m = vsh K C m :=
  LibWittRingLaw.same_ghost K k hq (n + 1) A (vsh K C) (fun m => w (vsh K C) m)
    (fun m hm => match m, hm with
      | 0, hm => by rw [hA 0 hm, ghost_vsh0, ghost_vsh0, ghost_vsh0]; lib_ring
      | m + 1, hm => by
        rw [hA (m + 1) hm, ghost_vsh, ghost_vsh, ghost_vsh, hC m (Nat.lt_of_succ_lt_succ hm)]; lib_ring)
    (fun _ _ => rfl)

/-- iterated Verschiebung V^r. -/
def vshN (x : Nat → R) : Nat → Nat → R
  | 0 => x
  | r + 1 => vsh K (vshN x r)

/-- **w_(n+r)(V^r x) = q^r w_n(x).** -/
theorem ghost_vshN (x : Nat → R) (n : Nat) : ∀ r, w (vshN K x r) (n + r) = K.mul (pw K (castN K (k + 2)) r) (w x n)
  | 0 => by show w x n = K.mul K.one (w x n); lib_ring
  | r + 1 => by
    show w (vsh K (vshN K x r)) ((n + r) + 1) = K.mul (K.mul (pw K (castN K (k + 2)) r) (castN K (k + 2))) (w x n)
    rw [ghost_vsh, ghost_vshN x n r]; lib_ring

/-- **w_m(V^r x) = 0 for m < r.** -/
theorem ghost_vshN_low (x : Nat → R) : ∀ r m, m < r → w (vshN K x r) m = K.zero
  | 0, m, h => absurd h (Nat.not_lt_zero m)
  | r + 1, 0, _ => ghost_vsh0 K k (vshN K x r)
  | r + 1, m + 1, h => by
    show w (vsh K (vshN K x r)) (m + 1) = K.zero
    rw [ghost_vsh, ghost_vshN_low x r m (Nat.lt_of_succ_lt_succ h)]; lib_ring

end LibWittOps2

#print axioms LibWittOps2.ghost_decomp
#print axioms LibWittOps2.decomp_w
#print axioms LibWittOps2.ghost_frob_teich
#print axioms LibWittOps2.frob_teich_w
#print axioms LibWittOps2.vf_w
#print axioms LibWittOps2.vv_mul_w
#print axioms LibWittOps2.ghost_vshN
#print axioms LibWittOps2.ghost_vshN_low
