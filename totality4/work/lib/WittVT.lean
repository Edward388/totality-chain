/-
  lib/WittVT.lean — T46 shared library: Verschiebung and Teichmüller in ghost coordinates (agent1 LGL P2d).
    vsh x = (0, x_0, x_1, …),  teich a = (a, 0, 0, …)
    ghost_vsh       w_(n+1)(V x) = q · w_n(x),   w_0(V x) = 0
    ghost_teich     w_n([a]) = a^(p^n)
    ghost_teich_mul w_n([a][b]) = w_n([a]) w_n([b]), i.e. [ab] has the ghost components of the Witt product
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.WittRingLaw

namespace LibWittVT
open DetChain LibRing LibSum LibBinom LibGhostInt LibFrobLift LibDworkStep

variable {R : Type} (K : CRing R)

def vsh (x : Nat → R) : Nat → R
  | 0 => K.zero
  | i + 1 => x i

def teich (a : R) : Nat → R
  | 0 => a
  | _ + 1 => K.zero

theorem pw_zero_pos : ∀ m, 0 < m → pw K K.zero m = K.zero
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | m + 1, _ => by show K.mul (pw K K.zero m) K.zero = K.zero; lib_ring

theorem pow_pos' (k : Nat) : ∀ n, 0 < Nat.pow (k + 2) n
  | 0 => Nat.zero_lt_one
  | n + 1 => by
    show 0 < Nat.pow (k + 2) n * (k + 2)
    exact Nat.mul_pos (pow_pos' k n) (Nat.succ_pos _)

theorem ghost_vsh0 (k : Nat) (x : Nat → R) : ghost K k (vsh K x) 0 = K.zero := by
  show K.add (K.mul K.one (pw K K.zero (Nat.pow (k + 2) 0))) K.zero = K.zero
  rw [pw_zero_pos K _ (pow_pos' k 0)]; lib_ring

/-- **w_(n+1)(V x) = q · w_n(x).** -/
theorem ghost_vsh (k : Nat) (x : Nat → R) (n : Nat) :
    ghost K k (vsh K x) (n + 1) = K.mul (castN K (k + 2)) (ghost K k x n) := by
  unfold ghost
  rw [show n + 1 + 1 = 1 + (n + 1) by lib_nat, sum_rng_add, sum_rng_one]
  have h0 : K.mul (pw K (castN K (k + 2)) 0) (pw K (vsh K x 0) (Nat.pow (k + 2) (n + 1 - 0))) = K.zero := by
    show K.mul K.one (pw K K.zero (Nat.pow (k + 2) (n + 1))) = K.zero
    rw [pw_zero_pos K _ (pow_pos' k (n + 1))]; lib_ring
  rw [h0]
  have body : ∀ i, i < n + 1 → K.mul (pw K (castN K (k + 2)) (1 + i)) (pw K (vsh K x (1 + i)) (Nat.pow (k + 2) (n + 1 - (1 + i))))
      = K.mul (castN K (k + 2)) (K.mul (pw K (castN K (k + 2)) i) (pw K (x i) (Nat.pow (k + 2) (n - i)))) := by
    intro i _
    rw [show 1 + i = i + 1 by lib_nat, Nat.succ_sub_succ]
    show K.mul (K.mul (pw K (castN K (k + 2)) i) (castN K (k + 2))) (pw K (x i) (Nat.pow (k + 2) (n - i))) = _
    lib_ring
  rw [sum_rng_ext K _ _ (n + 1) body]
  have e : sum (toSemi K) (fun i => K.mul (castN K (k + 2)) (K.mul (pw K (castN K (k + 2)) i) (pw K (x i) (Nat.pow (k + 2) (n - i))))) (rng (n + 1))
      = K.mul (castN K (k + 2)) (sum (toSemi K) (fun i => K.mul (pw K (castN K (k + 2)) i) (pw K (x i) (Nat.pow (k + 2) (n - i)))) (rng (n + 1))) :=
    (mul_sum (toSemi K) _ _ _).symm
  rw [e]; show K.add K.zero _ = _; lib_ring

/-- **w_n([a]) = a^(p^n).** -/
theorem ghost_teich (k : Nat) (a : R) (n : Nat) : ghost K k (teich K a) n = pw K a (Nat.pow (k + 2) n) := by
  unfold ghost
  rw [show n + 1 = 1 + n by lib_nat, sum_rng_add, sum_rng_one]
  have z : sum (toSemi K) (fun j => K.mul (pw K (castN K (k + 2)) (1 + j)) (pw K (teich K a (1 + j)) (Nat.pow (k + 2) (n - (1 + j))))) (rng n)
      = K.zero := by
    refine Eq.trans (sum_rng_ext K _ (fun _ => K.zero) n (fun j _ => ?_)) (sum_zero (toSemi K) _)
    rw [show 1 + j = j + 1 by lib_nat]
    show K.mul _ (pw K K.zero _) = K.zero
    rw [pw_zero_pos K _ (pow_pos' k _)]; lib_ring
  rw [z]
  show K.add (K.mul K.one (pw K a (Nat.pow (k + 2) n))) K.zero = _
  lib_ring

theorem ghost_teich_mul (k : Nat) (a b : R) (n : Nat) :
    ghost K k (teich K (K.mul a b)) n = K.mul (ghost K k (teich K a) n) (ghost K k (teich K b) n) := by
  rw [ghost_teich, ghost_teich, ghost_teich, pw_mul_dist]

end LibWittVT

#print axioms LibWittVT.pw_zero_pos
#print axioms LibWittVT.pow_pos'
#print axioms LibWittVT.ghost_vsh0
#print axioms LibWittVT.ghost_vsh
#print axioms LibWittVT.ghost_teich
#print axioms LibWittVT.ghost_teich_mul
