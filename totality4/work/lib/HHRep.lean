/-
  lib/HHRep.lean — T46 shared library: complete homogeneous sums of a constant list.

    cv_pw_scaled   Σ_{i ≤ k} c^i · a_{k−i} c^{k−i} = c^k Σ_{j ≤ k} a_j     (as LibNewton.cv)
    hockey         Σ_{j ≤ k} C(n+j, j) = C(n+k+1, k)                   (Nat, via castN)
    hh_rep         h_k(c, …, c  (n+1 times)) = C(n+k, k)·c^k
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HHApp
import lib.EsymRep

namespace LibHHRep
open DetChain LibRing LibNewton LibHDual LibHHBridge LibBinom LibSum LibSemi

variable {R : Type} (K : CRing R)

/-- partial sums Σ_{j ≤ k} a_j -/
def ps (a : Nat → R) : Nat → R
  | 0 => a 0
  | k + 1 => K.add (ps a k) (a (k + 1))

theorem cv_pw_scaled (c : R) : ∀ (k : Nat) (a : Nat → R),
    cv K (pw K c) (fun j => K.mul (a j) (pw K c j)) k = K.mul (pw K c k) (ps K a k)
  | 0, a => by show K.mul K.one (K.mul (a 0) K.one) = K.mul K.one (a 0); lib_ring
  | k + 1, a => by
    show K.add (K.mul K.one (K.mul (a (k + 1)) (pw K c (k + 1)))) (cv K (fun i => pw K c (i + 1)) (fun j => K.mul (a j) (pw K c j)) k)
      = K.mul (pw K c (k + 1)) (K.add (ps K a k) (a (k + 1)))
    rw [cv_ext K k (fun i => pw K c (i + 1)) (fun i => K.mul c (pw K c i)) _ _ (fun i => by show K.mul (pw K c i) c = _; lib_ring) (fun _ => rfl),
      LibEsymApp.cv_smul_l, cv_pw_scaled c k a]
    show K.add (K.mul K.one (K.mul (a (k + 1)) (K.mul (pw K c k) c))) (K.mul c (K.mul (pw K c k) (ps K a k)))
      = K.mul (K.mul (pw K c k) c) (K.add (ps K a k) (a (k + 1)))
    lib_ring

theorem hockey (n : Nat) : ∀ k, ps K (fun j => castN K (C (n + j) j)) k = castN K (C (n + k + 1) k)
  | 0 => by show castN K (C (n + 0) 0) = castN K (C (n + 0 + 1) 0); rw [C_zero_right, C_zero_right]
  | k + 1 => by
    show K.add (ps K (fun j => castN K (C (n + j) j)) k) (castN K (C (n + (k + 1)) (k + 1))) = castN K (C (n + (k + 1) + 1) (k + 1))
    rw [hockey n k, show n + (k + 1) + 1 = (n + k + 1) + 1 from rfl, pascal, LibRingZ.castN_add']
    rfl

/-- **h_k of n+1 copies of c = C(n+k, k)·c^k.** -/
theorem hh_rep (c : R) : ∀ (n k : Nat), hh K (List.replicate (n + 1) c) k = K.mul (castN K (C (n + k) k)) (pw K c k)
  | 0, k => by
    rw [show List.replicate (0 + 1) c = [c] from rfl, hh_cv]
    show cv K (pw K c) (delta0 K) k = _
    rw [LibHNewton.cv_delta_r, Nat.zero_add, LibFermat.C_self]
    show _ = K.mul (K.add K.one K.zero) _
    lib_ring
  | n + 1, k => by
    show hh K (c :: List.replicate (n + 1) c) k = _
    rw [hh_cv, cv_ext K k (pw K c) (pw K c) _ (fun j => K.mul (castN K (C (n + j) j)) (pw K c j)) (fun _ => rfl) (hh_rep c n),
      cv_pw_scaled, hockey]
    show _ = K.mul (castN K (C (n + 1 + k) k)) _
    rw [show n + 1 + k = n + k + 1 from Nat.succ_add n k ▸ rfl]
    lib_ring

end LibHHRep

#print axioms LibHHRep.hockey
#print axioms LibHHRep.hh_rep

#print axioms LibHHRep.cv_pw_scaled
