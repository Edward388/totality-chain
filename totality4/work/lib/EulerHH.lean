/-
  lib/EulerHH.lean — T46 shared library: weighted removal sums of complete homogeneous sums.

    Rw_cv       Σ_i x_i (f ⋆ g(l∖x_i))_k = (f ⋆ Σ_i x_i g(l∖x_i))_k
    euler_hh    Σ_i x_i h_k(l∖x_i) = e_1(l) h_k(l) − p_2(l) h_{k−1}(l)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EulerEsym
import lib.DerivHH

namespace LibEulerHH
open DetChain LibRing LibNewton LibEulerEsym LibHDual LibHHBridge LibEsymRev

variable {R : Type} (K : CRing R)

theorem Rw_cv (l : List R) : ∀ (k : Nat) (f : Nat → R) (g : List R → Nat → R),
    Rw K (fun o => cv K f (g o) k) l = cv K f (fun j => Rw K (fun o => g o j) l) k
  | 0, f, g => by
    show Rw K (fun o => K.mul (f 0) (g o 0)) l = K.mul (f 0) (Rw K (fun o => g o 0) l)
    exact Rw_smul K (f 0) l _
  | k + 1, f, g => by
    show Rw K (fun o => K.add (K.mul (f 0) (g o (k + 1))) (cv K (fun i => f (i + 1)) (g o) k)) l
      = K.add (K.mul (f 0) (Rw K (fun o => g o (k + 1)) l)) (cv K (fun i => f (i + 1)) (fun j => Rw K (fun o => g o j) l) k)
    rw [Rw_add, Rw_smul, Rw_cv l k (fun i => f (i + 1)) g]

/-- **Σ_i x_i h_k(l∖x_i) = e_1 h_k − p_2 h_{k−1}.** -/
theorem euler_hh : ∀ (l : List R) (k : Nat),
    Rw K (fun o => hh K o k) l = K.add (K.mul (esym K l 1) (hh K l k)) (K.neg (K.mul (psum K l 2) (sh K (hh K l) k)))
  | [], k => by show K.zero = K.add (K.mul K.zero _) (K.neg (K.mul K.zero _)); lib_ring
  | c :: l, k => by
    show K.add (K.mul c (hh K l k)) (Rw K (fun o => hh K (c :: o) k) l) = _
    rw [Rw_congr K l _ (fun o => cv K (pw K c) (hh K o) k) (fun o => hh_cv K c o k), Rw_cv]
    rw [cv_ext K k (pw K c) (pw K c) _ (fun j => K.add (K.mul (esym K l 1) (hh K l j)) (K.neg (K.mul (psum K l 2) (sh K (hh K l) j))))
      (fun _ => rfl) (fun j => euler_hh l j)]
    have hlin : cv K (pw K c) (fun j => K.add (K.mul (esym K l 1) (hh K l j)) (K.neg (K.mul (psum K l 2) (sh K (hh K l) j)))) k
        = K.add (K.mul (esym K l 1) (cv K (pw K c) (hh K l) k)) (K.neg (K.mul (psum K l 2) (cv K (pw K c) (sh K (hh K l)) k))) := by
      rw [cv_ext K k (pw K c) (pw K c) _ (fun j => K.add (K.mul (esym K l 1) (hh K l j)) (K.mul (K.neg (psum K l 2)) (sh K (hh K l) j)))
        (fun _ => rfl) (fun j => by lib_ring), cv_add_r, cv_smul_r, cv_smul_r]
      lib_ring
    rw [hlin, ← hh_cv K c l k]
    have hsh : cv K (pw K c) (sh K (hh K l)) k = sh K (hh K (c :: l)) k := by
      cases k with
      | zero => exact LibNewton.cv_sh_r0 K _ _
      | succ k => rw [cv_sh_r]; exact (hh_cv K c l k).symm
    rw [hsh]
    have hr := hh_rec K c l k
    rw [show esym K (c :: l) 1 = K.add (esym K l 1) c by show K.add (esym K l 1) (K.mul c (esym K l 0)) = _; rw [esym_zero]; lib_ring]
    show _ = K.add (K.mul (K.add (esym K l 1) c) (hh K (c :: l) k))
      (K.neg (K.mul (K.add (K.mul (K.mul K.one c) c) (psum K l 2)) (sh K (hh K (c :: l)) k)))
    lib_lc K [hr] [K.neg c]

end LibEulerHH

#print axioms LibEulerHH.euler_hh

#print axioms LibEulerHH.Rw_cv
