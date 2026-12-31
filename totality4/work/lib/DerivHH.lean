/-
  lib/DerivHH.lean — T46 shared library: removal sums of complete homogeneous sums.

    R1_cv       Σ_i (f ⋆ g(l∖x_i))_k = (f ⋆ Σ_i g(l∖x_i))_k
    deriv_hh    Σ_i h_k(l∖x_i) = n·h_k(l) − e_1(l)·h_{k−1}(l)     (written with sh for h_{k−1}, n = |l|)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.DerivEsym
import lib.HHBridge

namespace LibDerivHH
open DetChain LibRing LibNewton LibDerivEsym LibHDual LibHHBridge LibEsymRev

variable {R : Type} (K : CRing R)

theorem R1_zero : ∀ (l : List R), R1 K (fun _ => K.zero) l = K.zero
  | [] => rfl
  | _ :: l => by show K.add K.zero (R1 K (fun _ => K.zero) l) = K.zero; rw [R1_zero l]; lib_ring

/-- R1 commutes with convolution by a fixed sequence. -/
theorem R1_cv (l : List R) : ∀ (k : Nat) (f : Nat → R) (g : List R → Nat → R),
    R1 K (fun o => cv K f (g o) k) l = cv K f (fun j => R1 K (fun o => g o j) l) k
  | 0, f, g => by
    show R1 K (fun o => K.mul (f 0) (g o 0)) l = K.mul (f 0) (R1 K (fun o => g o 0) l)
    exact R1_smul K (f 0) l _
  | k + 1, f, g => by
    show R1 K (fun o => K.add (K.mul (f 0) (g o (k + 1))) (cv K (fun i => f (i + 1)) (g o) k)) l
      = K.add (K.mul (f 0) (R1 K (fun o => g o (k + 1)) l)) (cv K (fun i => f (i + 1)) (fun j => R1 K (fun o => g o j) l) k)
    rw [R1_add, R1_smul, R1_cv l k (fun i => f (i + 1)) g]

/-- **Σ_i h_k(l∖x_i) = n·h_k(l) − e_1(l)·h_{k−1}(l).** -/
theorem deriv_hh : ∀ (l : List R) (k : Nat),
    R1 K (fun o => hh K o k) l = K.add (K.mul (castN K l.length) (hh K l k)) (K.neg (K.mul (esym K l 1) (sh K (hh K l) k)))
  | [], k => by
    show K.zero = K.add (K.mul K.zero _) (K.neg (K.mul K.zero _)); lib_ring
  | c :: l, k => by
    show K.add (hh K l k) (R1 K (fun o => hh K (c :: o) k) l) = _
    rw [R1_congr K l _ (fun o => cv K (pw K c) (hh K o) k) (fun o => hh_cv K c o k), R1_cv]
    rw [cv_ext K k (pw K c) (pw K c) _ (fun j => K.add (K.mul (castN K l.length) (hh K l j)) (K.neg (K.mul (esym K l 1) (sh K (hh K l) j))))
      (fun _ => rfl) (fun j => deriv_hh l j)]
    -- now: h_k + (G ⋆ (n h − e₁ sh h))_k  vs  (n+1)H_k − (e₁ + c) sh H_k,  H = G ⋆ h
    have hlin : cv K (pw K c) (fun j => K.add (K.mul (castN K l.length) (hh K l j)) (K.neg (K.mul (esym K l 1) (sh K (hh K l) j)))) k
        = K.add (K.mul (castN K l.length) (cv K (pw K c) (hh K l) k)) (K.neg (K.mul (esym K l 1) (cv K (pw K c) (sh K (hh K l)) k))) := by
      rw [cv_ext K k (pw K c) (pw K c) _ (fun j => K.add (K.mul (castN K l.length) (hh K l j)) (K.mul (K.neg (esym K l 1)) (sh K (hh K l) j)))
        (fun _ => rfl) (fun j => by lib_ring), cv_add_r, cv_smul_r, cv_smul_r]
      lib_ring
    rw [hlin, ← hh_cv K c l k]
    have hsh : cv K (pw K c) (sh K (hh K l)) k = sh K (hh K (c :: l)) k := by
      cases k with
      | zero => exact LibNewton.cv_sh_r0 K _ _ |>.trans rfl
      | succ k => rw [cv_sh_r]; exact (hh_cv K c l k).symm
    rw [hsh]
    have hr := hh_rec K c l k
    rw [show esym K (c :: l) 1 = K.add (esym K l 1) c by show K.add (esym K l 1) (K.mul c (esym K l 0)) = _; rw [esym_zero]; lib_ring]
    show _ = K.add (K.mul (K.add K.one (castN K l.length)) (hh K (c :: l) k)) _
    lib_lc K [hr] [K.neg K.one]

end LibDerivHH

#print axioms LibDerivHH.R1_cv
#print axioms LibDerivHH.deriv_hh

#print axioms LibDerivHH.R1_zero
