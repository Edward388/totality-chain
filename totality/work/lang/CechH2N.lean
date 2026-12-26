/-
  lang/CechH2N — LGL Shimura step, piece E3 (Čech H^2 of the structure sheaf vanishes on every finite basic cover).
  Same setting as lang/CechH1N: P_k = f_k^n with Σ_(k<r) C_k P_k = 1. A Čech 2-cocycle x_ijl / (f_i f_j f_l)^n, after
  clearing denominators on D(f_k f_i f_j f_l), satisfies
      P_k x_ijl − P_i x_kjl + P_j x_kil − P_l x_kij = 0          (k < r)
  Summing C_k times it over k (S_lin4, S_zero) gives x = δy for the 1-cochain y_ab = Σ_k C_k x_kab:
      P_i y_jl − P_j y_il + P_l y_ij = x_ijl                       (h2_vanishN)
  the next degree after lang/CechH1N, by the same contracting homotopy.
    S_zero, S_lin4, h2_vanishN
  Lean 4 core plus lang/CechH1N; proofs by hand (lib_ring), no axioms.
-/
import lang.CechH1N

namespace CechH2N

open DetChain LibRing CechH1N

section
variable {R : Type} (K : CRing R)

theorem S_zero : ∀ r, S K (fun _ => K.zero) r = K.zero
  | 0 => rfl
  | r + 1 => by
    show K.add (S K (fun _ => K.zero) r) K.zero = K.zero
    rw [S_zero r]
    lib_ring

theorem S_lin4 (C P u v w : Nat → R) (X a b c : R) : ∀ r,
    S K (fun k => K.mul (C k) (K.add (K.add (K.add (K.mul (P k) X) (K.neg (K.mul a (u k)))) (K.mul b (v k)))
      (K.neg (K.mul c (w k))))) r
    = K.add (K.add (K.add (K.mul X (S K (fun k => K.mul (C k) (P k)) r)) (K.neg (K.mul a (S K (fun k => K.mul (C k) (u k)) r))))
        (K.mul b (S K (fun k => K.mul (C k) (v k)) r))) (K.neg (K.mul c (S K (fun k => K.mul (C k) (w k)) r)))
  | 0 => by
    show K.zero = K.add (K.add (K.add (K.mul X K.zero) (K.neg (K.mul a K.zero))) (K.mul b K.zero)) (K.neg (K.mul c K.zero))
    lib_ring
  | r + 1 => by
    show K.add (S K (fun k => K.mul (C k) (K.add (K.add (K.add (K.mul (P k) X) (K.neg (K.mul a (u k)))) (K.mul b (v k)))
        (K.neg (K.mul c (w k))))) r)
        (K.mul (C r) (K.add (K.add (K.add (K.mul (P r) X) (K.neg (K.mul a (u r)))) (K.mul b (v r))) (K.neg (K.mul c (w r)))))
      = K.add (K.add (K.add (K.mul X (K.add (S K (fun k => K.mul (C k) (P k)) r) (K.mul (C r) (P r))))
          (K.neg (K.mul a (K.add (S K (fun k => K.mul (C k) (u k)) r) (K.mul (C r) (u r))))))
          (K.mul b (K.add (S K (fun k => K.mul (C k) (v k)) r) (K.mul (C r) (v r)))))
          (K.neg (K.mul c (K.add (S K (fun k => K.mul (C k) (w k)) r) (K.mul (C r) (w r)))))
    rw [S_lin4 C P u v w X a b c r]
    lib_ring

/-- **every Čech 2-cocycle on a finite basic cover is the coboundary of y_ab = Σ_k C_k x_kab.** -/
theorem h2_vanishN (r : Nat) (P C : Nat → R) (x : Nat → Nat → Nat → R)
    (hC : S K (fun k => K.mul (C k) (P k)) r = K.one)
    (hcoc : ∀ i j l k, k < r →
      K.add (K.add (K.add (K.mul (P k) (x i j l)) (K.neg (K.mul (P i) (x k j l)))) (K.mul (P j) (x k i l)))
        (K.neg (K.mul (P l) (x k i j))) = K.zero) (i j l : Nat) :
    K.add (K.add (K.mul (P i) (S K (fun k => K.mul (C k) (x k j l)) r))
        (K.neg (K.mul (P j) (S K (fun k => K.mul (C k) (x k i l)) r))))
      (K.mul (P l) (S K (fun k => K.mul (C k) (x k i j)) r)) = x i j l := by
  have e1 : S K (fun k => K.mul (C k) (K.add (K.add (K.add (K.mul (P k) (x i j l)) (K.neg (K.mul (P i) (x k j l))))
      (K.mul (P j) (x k i l))) (K.neg (K.mul (P l) (x k i j))))) r = K.zero :=
    (S_ext K _ (fun _ => K.zero) r (fun k hk => by
      show K.mul (C k) (K.add (K.add (K.add (K.mul (P k) (x i j l)) (K.neg (K.mul (P i) (x k j l))))
        (K.mul (P j) (x k i l))) (K.neg (K.mul (P l) (x k i j)))) = K.zero
      rw [hcoc i j l k hk]
      lib_ring)).trans (S_zero K r)
  have e2 : K.add (K.add (K.add (K.mul (x i j l) K.one) (K.neg (K.mul (P i) (S K (fun k => K.mul (C k) (x k j l)) r))))
      (K.mul (P j) (S K (fun k => K.mul (C k) (x k i l)) r)))
      (K.neg (K.mul (P l) (S K (fun k => K.mul (C k) (x k i j)) r))) = K.zero := by
    rw [S_lin4 K C P (fun k => x k j l) (fun k => x k i l) (fun k => x k i j) (x i j l) (P i) (P j) (P l) r, hC] at e1
    exact e1
  have e3 : x i j l = K.add (K.add (K.add (K.add (K.mul (x i j l) K.one)
      (K.neg (K.mul (P i) (S K (fun k => K.mul (C k) (x k j l)) r))))
      (K.mul (P j) (S K (fun k => K.mul (C k) (x k i l)) r)))
      (K.neg (K.mul (P l) (S K (fun k => K.mul (C k) (x k i j)) r))))
      (K.add (K.add (K.mul (P i) (S K (fun k => K.mul (C k) (x k j l)) r))
        (K.neg (K.mul (P j) (S K (fun k => K.mul (C k) (x k i l)) r))))
        (K.mul (P l) (S K (fun k => K.mul (C k) (x k i j)) r))) := by lib_ring
  rw [e2] at e3
  have e4 : K.add K.zero (K.add (K.add (K.mul (P i) (S K (fun k => K.mul (C k) (x k j l)) r))
        (K.neg (K.mul (P j) (S K (fun k => K.mul (C k) (x k i l)) r))))
        (K.mul (P l) (S K (fun k => K.mul (C k) (x k i j)) r)))
      = K.add (K.add (K.mul (P i) (S K (fun k => K.mul (C k) (x k j l)) r))
        (K.neg (K.mul (P j) (S K (fun k => K.mul (C k) (x k i l)) r))))
        (K.mul (P l) (S K (fun k => K.mul (C k) (x k i j)) r)) := by lib_ring
  exact (e4.symm.trans e3.symm)

end

end CechH2N

#print axioms CechH2N.S_zero
#print axioms CechH2N.S_lin4
#print axioms CechH2N.h2_vanishN
