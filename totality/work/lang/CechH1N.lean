/-
  lang/CechH1N — LGL Shimura step, piece E3 (Čech H^1 of the structure sheaf vanishes on every finite basic cover).
  Let P_k = f_k^n with Σ_(k<r) C_k P_k = 1 (lang/PowPartN). A Čech 1-cocycle x_ij / (f_i f_j)^n on D(f_i f_j) is, after
  clearing denominators, a family x_ij with the cocycle condition
      P_j x_ki + P_k x_ij = P_i x_kj      (k < r)
  Summing C_k times it over k (S_lin1, S_lin2, S_ext) gives P_j A_i + x_ij = P_i A_j with A_i = Σ C_k x_ki, so the
  0-cochain s_i = − A_i has coboundary x:
      P_j s_i − P_i s_j = x_ij,  i.e.  s_i / f_i^n − s_j / f_j^n = x_ij / (f_i f_j)^n          (h1_vanishN)
  extending lang/CechH1Two from two opens to any finite cover by basic opens.
    S, S_ext, S_lin1, S_lin2, h1_vanishN
  Lean 4 core plus lang/FrobTrace2; proofs by hand (lib_ring), no axioms.
-/
import lang.FrobTrace2

namespace CechH1N

open DetChain LibRing

section
variable {R : Type} (K : CRing R)

/-- Σ_(k<r) g k. -/
def S (g : Nat → R) : Nat → R
  | 0 => K.zero
  | r + 1 => K.add (S g r) (g r)

theorem S_ext (g h : Nat → R) : ∀ r, (∀ k, k < r → g k = h k) → S K g r = S K h r
  | 0, _ => rfl
  | r + 1, hgh => by
    show K.add (S K g r) (g r) = K.add (S K h r) (h r)
    rw [S_ext g h r (fun k hk => hgh k (Nat.lt_succ_of_lt hk)), hgh r (Nat.lt_succ_self r)]

theorem S_lin1 (C u : Nat → R) (a : R) : ∀ r,
    S K (fun k => K.mul (C k) (K.mul a (u k))) r = K.mul a (S K (fun k => K.mul (C k) (u k)) r)
  | 0 => by
    show K.zero = K.mul a K.zero
    lib_ring
  | r + 1 => by
    show K.add (S K (fun k => K.mul (C k) (K.mul a (u k))) r) (K.mul (C r) (K.mul a (u r)))
      = K.mul a (K.add (S K (fun k => K.mul (C k) (u k)) r) (K.mul (C r) (u r)))
    rw [S_lin1 C u a r]
    lib_ring

theorem S_lin2 (C u v : Nat → R) (a b : R) : ∀ r,
    S K (fun k => K.mul (C k) (K.add (K.mul a (u k)) (K.mul (v k) b))) r
      = K.add (K.mul a (S K (fun k => K.mul (C k) (u k)) r)) (K.mul b (S K (fun k => K.mul (C k) (v k)) r))
  | 0 => by
    show K.zero = K.add (K.mul a K.zero) (K.mul b K.zero)
    lib_ring
  | r + 1 => by
    show K.add (S K (fun k => K.mul (C k) (K.add (K.mul a (u k)) (K.mul (v k) b))) r)
        (K.mul (C r) (K.add (K.mul a (u r)) (K.mul (v r) b)))
      = K.add (K.mul a (K.add (S K (fun k => K.mul (C k) (u k)) r) (K.mul (C r) (u r))))
        (K.mul b (K.add (S K (fun k => K.mul (C k) (v k)) r) (K.mul (C r) (v r))))
    rw [S_lin2 C u v a b r]
    lib_ring

/-- **every Čech 1-cocycle on a finite basic cover is the coboundary of s_i = − Σ_k C_k x_ki.** -/
theorem h1_vanishN (r : Nat) (P C : Nat → R) (x : Nat → Nat → R)
    (hC : S K (fun k => K.mul (C k) (P k)) r = K.one)
    (hcoc : ∀ i j k, k < r → K.add (K.mul (P j) (x k i)) (K.mul (P k) (x i j)) = K.mul (P i) (x k j)) (i j : Nat) :
    K.add (K.mul (P j) (K.neg (S K (fun k => K.mul (C k) (x k i)) r)))
      (K.neg (K.mul (P i) (K.neg (S K (fun k => K.mul (C k) (x k j)) r)))) = x i j := by
  have e1 : S K (fun k => K.mul (C k) (K.add (K.mul (P j) (x k i)) (K.mul (P k) (x i j)))) r
      = S K (fun k => K.mul (C k) (K.mul (P i) (x k j))) r :=
    S_ext K _ _ r (fun k hk => by
      show K.mul (C k) (K.add (K.mul (P j) (x k i)) (K.mul (P k) (x i j))) = K.mul (C k) (K.mul (P i) (x k j))
      rw [hcoc i j k hk])
  have e1' : K.add (K.mul (P j) (S K (fun k => K.mul (C k) (x k i)) r)) (K.mul (x i j) K.one)
      = K.mul (P i) (S K (fun k => K.mul (C k) (x k j)) r) := by
    rw [S_lin2 K C (fun k => x k i) P (P j) (x i j) r, S_lin1 K C (fun k => x k j) (P i) r, hC] at e1
    exact e1
  have e2 : x i j = K.add (K.add (K.mul (P j) (S K (fun k => K.mul (C k) (x k i)) r)) (K.mul (x i j) K.one))
      (K.neg (K.mul (P j) (S K (fun k => K.mul (C k) (x k i)) r))) := by lib_ring
  rw [e2, e1']
  lib_ring

end

end CechH1N

#print axioms CechH1N.S
#print axioms CechH1N.S_ext
#print axioms CechH1N.S_lin1
#print axioms CechH1N.S_lin2
#print axioms CechH1N.h1_vanishN
