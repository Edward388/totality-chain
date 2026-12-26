/-
  lang/CechHpN — LGL Shimura step, piece E3 (Čech cohomology of the structure sheaf vanishes in every degree on every
  finite basic cover). Same setting as lang/CechH1N: P_k = f_k^n with Σ_(k<r) C_k P_k = 1. A Čech p-cochain is a
  function x on index lists (cleared denominators), and the coboundary is, recursively on the list,
      (δx)(i :: I) = P_i x(I) − (δ x(i :: −))(I)        (= Σ_j (−1)^j P_(i_j) x(i_0 … î_j … i_p)),   (δx)([]) = 0
  The cone operator (h x)(J) = Σ_k C_k x(k :: J) is a contracting homotopy of the augmented complex:
      h(δx) + δ(hx) = x                                                         (homotopy)
  so every cocycle x (δx = 0) is the coboundary δ(hx) (hp_vanishN): H^p = 0 for all p ≥ 1, extending
  lang/CechH1N and lang/CechH2N to all degrees.
    dlt, hop, S_lin_sub, S_lin_sub', dlt_ext, dlt_S, homotopy, hp_vanishN
  Lean 4 core plus lang/CechH2N; proofs by hand (lib_ring), no axioms.
-/
import lang.CechH2N

namespace CechHpN

open DetChain LibRing CechH1N

section
variable {R : Type} (K : CRing R)

/-- the Čech coboundary with cleared denominators. -/
def dlt (P : Nat → R) : (List Nat → R) → List Nat → R
  | _, [] => K.zero
  | x, i :: I => K.add (K.mul (P i) (x I)) (K.neg (dlt P (fun J => x (i :: J)) I))

/-- the cone operator (h x)(J) = Σ_k C_k x(k :: J). -/
def hop (C : Nat → R) (r : Nat) (x : List Nat → R) (J : List Nat) : R := S K (fun k => K.mul (C k) (x (k :: J))) r

theorem S_lin_sub (C u v : Nat → R) (a : R) : ∀ r,
    S K (fun k => K.mul (C k) (K.add (K.mul a (u k)) (K.neg (v k)))) r
      = K.add (K.mul a (S K (fun k => K.mul (C k) (u k)) r)) (K.neg (S K (fun k => K.mul (C k) (v k)) r))
  | 0 => by
    show K.zero = K.add (K.mul a K.zero) (K.neg K.zero)
    lib_ring
  | r + 1 => by
    show K.add (S K (fun k => K.mul (C k) (K.add (K.mul a (u k)) (K.neg (v k)))) r)
        (K.mul (C r) (K.add (K.mul a (u r)) (K.neg (v r))))
      = K.add (K.mul a (K.add (S K (fun k => K.mul (C k) (u k)) r) (K.mul (C r) (u r))))
        (K.neg (K.add (S K (fun k => K.mul (C k) (v k)) r) (K.mul (C r) (v r))))
    rw [S_lin_sub C u v a r]
    lib_ring

theorem S_lin_sub' (C P v : Nat → R) (X : R) : ∀ r,
    S K (fun k => K.mul (C k) (K.add (K.mul (P k) X) (K.neg (v k)))) r
      = K.add (K.mul X (S K (fun k => K.mul (C k) (P k)) r)) (K.neg (S K (fun k => K.mul (C k) (v k)) r))
  | 0 => by
    show K.zero = K.add (K.mul X K.zero) (K.neg K.zero)
    lib_ring
  | r + 1 => by
    show K.add (S K (fun k => K.mul (C k) (K.add (K.mul (P k) X) (K.neg (v k)))) r)
        (K.mul (C r) (K.add (K.mul (P r) X) (K.neg (v r))))
      = K.add (K.mul X (K.add (S K (fun k => K.mul (C k) (P k)) r) (K.mul (C r) (P r))))
        (K.neg (K.add (S K (fun k => K.mul (C k) (v k)) r) (K.mul (C r) (v r))))
    rw [S_lin_sub' C P v X r]
    lib_ring

theorem dlt_ext (P : Nat → R) : ∀ (I : List Nat) (x y : List Nat → R), (∀ J, x J = y J) → dlt K P x I = dlt K P y I
  | [], _, _, _ => rfl
  | i :: I, x, y, h => by
    show K.add (K.mul (P i) (x I)) (K.neg (dlt K P (fun J => x (i :: J)) I))
      = K.add (K.mul (P i) (y I)) (K.neg (dlt K P (fun J => y (i :: J)) I))
    rw [h I, dlt_ext P I (fun J => x (i :: J)) (fun J => y (i :: J)) (fun J => h (i :: J))]

/-- **δ is linear: δ(Σ_k C_k x_k) = Σ_k C_k δ x_k.** -/
theorem dlt_S (P C : Nat → R) (r : Nat) : ∀ (I : List Nat) (x : Nat → List Nat → R),
    dlt K P (fun J => S K (fun k => K.mul (C k) (x k J)) r) I = S K (fun k => K.mul (C k) (dlt K P (x k) I)) r
  | [], _ => by
    show K.zero = S K (fun k => K.mul (C k) K.zero) r
    exact ((S_ext K (fun k => K.mul (C k) K.zero) (fun _ => K.zero) r (fun k _ => by
      show K.mul (C k) K.zero = K.zero
      lib_ring)).trans (CechH2N.S_zero K r)).symm
  | i :: I, x => by
    have ih := dlt_S P C r I (fun k J => x k (i :: J))
    show K.add (K.mul (P i) (S K (fun k => K.mul (C k) (x k I)) r))
        (K.neg (dlt K P (fun J => S K (fun k => K.mul (C k) (x k (i :: J))) r) I))
      = S K (fun k => K.mul (C k) (K.add (K.mul (P i) (x k I)) (K.neg (dlt K P (fun J => x k (i :: J)) I)))) r
    rw [ih, S_lin_sub K C (fun k => x k I) (fun k => dlt K P (fun J => x k (i :: J)) I) (P i) r]

/-- **h δ + δ h = id: the cone operator is a contracting homotopy.** -/
theorem homotopy (P C : Nat → R) (r : Nat) (hC : S K (fun k => K.mul (C k) (P k)) r = K.one)
    (x : List Nat → R) (I : List Nat) :
    K.add (hop K C r (dlt K P x) I) (dlt K P (hop K C r x) I) = x I := by
  have e1 : hop K C r (dlt K P x) I
      = K.add (K.mul (x I) (S K (fun k => K.mul (C k) (P k)) r))
          (K.neg (S K (fun k => K.mul (C k) (dlt K P (fun J => x (k :: J)) I)) r)) :=
    S_lin_sub' K C P (fun k => dlt K P (fun J => x (k :: J)) I) (x I) r
  have e2 : dlt K P (hop K C r x) I = S K (fun k => K.mul (C k) (dlt K P (fun J => x (k :: J)) I)) r :=
    dlt_S K P C r I (fun k J => x (k :: J))
  rw [e1, e2, hC]
  lib_ring

/-- **every Čech cocycle (δx = 0) of any degree is a coboundary: x = δ(h x).** -/
theorem hp_vanishN (P C : Nat → R) (r : Nat) (hC : S K (fun k => K.mul (C k) (P k)) r = K.one)
    (x : List Nat → R) (hx : ∀ J, dlt K P x J = K.zero) (I : List Nat) :
    dlt K P (hop K C r x) I = x I := by
  have h0 : hop K C r (dlt K P x) I = K.zero :=
    (S_ext K (fun k => K.mul (C k) (dlt K P x (k :: I))) (fun _ => K.zero) r (fun k _ => by
      show K.mul (C k) (dlt K P x (k :: I)) = K.zero
      rw [hx (k :: I)]
      lib_ring)).trans (CechH2N.S_zero K r)
  have e := homotopy K P C r hC x I
  rw [h0] at e
  have e3 : dlt K P (hop K C r x) I = K.add K.zero (dlt K P (hop K C r x) I) := by lib_ring
  rw [e3]
  exact e

end

end CechHpN

#print axioms CechHpN.dlt
#print axioms CechHpN.hop
#print axioms CechHpN.S_lin_sub
#print axioms CechHpN.S_lin_sub'
#print axioms CechHpN.dlt_ext
#print axioms CechHpN.dlt_S
#print axioms CechHpN.homotopy
#print axioms CechHpN.hp_vanishN
