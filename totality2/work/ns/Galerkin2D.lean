/-
  ns/Galerkin2D.lean — T37 cycle 41: every 2D Fourier–Galerkin truncation conserves energy AND
  enstrophy under the nonlinearity (sum over all triads), in every commutative ring without 3-torsion.

  Lean 4 core plus ns/Enstrophy2D (J, n2, Triad, triad_energy, triad_enstrophy) and NSChain (lsum).

  Modes p ∈ l with wave vectors k_p ∈ R², stream-function coefficients ψ_p, a triad indicator δ ∈ {0,1}
  symmetric in its three arguments and 1 only on triads k_p + k_q + k_r = 0. With
  c(p,q,r) = J(k_q, k_r)(|k_r|² − |k_q|²), the energy and enstrophy rates of the nonlinearity are
      E(ψ) = Σ_{p,q,r} δ c(p,q,r) ψ_p ψ_q ψ_r ,   Z(ψ) = Σ_{p,q,r} δ |k_p|² c(p,q,r) ψ_p ψ_q ψ_r .
    triple_cycle     Σ_p Σ_q Σ_r g(q,r,p) = Σ_p Σ_q Σ_r g(p,q,r)
    energy_zero      E(ψ) = 0
    enstrophy_zero   Z(ψ) = 0
  (both after 3·(·) = 0 ⇒ (·) = 0). With Enstrophy2D.cn_weighted this gives, for every 2D truncation and
  every Crank–Nicolson step, non-increasing energy and enstrophy: the H¹ bound uniform in N and t.
-/
import ns.Enstrophy2D
import ns.FourierGalerkin

namespace Galerkin2D
open DetChain NSChain Enstrophy2D

section Ring
variable {R : Type} (K : CRing R) {I : Type}

theorem triple_cycle (g : I → I → I → R) (l : List I) :
    lsum K (fun p => lsum K (fun q => lsum K (fun r => g q r p) l) l) l
      = lsum K (fun p => lsum K (fun q => lsum K (fun r => g p q r) l) l) l := by
  rw [FourierGalerkin.lsum_swap K (fun p q => lsum K (fun r => g q r p) l) l l]
  apply lsum_ext
  intro q
  exact FourierGalerkin.lsum_swap K (fun p r => g q r p) l l

def c (k : I → V2 R) (_p q r : I) : R := K.mul (J K (k q) (k r)) (sub K (n2 K (k r)) (n2 K (k q)))

def f (k : I → V2 R) (δ : I → I → I → R) (ψ : I → R) (p q r : I) : R :=
  K.mul (K.mul (δ p q r) (c K k p q r)) (K.mul (ψ p) (K.mul (ψ q) (ψ r)))

def fZ (k : I → V2 R) (δ : I → I → I → R) (ψ : I → R) (p q r : I) : R :=
  K.mul (K.mul (δ p q r) (K.mul (n2 K (k p)) (c K k p q r))) (K.mul (ψ p) (K.mul (ψ q) (ψ r)))

def S3 (F : I → I → I → R) (l : List I) : R :=
  lsum K (fun p => lsum K (fun q => lsum K (fun r => F p q r) l) l) l

theorem sum3_add (F G H : I → I → I → R) (l : List I) :
    K.add (K.add (S3 K F l) (S3 K G l)) (S3 K H l)
      = S3 K (fun p q r => K.add (K.add (F p q r) (G p q r)) (H p q r)) l := by
  unfold S3
  rw [← lsum_add, ← lsum_add]
  apply lsum_ext; intro p
  rw [← lsum_add, ← lsum_add]
  apply lsum_ext; intro q
  rw [← lsum_add, ← lsum_add]

theorem psi_cycle (ψ : I → R) (p q r : I) :
    K.mul (ψ q) (K.mul (ψ r) (ψ p)) = K.mul (ψ p) (K.mul (ψ q) (ψ r)) := by
  rw [K.mul_comm (ψ r) (ψ p), ← K.mul_assoc, K.mul_comm (ψ q) (ψ p), K.mul_assoc]

/-- The three cyclic copies of the energy integrand add to zero, triad by triad. -/
theorem cyc_zero (k : I → V2 R) (δ : I → I → I → R) (ψ : I → R)
    (hsym1 : ∀ p q r, δ q r p = δ p q r) (hsym2 : ∀ p q r, δ r p q = δ p q r)
    (htri : ∀ p q r, δ p q r = K.zero ∨ (δ p q r = K.one ∧ Triad K (k p) (k q) (k r))) (p q r : I) :
    K.add (K.add (f K k δ ψ p q r) (f K k δ ψ q r p)) (f K k δ ψ r p q) = K.zero := by
  unfold f
  rw [hsym1 p q r, hsym2 p q r, psi_cycle K ψ q r p, psi_cycle K ψ p q r, ← right_distrib K, ← right_distrib K,
    ← K.distrib, ← K.distrib]
  cases htri p q r with
  | inl h0 => rw [h0, zero_mul', zero_mul']
  | inr h1 =>
    unfold c
    rw [triad_energy K (k p) (k q) (k r) h1.2, mul_zero K, zero_mul']

theorem cycZ_zero (k : I → V2 R) (δ : I → I → I → R) (ψ : I → R)
    (hsym1 : ∀ p q r, δ q r p = δ p q r) (hsym2 : ∀ p q r, δ r p q = δ p q r)
    (htri : ∀ p q r, δ p q r = K.zero ∨ (δ p q r = K.one ∧ Triad K (k p) (k q) (k r))) (p q r : I) :
    K.add (K.add (fZ K k δ ψ p q r) (fZ K k δ ψ q r p)) (fZ K k δ ψ r p q) = K.zero := by
  unfold fZ
  rw [hsym1 p q r, hsym2 p q r, psi_cycle K ψ q r p, psi_cycle K ψ p q r, ← right_distrib K, ← right_distrib K,
    ← K.distrib, ← K.distrib]
  cases htri p q r with
  | inl h0 => rw [h0, zero_mul', zero_mul']
  | inr h1 =>
    unfold c
    rw [triad_enstrophy K (k p) (k q) (k r) h1.2, mul_zero K, zero_mul']

/-- **Energy**: 3E = 0 ⇒ E = 0. -/
theorem energy_zero (k : I → V2 R) (δ : I → I → I → R) (ψ : I → R) (l : List I)
    (hsym1 : ∀ p q r, δ q r p = δ p q r) (hsym2 : ∀ p q r, δ r p q = δ p q r)
    (htri : ∀ p q r, δ p q r = K.zero ∨ (δ p q r = K.one ∧ Triad K (k p) (k q) (k r)))
    (h3 : ∀ x : R, K.add (K.add x x) x = K.zero → x = K.zero) :
    S3 K (f K k δ ψ) l = K.zero := by
  apply h3
  have e1 : S3 K (fun p q r => f K k δ ψ q r p) l = S3 K (f K k δ ψ) l := triple_cycle K _ l
  have e2 : S3 K (fun p q r => f K k δ ψ r p q) l = S3 K (f K k δ ψ) l := by
    rw [← e1]; exact triple_cycle K (fun p q r => f K k δ ψ q r p) l
  have t : K.add (K.add (S3 K (f K k δ ψ) l) (S3 K (f K k δ ψ) l)) (S3 K (f K k δ ψ) l)
      = K.add (K.add (S3 K (f K k δ ψ) l) (S3 K (fun p q r => f K k δ ψ q r p) l))
          (S3 K (fun p q r => f K k δ ψ r p q) l) := by rw [e1, e2]
  rw [t, sum3_add]
  unfold S3
  apply (lsum_ext K _ (fun _ => K.zero) _ l).trans (lsum_zero K l); intro p
  apply (lsum_ext K _ (fun _ => K.zero) _ l).trans (lsum_zero K l); intro q
  apply (lsum_ext K _ (fun _ => K.zero) _ l).trans (lsum_zero K l); intro r
  exact cyc_zero K k δ ψ hsym1 hsym2 htri p q r

/-- **Enstrophy**: 3Z = 0 ⇒ Z = 0. -/
theorem enstrophy_zero (k : I → V2 R) (δ : I → I → I → R) (ψ : I → R) (l : List I)
    (hsym1 : ∀ p q r, δ q r p = δ p q r) (hsym2 : ∀ p q r, δ r p q = δ p q r)
    (htri : ∀ p q r, δ p q r = K.zero ∨ (δ p q r = K.one ∧ Triad K (k p) (k q) (k r)))
    (h3 : ∀ x : R, K.add (K.add x x) x = K.zero → x = K.zero) :
    S3 K (fZ K k δ ψ) l = K.zero := by
  apply h3
  have e1 : S3 K (fun p q r => fZ K k δ ψ q r p) l = S3 K (fZ K k δ ψ) l := triple_cycle K _ l
  have e2 : S3 K (fun p q r => fZ K k δ ψ r p q) l = S3 K (fZ K k δ ψ) l := by
    rw [← e1]; exact triple_cycle K (fun p q r => fZ K k δ ψ q r p) l
  have t : K.add (K.add (S3 K (fZ K k δ ψ) l) (S3 K (fZ K k δ ψ) l)) (S3 K (fZ K k δ ψ) l)
      = K.add (K.add (S3 K (fZ K k δ ψ) l) (S3 K (fun p q r => fZ K k δ ψ q r p) l))
          (S3 K (fun p q r => fZ K k δ ψ r p q) l) := by rw [e1, e2]
  rw [t, sum3_add]
  unfold S3
  apply (lsum_ext K _ (fun _ => K.zero) _ l).trans (lsum_zero K l); intro p
  apply (lsum_ext K _ (fun _ => K.zero) _ l).trans (lsum_zero K l); intro q
  apply (lsum_ext K _ (fun _ => K.zero) _ l).trans (lsum_zero K l); intro r
  exact cycZ_zero K k δ ψ hsym1 hsym2 htri p q r

end Ring

end Galerkin2D

#print axioms Galerkin2D.triple_cycle
#print axioms Galerkin2D.sum3_add
#print axioms Galerkin2D.psi_cycle
#print axioms Galerkin2D.cyc_zero
#print axioms Galerkin2D.cycZ_zero
#print axioms Galerkin2D.energy_zero
#print axioms Galerkin2D.enstrophy_zero
