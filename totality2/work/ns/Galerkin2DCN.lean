/-
  ns/Galerkin2DCN.lean — T37 cycle 53: every Crank–Nicolson step of every 2D Fourier–Galerkin
  truncation is unconditionally non-increasing in energy and in enstrophy.

  Lean 4 core plus ns/Galerkin2D (energy_zero, enstrophy_zero) and ns/Enstrophy2D (cn_weighted_le).
  Modes 0..N−1, wave vectors k_n ∈ R², CN step with the nonlinearity evaluated at s = a' + a:
      a'_n − a_n = h(−ν|k_n|² s_n + Nn_n),   Nn_n = Σ_{q,r} δ(n,q,r) c(n,q,r) s_q s_r
  (δ symmetric, supported on triads). Then for w ≡ 1 (energy) and w = |k|² (enstrophy):
      Σ w_n a'_n² ≤ Σ w_n a_n²      — no smallness, no time-step restriction (ν, h ≥ 0).
    sumN_lsum      sumN g N = lsum g [N−1, …, 0]
    cn2d_energy, cn2d_enstrophy
-/
import ns.Galerkin2D
import lib.RingTac

namespace Galerkin2DCN
open DetChain NSChain Enstrophy2D Galerkin2D

section Ring
variable {R : Type} (K : CRing R)

def lst : Nat → List Nat
  | 0 => []
  | N + 1 => N :: lst N

theorem sumN_lsum (g : Nat → R) : ∀ N, sumN K g N = lsum K g (lst N)
  | 0 => rfl
  | N + 1 => by
    show K.add (sumN K g N) (g N) = K.add (g N) (lsum K g (lst N))
    rw [sumN_lsum g N, K.add_comm]

def Nn (k : Nat → V2 R) (δ : Nat → Nat → Nat → R) (s : Nat → R) (N : Nat) (p : Nat) : R :=
  lsum K (fun q => lsum K (fun r => K.mul (K.mul (δ p q r) (c K k p q r)) (K.mul (s q) (s r))) (lst N)) (lst N)

/-- Energy part of the nonlinearity at s, as the Galerkin triple sum. -/
theorem neutral_energy (k : Nat → V2 R) (δ : Nat → Nat → Nat → R) (s : Nat → R) (N : Nat) :
    sumN K (fun n => K.mul K.one (K.mul (s n) (Nn K k δ s N n))) N = S3 K (f K k δ s) (lst N) := by
  rw [sumN_lsum]
  unfold S3
  apply lsum_ext; intro p
  rw [K.one_mul]
  unfold Nn
  rw [← lsum_mul_left]
  apply lsum_ext; intro q
  rw [← lsum_mul_left]
  apply lsum_ext; intro r
  unfold f
  rw [← K.mul_assoc, K.mul_comm (s p), K.mul_assoc]

/-- Enstrophy part (weight |k_p|²). -/
theorem neutral_enstrophy (k : Nat → V2 R) (δ : Nat → Nat → Nat → R) (s : Nat → R) (N : Nat) :
    sumN K (fun n => K.mul (n2 K (k n)) (K.mul (s n) (Nn K k δ s N n))) N = S3 K (fZ K k δ s) (lst N) := by
  rw [sumN_lsum]
  unfold S3
  apply lsum_ext; intro p
  unfold Nn
  rw [← lsum_mul_left, ← lsum_mul_left]
  apply lsum_ext; intro q
  rw [← lsum_mul_left, ← lsum_mul_left]
  apply lsum_ext; intro r
  unfold fZ
  generalize δ p q r = d
  generalize c K k p q r = cc
  generalize n2 K (k p) = m
  generalize K.mul (s q) (s r) = t
  generalize s p = x
  lib_ring

variable (P : Cone K)

theorem n2_nn (v : V2 R) : P.nn (n2 K v) := P.nn_add _ _ (P.nn_sq _) (P.nn_sq _)

theorem one_nn : P.nn K.one := by
  have e := P.nn_sq K.one
  rw [K.one_mul] at e
  exact e

/-- **2D CN energy**: Σ a'² ≤ Σ a² for every step. -/
theorem cn2d_energy (k : Nat → V2 R) (δ : Nat → Nat → Nat → R) (a a' : Nat → R) (h nu : R) (N : Nat)
    (hh : P.nn h) (hnu : P.nn nu)
    (hsym1 : ∀ p q r, δ q r p = δ p q r) (hsym2 : ∀ p q r, δ r p q = δ p q r)
    (htri : ∀ p q r, δ p q r = K.zero ∨ (δ p q r = K.one ∧ Triad K (k p) (k q) (k r)))
    (h3 : ∀ x : R, K.add (K.add x x) x = K.zero → x = K.zero)
    (step : ∀ n, K.add (a' n) (K.neg (a n)) = K.mul h (K.add (K.neg (K.mul nu (K.mul (n2 K (k n))
      (K.add (a' n) (a n))))) (Nn K k δ (fun m => K.add (a' m) (a m)) N n))) :
    Le K P (sumN K (fun n => K.mul K.one (K.mul (a' n) (a' n))) N)
      (sumN K (fun n => K.mul K.one (K.mul (a n) (a n))) N) :=
  cn_weighted_le K P (fun _ => K.one) a a' (fun n => n2 K (k n)) (Nn K k δ (fun m => K.add (a' m) (a m)) N)
    h nu N (fun _ => one_nn K P) (fun n => n2_nn K P (k n)) hh hnu step
    ((neutral_energy K k δ _ N).trans (energy_zero K k δ _ (lst N) hsym1 hsym2 htri h3))

/-- **2D CN enstrophy**: Σ |k|² a'² ≤ Σ |k|² a² for every step. -/
theorem cn2d_enstrophy (k : Nat → V2 R) (δ : Nat → Nat → Nat → R) (a a' : Nat → R) (h nu : R) (N : Nat)
    (hh : P.nn h) (hnu : P.nn nu)
    (hsym1 : ∀ p q r, δ q r p = δ p q r) (hsym2 : ∀ p q r, δ r p q = δ p q r)
    (htri : ∀ p q r, δ p q r = K.zero ∨ (δ p q r = K.one ∧ Triad K (k p) (k q) (k r)))
    (h3 : ∀ x : R, K.add (K.add x x) x = K.zero → x = K.zero)
    (step : ∀ n, K.add (a' n) (K.neg (a n)) = K.mul h (K.add (K.neg (K.mul nu (K.mul (n2 K (k n))
      (K.add (a' n) (a n))))) (Nn K k δ (fun m => K.add (a' m) (a m)) N n))) :
    Le K P (sumN K (fun n => K.mul (n2 K (k n)) (K.mul (a' n) (a' n))) N)
      (sumN K (fun n => K.mul (n2 K (k n)) (K.mul (a n) (a n))) N) :=
  cn_weighted_le K P (fun n => n2 K (k n)) a a' (fun n => n2 K (k n)) (Nn K k δ (fun m => K.add (a' m) (a m)) N)
    h nu N (fun n => n2_nn K P (k n)) (fun n => n2_nn K P (k n)) hh hnu step
    ((neutral_enstrophy K k δ _ N).trans (enstrophy_zero K k δ _ (lst N) hsym1 hsym2 htri h3))

end Ring

end Galerkin2DCN

#print axioms Galerkin2DCN.sumN_lsum
#print axioms Galerkin2DCN.neutral_energy
#print axioms Galerkin2DCN.neutral_enstrophy
#print axioms Galerkin2DCN.n2_nn
#print axioms Galerkin2DCN.one_nn
#print axioms Galerkin2DCN.cn2d_energy
#print axioms Galerkin2DCN.cn2d_enstrophy
