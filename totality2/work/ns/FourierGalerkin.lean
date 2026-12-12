/-
  ns/FourierGalerkin.lean — T37 cycle 8: the Fourier–Galerkin nonlinearity of 3D Navier–Stokes is
  antisymmetric, for every finite set of modes (every truncation), in every commutative ring.

  Lean 4 core plus NSChain (CRing, lsum and its lemmas). Hand proofs.

  Modes p ∈ I (a list l), wave vectors k_p ∈ R³, velocity coefficients u_p ∈ R³ with k_p · u_p = 0
  (divergence free), a triad indicator δ(p,q,r) ∈ {0, 1} that is 1 only if k_q + k_r = −k_p and is
  symmetric in (q, r), and a constant ι (the imaginary unit for complex coefficients). The
  trilinear form of the truncated nonlinearity (u·∇)v tested against w is
      B(u, v, w) = Σ_p Σ_q Σ_r δ(p,q,r) · ι (u_p · k_q) · (v_q · w_r).
  Proved:
    lsum_swap        Σ_q Σ_r f q r = Σ_r Σ_q f q r
    triad_zero       δ(p,q,r) (u_p · (k_q + k_r)) = 0
    antisym          B(u, v, w) + B(u, w, v) = 0
    neutral          B(u, v, v) = 0 when 2x = 0 ⇒ x = 0 (characteristic ≠ 2: ℤ, ℚ, ℝ, ℂ)
  With NSChain.cn_energy / cn_global this makes every Fourier–Galerkin truncation of 3D NS, stepped by
  Crank–Nicolson, exactly energy-dissipating and globally bounded mode by mode (uniform in time and
  in the truncation) — the discrete form of Leray's energy bound. What it does not give is a bound
  on Σ |k|² |u_k|² uniform in the truncation (R1-gap).
-/
import NSChain

namespace FourierGalerkin
open DetChain NSChain

section Ring
variable {R : Type} (K : CRing R)

structure V3 (R : Type) where
  x : R
  y : R
  z : R

def dot3 (a b : V3 R) : R := K.add (K.add (K.mul a.x b.x) (K.mul a.y b.y)) (K.mul a.z b.z)
def add3 (a b : V3 R) : V3 R := ⟨K.add a.x b.x, K.add a.y b.y, K.add a.z b.z⟩
def neg3 (a : V3 R) : V3 R := ⟨K.neg a.x, K.neg a.y, K.neg a.z⟩

theorem dot3_add (a b c : V3 R) : dot3 K a (add3 K b c) = K.add (dot3 K a b) (dot3 K a c) := by
  unfold dot3 add3
  show K.add (K.add (K.mul a.x (K.add b.x c.x)) (K.mul a.y (K.add b.y c.y))) (K.mul a.z (K.add b.z c.z)) = _
  rw [K.distrib, K.distrib, K.distrib, add_mid4 K (K.mul a.x b.x)]
  exact add_mid4 K _ _ _ _

theorem dot3_neg (a b : V3 R) : dot3 K a (neg3 K b) = K.neg (dot3 K a b) := by
  unfold dot3 neg3
  show K.add (K.add (K.mul a.x (K.neg b.x)) (K.mul a.y (K.neg b.y))) (K.mul a.z (K.neg b.z)) = _
  rw [mul_neg' K, mul_neg' K, mul_neg' K]
  apply neg_unique K
  generalize K.mul a.x b.x = X
  generalize K.mul a.y b.y = Y
  generalize K.mul a.z b.z = Z
  rw [add_mid4 K (K.add (K.neg X) (K.neg Y)) (K.neg Z) (K.add X Y) Z,
    add_mid4 K (K.neg X) (K.neg Y) X Y, add_neg' K, add_neg' K, K.zero_add, add_neg' K, K.zero_add]

theorem dot3_comm (a b : V3 R) : dot3 K a b = dot3 K b a := by
  unfold dot3
  rw [K.mul_comm a.x, K.mul_comm a.y, K.mul_comm a.z]

theorem lsum_swap {I : Type} (f : I → I → R) : ∀ l m : List I,
    lsum K (fun q => lsum K (fun r => f q r) m) l = lsum K (fun r => lsum K (fun q => f q r) l) m
  | [], m => (lsum_zero K m).symm
  | q :: l, m => by
    show K.add (lsum K (fun r => f q r) m) (lsum K (fun q => lsum K (fun r => f q r) m) l) = _
    rw [lsum_swap f l m, ← lsum_add]
    rfl

variable {I : Type}

/-- The truncated trilinear form. -/
def B (l : List I) (δ : I → I → I → R) (ι : R) (k u v w : I → V3 R) : R :=
  lsum K (fun p => lsum K (fun q => lsum K (fun r =>
    K.mul (K.mul (δ p q r) (K.mul ι (dot3 K (u p) (k q)))) (dot3 K (v q) (w r))) l) l) l

theorem triad_zero (δ : I → I → I → R) (k u : I → V3 R)
    (hdiv : ∀ p, dot3 K (u p) (k p) = K.zero)
    (htri : ∀ p q r, δ p q r = K.zero ∨ (δ p q r = K.one ∧ add3 K (k q) (k r) = neg3 K (k p)))
    (p q r : I) : K.mul (δ p q r) (dot3 K (u p) (add3 K (k q) (k r))) = K.zero := by
  cases htri p q r with
  | inl h0 => rw [h0, zero_mul']
  | inr h1 => rw [h1.2, dot3_neg, hdiv p, h1.1, K.one_mul]; exact (neg_unique K _ _ (K.zero_add _)).symm

/-- **Antisymmetry**: B(u,v,w) + B(u,w,v) = 0. -/
theorem antisym (l : List I) (δ : I → I → I → R) (ι : R) (k u v w : I → V3 R)
    (hdiv : ∀ p, dot3 K (u p) (k p) = K.zero)
    (htri : ∀ p q r, δ p q r = K.zero ∨ (δ p q r = K.one ∧ add3 K (k q) (k r) = neg3 K (k p)))
    (hsym : ∀ p q r, δ p q r = δ p r q) :
    K.add (B K l δ ι k u v w) (B K l δ ι k u w v) = K.zero := by
  unfold B
  rw [← lsum_add]
  apply (lsum_ext K _ (fun _ => K.zero) _ l).trans (lsum_zero K l)
  intro p
  -- swap q, r in the second double sum
  rw [lsum_swap K (fun q r => K.mul (K.mul (δ p q r) (K.mul ι (dot3 K (u p) (k q)))) (dot3 K (w q) (v r))) l l,
    ← lsum_add]
  apply (lsum_ext K _ (fun _ => K.zero) _ l).trans (lsum_zero K l)
  intro q
  rw [← lsum_add]
  apply (lsum_ext K _ (fun _ => K.zero) _ l).trans (lsum_zero K l)
  intro r
  -- δpqr ι (u·k_q)(v_q·w_r) + δprq ι (u·k_r)(w_r·v_q) = δpqr ι (u·(k_q + k_r)) (v_q·w_r) = 0
  show K.add (K.mul (K.mul (δ p q r) (K.mul ι (dot3 K (u p) (k q)))) (dot3 K (v q) (w r)))
      (K.mul (K.mul (δ p r q) (K.mul ι (dot3 K (u p) (k r)))) (dot3 K (w r) (v q))) = K.zero
  rw [← hsym p q r, dot3_comm K (w r) (v q), ← right_distrib K, ← K.distrib, ← K.distrib,
    ← dot3_add]
  rw [K.mul_comm ι, ← K.mul_assoc, triad_zero K δ k u hdiv htri p q r, zero_mul', zero_mul']

/-- **Energy neutrality**: B(u,v,v) = 0 (characteristic ≠ 2). -/
theorem neutral (l : List I) (δ : I → I → I → R) (ι : R) (k u v : I → V3 R)
    (hdiv : ∀ p, dot3 K (u p) (k p) = K.zero)
    (htri : ∀ p q r, δ p q r = K.zero ∨ (δ p q r = K.one ∧ add3 K (k q) (k r) = neg3 K (k p)))
    (hsym : ∀ p q r, δ p q r = δ p r q) (h2 : ∀ x : R, K.add x x = K.zero → x = K.zero) :
    B K l δ ι k u v v = K.zero :=
  h2 _ (antisym K l δ ι k u v v hdiv htri hsym)

end Ring

end FourierGalerkin

#print axioms FourierGalerkin.dot3_add
#print axioms FourierGalerkin.dot3_neg
#print axioms FourierGalerkin.dot3_comm
#print axioms FourierGalerkin.lsum_swap
#print axioms FourierGalerkin.triad_zero
#print axioms FourierGalerkin.antisym
#print axioms FourierGalerkin.neutral
