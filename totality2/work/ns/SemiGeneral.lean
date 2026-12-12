/-
  ns/SemiGeneral.lean — T37 cycle 862 (goal G571): the semi-implicit scheme for ANY energy-neutral nonlinearity over
  an ordered field (ℚ included) — covering every Galerkin truncation, in particular 3D Fourier–Galerkin (neutral by
  the triad antisymmetry, FourierGalerkin.neutral), once flattened to scalar modes n < N. Given
    Nf : (Nat → R) → Nat → R   with   Σ_{n<N} a_n Nf(a)_n = 0   and   Σ_{n<N} (x_n + 2) Nf(a)_n² ≤ C·E(a)²
  for every state a (E(a) = Σ_{n<N} a_n²), the sequence
    a_{t+1}(n) = ((1 − x_n) a_t(n) + h Nf(a_t)_n)·(1 + x_n)⁻¹   (n < N),   0 otherwise
  solves the semi-implicit step on n < N, and E_t ≤ 2E_0 for t ≤ T whenever 4T·h²·C·E_0 ≤ 1.

  Lean 4 core plus ns/SemiGlobal (semi_global), ns/ForcedCN (forced_exist), ns/DyUnique (sumN_ext_g).
-/
import ns.SemiGlobal
import ns.ForcedCN
import ns.DyUnique

namespace SemiGeneral
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge GoodModesQ RatModel ForcedCN

section Gen
variable {R : Type} (K : CRing R)

def upd (inv : R → R) (Nf : (Nat → R) → Nat → R) (x : Nat → R) (h : R) (N : Nat) (a : Nat → R) (n : Nat) : R :=
  match Nat.ble (n + 1) N with
  | true => K.mul (K.add (K.mul (K.add K.one (K.neg (x n))) (a n)) (K.mul h (Nf a n))) (inv (K.add K.one (x n)))
  | false => K.zero

def sq (inv : R → R) (Nf : (Nat → R) → Nat → R) (x : Nat → R) (h : R) (N : Nat) (b : Nat → R) : Nat → Nat → R
  | 0 => b
  | t + 1 => upd K inv Nf x h N (sq inv Nf x h N b t)

theorem upd_in (inv : R → R) (Nf : (Nat → R) → Nat → R) (x : Nat → R) (h : R) (N : Nat) (a : Nat → R) (n : Nat)
    (hn : n < N) :
    upd K inv Nf x h N a n = K.mul (K.add (K.mul (K.add K.one (K.neg (x n))) (a n)) (K.mul h (Nf a n))) (inv (K.add K.one (x n))) := by
  show (match Nat.ble (n + 1) N with
    | true => K.mul (K.add (K.mul (K.add K.one (K.neg (x n))) (a n)) (K.mul h (Nf a n))) (inv (K.add K.one (x n)))
    | false => K.zero) = _
  rw [Nat.ble_eq_true_of_le hn]

end Gen

theorem semi_general {R : Type} (K : CRing R) (O : OrdR K) (inv : R → R)
    (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)
    (Nf : (Nat → R) → Nat → R) (x : Nat → R) (h C : R) (N T : Nat) (b : Nat → R) (hx : ∀ n, O.nn (x n)) (hC : O.nn C)
    (neutral : ∀ a : Nat → R, sumN K (fun n => K.mul (a n) (Nf a n)) N = K.zero)
    (nb : ∀ a : Nat → R, Le K O.toCone (sumN K (fun n => K.mul (K.add (x n) (K.add K.one K.one)) (K.mul (Nf a n) (Nf a n))) N)
      (K.mul C (K.mul (sumN K (fun n => K.mul (a n) (a n)) N) (sumN K (fun n => K.mul (a n) (a n)) N))))
    (small : Le K O.toCone (K.mul (castN K (4 * T)) (K.mul (K.mul (K.mul h h) C) (sumN K (fun n => K.mul (b n) (b n)) N))) K.one) :
    ∀ t, t ≤ T → Le K O.toCone (sumN K (fun n => K.mul (sq K inv Nf x h N b t n) (sq K inv Nf x h N b t n)) N)
      (K.add (sumN K (fun n => K.mul (b n) (b n)) N) (sumN K (fun n => K.mul (b n) (b n)) N)) := by
  let A : Nat → Nat → R := fun t n => match Nat.ble (n + 1) N with
    | true => sq K inv Nf x h N b t n
    | false => K.zero
  let Nn : Nat → Nat → R := fun t n => match Nat.ble (n + 1) N with
    | true => Nf (sq K inv Nf x h N b t) n
    | false => K.zero
  have inA : ∀ t n, n < N → A t n = sq K inv Nf x h N b t n := by
    intro t n hn; show (match Nat.ble (n + 1) N with | true => _ | false => _) = _; rw [Nat.ble_eq_true_of_le hn]
  have inN : ∀ t n, n < N → Nn t n = Nf (sq K inv Nf x h N b t) n := by
    intro t n hn; show (match Nat.ble (n + 1) N with | true => _ | false => _) = _; rw [Nat.ble_eq_true_of_le hn]
  have outA : ∀ t n, N ≤ n → A t n = K.zero := by
    intro t n hn; show (match Nat.ble (n + 1) N with | true => _ | false => _) = _
    cases e : Nat.ble (n + 1) N with
    | false => rfl
    | true => exact absurd (Nat.le_of_ble_eq_true e) (Nat.not_le_of_lt (Nat.lt_succ_of_le hn))
  have outN : ∀ t n, N ≤ n → Nn t n = K.zero := by
    intro t n hn; show (match Nat.ble (n + 1) N with | true => _ | false => _) = _
    cases e : Nat.ble (n + 1) N with
    | false => rfl
    | true => exact absurd (Nat.le_of_ble_eq_true e) (Nat.not_le_of_lt (Nat.lt_succ_of_le hn))
  have sumA : ∀ t, sumN K (fun n => K.mul (A t n) (A t n)) N = sumN K (fun n => K.mul (sq K inv Nf x h N b t n) (sq K inv Nf x h N b t n)) N :=
    fun t => DyUnique.sumN_ext_g K _ _ N (fun n hn => by rw [inA t n hn])
  have st : ∀ t n, K.add (A (t + 1) n) (K.neg (A t n)) = K.add (K.neg (K.mul (x n) (K.add (A (t + 1) n) (A t n)))) (K.mul h (Nn t n)) := by
    intro t n
    cases Nat.lt_or_ge n N with
    | inl hn =>
      rw [inA (t + 1) n hn, inA t n hn, inN t n hn]
      show K.add (upd K inv Nf x h N (sq K inv Nf x h N b t) n) (K.neg (sq K inv Nf x h N b t n))
        = K.add (K.neg (K.mul (x n) (K.add (upd K inv Nf x h N (sq K inv Nf x h N b t) n) (sq K inv Nf x h N b t n))))
          (K.mul h (Nf (sq K inv Nf x h N b t) n))
      rw [upd_in K inv Nf x h N _ n hn]
      exact forced_exist K O inv mul_inv h10 (sq K inv Nf x h N b t n) (x n) (K.mul h (Nf (sq K inv Nf x h N b t) n)) (hx n)
    | inr hn =>
      rw [outA (t + 1) n hn, outA t n hn, outN t n hn]; lib_ring
  have neu : ∀ t, sumN K (fun n => K.mul (A t n) (Nn t n)) N = K.zero := by
    intro t
    rw [DyUnique.sumN_ext_g K _ (fun n => K.mul (sq K inv Nf x h N b t n) (Nf (sq K inv Nf x h N b t) n)) N
      (fun n hn => by rw [inA t n hn, inN t n hn])]
    exact neutral _
  have nbt : ∀ t, Le K O.toCone (sumN K (fun n => K.mul (K.add (x n) (K.add K.one K.one)) (K.mul (Nn t n) (Nn t n))) N)
      (K.mul C (K.mul (sumN K (fun n => K.mul (A t n) (A t n)) N) (sumN K (fun n => K.mul (A t n) (A t n)) N))) := by
    intro t
    rw [sumA t, DyUnique.sumN_ext_g K _ (fun n => K.mul (K.add (x n) (K.add K.one K.one))
      (K.mul (Nf (sq K inv Nf x h N b t) n) (Nf (sq K inv Nf x h N b t) n))) N (fun n hn => by rw [inN t n hn])]
    exact nb _
  have small' : Le K O.toCone (K.mul (castN K (4 * T)) (K.mul (K.mul (K.mul h h) C) (sumN K (fun n => K.mul (A 0 n) (A 0 n)) N))) K.one := by
    rw [sumA 0]; exact small
  intro t ht
  have g := SemiGlobal.semi_global K O h10 A x Nn h C N T hx hC st neu nbt small' t ht
  rw [sumA t, sumA 0] at g
  exact g

end SemiGeneral

#print axioms SemiGeneral.upd_in
#print axioms SemiGeneral.semi_general
