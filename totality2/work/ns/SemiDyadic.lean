/-
  ns/SemiDyadic.lean — T37 cycle 803 (goal G515 = G512b): the semi-implicit dyadic scheme over an ordered field
  (ℚ included) — an explicit solution and its energy bound. For data b (b_0 = 0, b_i = 0 for i > N), x_j ≥ 0
  (x_j = hνk_{j+1}), the sequence
    a_0 = b,   a_{t+1}(j+1) = ((1 − x_j)·a_t(j+1) + h·dyN(c, a_t)_j)·(1 + x_j)⁻¹   (j < N),   0 elsewhere
  solves a_{t+1} − a_t = −x(a_{t+1} + a_t) + h·dyN(c, a_t) on the modes 1..N (ForcedCN), and if
  4T·h²·C_N·E_0 ≤ 1 (C_N of DyCN) then E_t ≤ 2E_0 for every t ≤ T (SemiGlobal).

  Lean 4 core plus ns/SemiGlobal, ns/DyCN, ns/ForcedCN, ns/DyUnique (sumN_ext_g), NSChain (dyadic_energy_neutral).
    sq           the sequence;  sq_zero0, sq_zeroN  boundary zeros;  sq_step  the scheme on modes 1..N
    semi_dyadic  the energy bound
-/
import ns.SemiGlobal
import ns.DyCN
import ns.ForcedCN

namespace SemiDyadic
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge GoodModesQ RatModel ForcedCN

section Gen
variable {R : Type} (K : CRing R)

def upd (inv : R → R) (c x : Nat → R) (h : R) (N : Nat) (a : Nat → R) : Nat → R
  | 0 => K.zero
  | j + 1 => match Nat.ble (j + 1) N with
    | true => K.mul (K.add (K.mul (K.add K.one (K.neg (x j))) (a (j + 1))) (K.mul h (dyN K c a j))) (inv (K.add K.one (x j)))
    | false => K.zero

def sq (inv : R → R) (c x : Nat → R) (h : R) (N : Nat) (b : Nat → R) : Nat → Nat → R
  | 0 => b
  | t + 1 => upd K inv c x h N (sq inv c x h N b t)

theorem upd_in (inv : R → R) (c x : Nat → R) (h : R) (N : Nat) (a : Nat → R) (j : Nat) (hj : j < N) :
    upd K inv c x h N a (j + 1)
      = K.mul (K.add (K.mul (K.add K.one (K.neg (x j))) (a (j + 1))) (K.mul h (dyN K c a j))) (inv (K.add K.one (x j))) := by
  show (match Nat.ble (j + 1) N with
    | true => K.mul (K.add (K.mul (K.add K.one (K.neg (x j))) (a (j + 1))) (K.mul h (dyN K c a j))) (inv (K.add K.one (x j)))
    | false => K.zero) = _
  rw [Nat.ble_eq_true_of_le hj]

theorem upd_out (inv : R → R) (c x : Nat → R) (h : R) (N : Nat) (a : Nat → R) (j : Nat) (hj : N ≤ j) :
    upd K inv c x h N a (j + 1) = K.zero := by
  show (match Nat.ble (j + 1) N with
    | true => K.mul (K.add (K.mul (K.add K.one (K.neg (x j))) (a (j + 1))) (K.mul h (dyN K c a j))) (inv (K.add K.one (x j)))
    | false => K.zero) = _
  cases e : Nat.ble (j + 1) N with
  | false => rfl
  | true => exact absurd (Nat.le_of_ble_eq_true e) (Nat.not_le_of_lt (Nat.lt_succ_of_le hj))

theorem sq_zero0 (inv : R → R) (c x : Nat → R) (h : R) (N : Nat) (b : Nat → R) (hb0 : b 0 = K.zero) :
    ∀ t, sq K inv c x h N b t 0 = K.zero
  | 0 => hb0
  | _ + 1 => rfl

theorem sq_zeroN (inv : R → R) (c x : Nat → R) (h : R) (N : Nat) (b : Nat → R) (hbN : ∀ i, N + 1 ≤ i → b i = K.zero) :
    ∀ t i, N + 1 ≤ i → sq K inv c x h N b t i = K.zero
  | 0, i, hi => hbN i hi
  | t + 1, i, hi => by
    cases i with
    | zero => rfl
    | succ j => exact upd_out K inv c x h N _ j (Nat.le_of_succ_le_succ hi)

end Gen

theorem semi_dyadic {R : Type} (K : CRing R) (O : OrdR K) (inv : R → R)
    (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)
    (c x : Nat → R) (h : R) (N T : Nat) (b : Nat → R) (hx : ∀ n, O.nn (x n))
    (hb0 : b 0 = K.zero) (hbN : ∀ i, N + 1 ≤ i → b i = K.zero)
    (small : Le K O.toCone (K.mul (castN K (4 * T)) (K.mul (K.mul (K.mul h h)
        (sumN K (fun n => K.mul (K.add (x n) (K.add K.one K.one))
          (K.add (SemiBound.two K (K.mul (c n) (c n))) (SemiBound.two K (K.mul (c (n + 1)) (c (n + 1)))))) N))
        (sumN K (fun n => K.mul (b (n + 1)) (b (n + 1))) N))) K.one) :
    ∀ t, t ≤ T → Le K O.toCone (sumN K (fun n => K.mul (sq K inv c x h N b t (n + 1)) (sq K inv c x h N b t (n + 1))) N)
      (K.add (sumN K (fun n => K.mul (b (n + 1)) (b (n + 1))) N) (sumN K (fun n => K.mul (b (n + 1)) (b (n + 1))) N)) := by
  let A : Nat → Nat → R := fun t n => sq K inv c x h N b t (n + 1)
  let Nn : Nat → Nat → R := fun t n => match Nat.ble (n + 1) N with
    | true => dyN K c (sq K inv c x h N b t) n
    | false => K.zero
  let C := sumN K (fun n => K.mul (K.add (x n) (K.add K.one K.one))
    (K.add (SemiBound.two K (K.mul (c n) (c n))) (SemiBound.two K (K.mul (c (n + 1)) (c (n + 1)))))) N
  have hC : O.nn C := sumN_nn K O.toCone _ (fun n => O.nn_mul _ _ (O.nn_add _ _ (hx n)
    (O.nn_add _ _ (nn_one' K O.toCone) (nn_one' K O.toCone)))
    (O.nn_add _ _ (O.nn_add _ _ (O.nn_sq _) (O.nn_sq _)) (O.nn_add _ _ (O.nn_sq _) (O.nn_sq _)))) N
  have st : ∀ t n, K.add (A (t + 1) n) (K.neg (A t n)) = K.add (K.neg (K.mul (x n) (K.add (A (t + 1) n) (A t n))))
      (K.mul h (Nn t n)) := by
    intro t n
    show K.add (upd K inv c x h N (sq K inv c x h N b t) (n + 1)) (K.neg (sq K inv c x h N b t (n + 1)))
      = K.add (K.neg (K.mul (x n) (K.add (upd K inv c x h N (sq K inv c x h N b t) (n + 1)) (sq K inv c x h N b t (n + 1)))))
        (K.mul h (match Nat.ble (n + 1) N with
          | true => dyN K c (sq K inv c x h N b t) n
          | false => K.zero))
    cases Nat.lt_or_ge n N with
    | inl hn =>
      have m1 : (match Nat.ble (n + 1) N with
          | true => dyN K c (sq K inv c x h N b t) n
          | false => K.zero) = dyN K c (sq K inv c x h N b t) n := by rw [Nat.ble_eq_true_of_le hn]
      rw [m1, upd_in K inv c x h N _ n hn]
      exact forced_exist K O inv mul_inv h10 (sq K inv c x h N b t (n + 1)) (x n)
        (K.mul h (dyN K c (sq K inv c x h N b t) n)) (hx n)
    | inr hn =>
      have m0 : (match Nat.ble (n + 1) N with
          | true => dyN K c (sq K inv c x h N b t) n
          | false => K.zero) = K.zero := by
        cases e : Nat.ble (n + 1) N with
        | false => rfl
        | true => exact absurd (Nat.le_of_ble_eq_true e) (Nat.not_le_of_lt (Nat.lt_succ_of_le hn))
      have z : sq K inv c x h N b t (n + 1) = K.zero :=
        sq_zeroN K inv c x h N b hbN t (n + 1) (Nat.succ_le_succ hn)
      rw [m0, upd_out K inv c x h N _ n hn, z]; lib_ring
  have inner : ∀ t n, n < N → Nn t n = dyN K c (sq K inv c x h N b t) n := by
    intro t n hn
    show (match Nat.ble (n + 1) N with
      | true => dyN K c (sq K inv c x h N b t) n
      | false => K.zero) = _
    rw [Nat.ble_eq_true_of_le hn]
  have neutral : ∀ t, sumN K (fun n => K.mul (A t n) (Nn t n)) N = K.zero := by
    intro t
    rw [DyUnique.sumN_ext_g K _ (fun n => K.mul (sq K inv c x h N b t (n + 1)) (dyN K c (sq K inv c x h N b t) n)) N
      (fun n hn => by show K.mul (A t n) (Nn t n) = _; rw [inner t n hn])]
    exact dyadic_energy_neutral K c (sq K inv c x h N b t) N (sq_zero0 K inv c x h N b hb0 t)
      (sq_zeroN K inv c x h N b hbN t (N + 1) (Nat.le_refl _))
  have nb : ∀ t, Le K O.toCone (sumN K (fun n => K.mul (K.add (x n) (K.add K.one K.one)) (K.mul (Nn t n) (Nn t n))) N)
      (K.mul C (K.mul (sumN K (fun n => K.mul (A t n) (A t n)) N) (sumN K (fun n => K.mul (A t n) (A t n)) N))) := by
    intro t
    rw [DyUnique.sumN_ext_g K _ (fun n => K.mul (K.add (x n) (K.add K.one K.one))
      (K.mul (dyN K c (sq K inv c x h N b t) n) (dyN K c (sq K inv c x h N b t) n))) N
      (fun n hn => by show K.mul _ (K.mul (Nn t n) (Nn t n)) = _; rw [inner t n hn])]
    exact DyCN.dy_cn K O.toCone (sq K inv c x h N b t) c x N hx (sq_zero0 K inv c x h N b hb0 t)
      (sq_zeroN K inv c x h N b hbN t)
  exact SemiGlobal.semi_global K O h10 A x Nn h C N T hx hC st neutral nb small

end SemiDyadic

#print axioms SemiDyadic.upd_in
#print axioms SemiDyadic.upd_out
#print axioms SemiDyadic.sq_zero0
#print axioms SemiDyadic.sq_zeroN
#print axioms SemiDyadic.semi_dyadic
