/-
  T330 piece 2583. found/Pnp2583 -- W53 attack (f), step f2a: period-6 gates in F_4.
  par is the parity of a natural number; par (lsum a x n) is the F_2-sum of a_j x_j (par_lsum). A function F of
  period 6 is F (4 v) on even v and F (4 v + 3) on odd v (per6_split), and v -> F (4 v), v -> F (4 v + 3) have
  period 3 (g0_per, g1_per). So bit (F L) = bit (G0 L) + bit (par L) (bit (G0 L) + bit (G1 L)) (bit_per6).
  Multiplying a product of affine factors 1 + beta_k x_k by x_j (j < n) gives the product with the j-th factor
  replaced by (1 + beta_j) x_j (absorb).
    * par, par_add, par_cond, psum, par_lsum, per6k, par_split, i4a, i4b, per6_split, g0_per, g1_per, bit_cond,
      bit_per6, swapF, swapB, absorb1, mrc, absorb.
  CIC dependence: none.
-/
import found.Pnp2582
namespace Found.Pnp2583
set_option autoImplicit false
open Found.Pnp2576 (F4 add mul one zero bit prodF prod_congr prod_out)
open Found.Pnp2577 (fac)
open Found.Pnp2578 (lsum)

def par : Nat -> Bool
  | 0 => false
  | v + 1 => !(par v)

theorem par_add (u : Nat) : forall v : Nat, par (u + v) = xor (par u) (par v)
  | 0 => by show par u = xor (par u) false; cases par u <;> rfl
  | v + 1 => by
    show (!(par (u + v))) = xor (par u) (!(par v))
    rw [par_add u v]; cases par u <;> cases par v <;> rfl

theorem par_cond (b : Bool) (a : Nat) : par (cond b a 0) = (b && par a) := by cases b <;> rfl

def psum (a : Nat -> Nat) (x : Nat -> Bool) : Nat -> F4
  | 0 => zero
  | n + 1 => add (psum a x n) (mul (bit (par (a n))) (bit (x n)))

theorem par_lsum (a : Nat -> Nat) (x : Nat -> Bool) : forall n : Nat, bit (par (lsum a x n)) = psum a x n
  | 0 => rfl
  | n + 1 => by
    show bit (par (lsum a x n + cond (x n) (a n) 0)) = add (psum a x n) (mul (bit (par (a n))) (bit (x n)))
    rw [par_add, par_cond, Found.Pnp2579.bit_xor, par_lsum a x n, Found.Pnp2579.bit_and, Found.Pnp2576.mul_comm (bit (x n))]

theorem per6k (F : Nat -> Bool) (hF : forall v, F (v + 6) = F v) (v : Nat) : forall h : Nat, F (v + 6 * h) = F v
  | 0 => rfl
  | h + 1 => by
    have e : v + 6 * (h + 1) = (v + 6 * h) + 6 := by lib_nat
    rw [e, hF, per6k F hF v h]

theorem par_split : forall v : Nat, exists h, (v = h + h /\ par v = false) \/ (v = h + h + 1 /\ par v = true)
  | 0 => ⟨0, Or.inl ⟨rfl, rfl⟩⟩
  | v + 1 => by
    obtain ⟨h, hh⟩ := par_split v
    cases hh with
    | inl e => exact ⟨h, Or.inr ⟨by rw [e.1], by show (!(par v)) = true; rw [e.2]; rfl⟩⟩
    | inr e => exact ⟨h + 1, Or.inl ⟨by rw [e.1]; lib_nat, by show (!(par v)) = false; rw [e.2]; rfl⟩⟩

theorem i4a (h : Nat) : 4 * (h + h) = (h + h) + 6 * h := by lib_nat
theorem i4b (h : Nat) : 4 * (h + h + 1) + 3 = (h + h + 1) + 6 * (h + 1) := by lib_nat

theorem per6_split (F : Nat -> Bool) (hF : forall v, F (v + 6) = F v) (v : Nat) :
    F v = cond (par v) (F (4 * v + 3)) (F (4 * v)) := by
  obtain ⟨h, hh⟩ := par_split v
  cases hh with
  | inl e => rw [e.2]; show F v = F (4 * v); rw [e.1, i4a, per6k F hF]
  | inr e => rw [e.2]; show F v = F (4 * v + 3); rw [e.1, i4b, per6k F hF]

theorem g0_per (F : Nat -> Bool) (hF : forall v, F (v + 6) = F v) (v : Nat) : F (4 * (v + 3)) = F (4 * v) := by
  have e : 4 * (v + 3) = 4 * v + 6 * 2 := by lib_nat
  rw [e, per6k F hF]

theorem g1_per (F : Nat -> Bool) (hF : forall v, F (v + 6) = F v) (v : Nat) :
    F (4 * (v + 3) + 3) = F (4 * v + 3) := by
  have e : 4 * (v + 3) + 3 = (4 * v + 3) + 6 * 2 := by lib_nat
  rw [e, per6k F hF]

theorem bit_cond (p a b : Bool) : bit (cond p b a) = add (bit a) (mul (bit p) (add (bit a) (bit b))) := by
  cases p <;> cases a <;> cases b <;> rfl

/-- **A period-6 gate in F_4.** -/
theorem bit_per6 (F : Nat -> Bool) (hF : forall v, F (v + 6) = F v) (L : Nat) :
    bit (F L) = add (bit (F (4 * L))) (mul (bit (par L)) (add (bit (F (4 * L))) (bit (F (4 * L + 3))))) := by
  rw [per6_split F hF L, bit_cond]

def swapF (al : Nat -> F4) (j : Nat) (k : Nat) : F4 := cond (Nat.beq k j) zero (al k)
def swapB (be : Nat -> F4) (j : Nat) (k : Nat) : F4 := cond (Nat.beq k j) (add one (be k)) (be k)

theorem absorb1 (be : F4) (b : Bool) : mul (bit b) (add one (mul be (bit b))) = add zero (mul (add one be) (bit b)) := by
  cases be with | mk p q => cases p <;> cases q <;> cases b <;> rfl

theorem mrc (A B C : F4) : mul A (mul B C) = mul B (mul A C) := Found.Pnp2578.mcomm3 A B C

/-- **x_j times a product of factors 1 + beta_k x_k.** -/
theorem absorb (be : Nat -> F4) (x : Nat -> Bool) (n j : Nat) (hj : j < n) :
    mul (bit (x j)) (prodF (fac (fun _ => one) be x) n) = prodF (fac (swapF (fun _ => one) j) (swapB be j) x) n := by
  rw [prod_out (fac (fun _ => one) be x) j n hj, prod_out (fac (swapF (fun _ => one) j) (swapB be j) x) j n hj, mrc]
  have e1 : fac (swapF (fun _ => one) j) (swapB be j) x j = add zero (mul (add one (be j)) (bit (x j))) := by
    show add (cond (Nat.beq j j) zero one) (mul (cond (Nat.beq j j) (add one (be j)) (be j)) (bit (x j))) = _
    rw [Found.Pnp2565.beq_self]; rfl
  have e2 := prod_congr (fun k => cond (Nat.beq k j) one (fac (fun _ => one) be x k))
    (fun k => cond (Nat.beq k j) one (fac (swapF (fun _ => one) j) (swapB be j) x k)) n (fun k _ => by
      cases hb : Nat.beq k j with
      | true => rfl
      | false =>
        show fac (fun _ => one) be x k = add (cond (Nat.beq k j) zero one) (mul (cond (Nat.beq k j) (add one (be k)) (be k)) (bit (x k)))
        rw [hb]; rfl)
  rw [e1, e2]
  exact congrArg (mul _) (absorb1 (be j) (x j))

end Found.Pnp2583

#print axioms Found.Pnp2583.par_add
#print axioms Found.Pnp2583.par_cond
#print axioms Found.Pnp2583.par_lsum
#print axioms Found.Pnp2583.per6k
#print axioms Found.Pnp2583.par_split
#print axioms Found.Pnp2583.i4a
#print axioms Found.Pnp2583.i4b
#print axioms Found.Pnp2583.per6_split
#print axioms Found.Pnp2583.g0_per
#print axioms Found.Pnp2583.g1_per
#print axioms Found.Pnp2583.bit_cond
#print axioms Found.Pnp2583.bit_per6
#print axioms Found.Pnp2583.absorb1
#print axioms Found.Pnp2583.mrc
#print axioms Found.Pnp2583.absorb
