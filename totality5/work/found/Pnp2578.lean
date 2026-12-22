/-
  T330 piece 2578. found/Pnp2578 -- W53 attack (d), step D5c: powers of w and interpolation on Z/3.
  wp (u + v) = wp u wp v (wp_add). For L = sum of a_j x_j over j < n, wp L is a product of affine factors
  1 + (w^{a_j} + 1) x_j (wp_lsum). A boolean function F of period 3 is c0 + c1 wp v + c2 wp (v + v) in F_4, with
  coefficients from F 0, F 1, F 2 (interp). wp only takes the values 1, w, w^2 (wp_val), and wp (2^a) is w or w^2
  (wp_pow2). Hence F w := first component of wp (c + w) has, for every w, some e <= 2 with
  F (w + e) different from F (w + e + 2^a) (hF3_wp).
    * om2, mcomm3, wp_add, lsum, add_one_one, wp_cond, wp_lsum, ip, ip0, ip1, ip2, idB, ip_step, per3, interp,
      wp_val, wp_pow2, idA, fst_true, hF3_wp.
  CIC dependence: none.
-/
import found.Pnp2577
namespace Found.Pnp2578
set_option autoImplicit false
open Found.Pnp2576 (F4 add mul one zero om bit prodF wp)
open Found.Pnp2577 (fac)

def om2 : F4 := (true, true)

theorem mcomm3 (a y z : F4) : mul a (mul y z) = mul y (mul a z) := by
  cases a with | mk a1 a2 => cases y with | mk b1 b2 => cases z with | mk c1 c2 =>
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl

theorem wp_add (u : Nat) : forall v : Nat, wp (u + v) = mul (wp u) (wp v)
  | 0 => (Found.Pnp2576.mul_one (wp u)).symm
  | v + 1 => by
    show mul om (wp (u + v)) = mul (wp u) (mul om (wp v))
    rw [wp_add u v, mcomm3]

def lsum (a : Nat -> Nat) (x : Nat -> Bool) : Nat -> Nat
  | 0 => 0
  | n + 1 => lsum a x n + cond (x n) (a n) 0

theorem add_one_one (y : F4) : add one (add y one) = y := by cases y with | mk a b => cases a <;> cases b <;> rfl

theorem wp_cond (b : Bool) (a : Nat) : wp (cond b a 0) = add one (mul (add (wp a) one) (bit b)) := by
  cases b with
  | false => show one = add one (mul (add (wp a) one) zero); rw [Found.Pnp2576.mul_zero, Found.Pnp2576.add_zero]
  | true => show wp a = add one (mul (add (wp a) one) one); rw [Found.Pnp2576.mul_one, add_one_one]

/-- **w to a linear form is a product of affine factors.** -/
theorem wp_lsum (a : Nat -> Nat) (x : Nat -> Bool) : forall n : Nat,
    wp (lsum a x n) = prodF (fac (fun _ => one) (fun j => add (wp (a j)) one) x) n
  | 0 => rfl
  | n + 1 => by
    show wp (lsum a x n + cond (x n) (a n) 0) = mul (prodF (fac (fun _ => one) (fun j => add (wp (a j)) one) x) n)
      (add one (mul (add (wp (a n)) one) (bit (x n))))
    rw [wp_add, wp_lsum a x n, wp_cond]

def c0 (f0 f1 f2 : Bool) : F4 := add (add (bit f0) (bit f1)) (bit f2)
def c1 (f0 f1 f2 : Bool) : F4 := add (add (bit f0) (mul om2 (bit f1))) (mul om (bit f2))
def c2 (f0 f1 f2 : Bool) : F4 := add (add (bit f0) (mul om (bit f1))) (mul om2 (bit f2))
def ip (f0 f1 f2 : Bool) (v : Nat) : F4 := add (c0 f0 f1 f2) (add (mul (c1 f0 f1 f2) (wp v)) (mul (c2 f0 f1 f2) (wp (v + v))))

theorem ip0 (f0 f1 f2 : Bool) : ip f0 f1 f2 0 = bit f0 := by cases f0 <;> cases f1 <;> cases f2 <;> rfl
theorem ip1 (f0 f1 f2 : Bool) : ip f0 f1 f2 1 = bit f1 := by cases f0 <;> cases f1 <;> cases f2 <;> rfl
theorem ip2 (f0 f1 f2 : Bool) : ip f0 f1 f2 2 = bit f2 := by cases f0 <;> cases f1 <;> cases f2 <;> rfl

theorem idB (v : Nat) : (v + 3) + (v + 3) = (v + v) + 3 + 3 := by lib_nat

theorem ip_step (f0 f1 f2 : Bool) (v : Nat) : ip f0 f1 f2 (v + 3) = ip f0 f1 f2 v := by
  show add _ (add (mul _ (wp (v + 3))) (mul _ (wp ((v + 3) + (v + 3))))) = add _ (add (mul _ (wp v)) (mul _ (wp (v + v))))
  rw [idB, Found.Pnp2576.wp_add3, Found.Pnp2576.wp_add3, Found.Pnp2576.wp_add3]

theorem per3 (P : Nat -> Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) (h : forall v, P v -> P (v + 3)) :
    forall v, P v
  | 0 => h0
  | 1 => h1
  | 2 => h2
  | v + 3 => h v (per3 P h0 h1 h2 h v)

/-- **Interpolation of a period-3 boolean function in F_4.** -/
theorem interp (F : Nat -> Bool) (hF : forall v, F (v + 3) = F v) : forall v, bit (F v) = ip (F 0) (F 1) (F 2) v :=
  per3 _ (ip0 _ _ _).symm (ip1 _ _ _).symm (ip2 _ _ _).symm (fun v h => by rw [hF v, ip_step]; exact h)

theorem wp_val : forall v : Nat, wp v = one \/ wp v = om \/ wp v = om2
  | 0 => Or.inl rfl
  | v + 1 => by
    show mul om (wp v) = one \/ mul om (wp v) = om \/ mul om (wp v) = om2
    cases wp_val v with
    | inl h => rw [h]; exact Or.inr (Or.inl rfl)
    | inr h =>
      cases h with
      | inl h => rw [h]; exact Or.inr (Or.inr rfl)
      | inr h => rw [h]; exact Or.inl rfl

theorem wp_pow2 : forall a : Nat, wp (2 ^ a) = om \/ wp (2 ^ a) = om2
  | 0 => Or.inl rfl
  | a + 1 => by
    rw [Found.Pnp2564.two_pow, wp_add]
    cases wp_pow2 a with
    | inl h => rw [h]; exact Or.inr rfl
    | inr h => rw [h]; exact Or.inl rfl

theorem idA (c u p : Nat) : c + (u + p) = (c + u) + p := by lib_nat

theorem fst_true (y : F4) (h : y = om \/ y = om2) (z : F4) (hz : z = om) : (mul z y).1 = true := by
  rw [hz]; cases h with
  | inl h => rw [h]; rfl
  | inr h => rw [h]; rfl

/-- **The weight function from w has the D6d property.** -/
theorem hF3_wp (c a : Nat) : forall w : Nat, exists e, e ≤ 2 /\
    (wp (c + (w + e))).1 ≠ (wp (c + (w + e + 2 ^ a))).1 := fun w => by
  have key : forall e, wp (c + (w + e)) = om -> e ≤ 2 ->
      exists e, e ≤ 2 /\ (wp (c + (w + e))).1 ≠ (wp (c + (w + e + 2 ^ a))).1 := fun e he hl => ⟨e, hl, by
    rw [idA c (w + e) (2 ^ a), wp_add (c + (w + e)) (2 ^ a), he, fst_true (wp (2 ^ a)) (wp_pow2 a) om rfl]
    show (om.1) ≠ true
    exact Bool.noConfusion⟩
  have e1 : wp (c + (w + 1)) = mul om (wp (c + w)) := rfl
  have e2 : wp (c + (w + 2)) = mul om (mul om (wp (c + w))) := rfl
  cases wp_val (c + w) with
  | inl h => exact key 1 (by rw [e1, h]; rfl) (Nat.le_succ 1)
  | inr h =>
    cases h with
    | inl h => exact key 0 h (Nat.zero_le 2)
    | inr h => exact key 2 (by rw [e2, h]; rfl) (Nat.le_refl 2)

end Found.Pnp2578

#print axioms Found.Pnp2578.mcomm3
#print axioms Found.Pnp2578.wp_add
#print axioms Found.Pnp2578.add_one_one
#print axioms Found.Pnp2578.wp_cond
#print axioms Found.Pnp2578.wp_lsum
#print axioms Found.Pnp2578.ip0
#print axioms Found.Pnp2578.ip1
#print axioms Found.Pnp2578.ip2
#print axioms Found.Pnp2578.idB
#print axioms Found.Pnp2578.ip_step
#print axioms Found.Pnp2578.per3
#print axioms Found.Pnp2578.interp
#print axioms Found.Pnp2578.wp_val
#print axioms Found.Pnp2578.wp_pow2
#print axioms Found.Pnp2578.idA
#print axioms Found.Pnp2578.fst_true
#print axioms Found.Pnp2578.hF3_wp
