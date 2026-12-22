/-
  T330 piece 2577. found/Pnp2577 -- W53 attack (d), step D5b: the multilinear extension over F_4.
  ext g z k x sums g over the first k coordinates with weights (1 + z_j) at x_j = 0 and z_j at x_j = 1, keeping x
  elsewhere. It is additive and F_4-linear (ext_add, ext_mul, ext_congr). It sends a product of affine factors
  alpha_j + beta_j x_j over j < n to the product of alpha_j + beta_j z_j (ext_prod).
    * upd, ext, add4, ext_congr, ext_add, ext_mul, fac, mixF, upd_ne, upd_eq, le_tot, blt_lt, mix_out, ext_step, ext_prod.
  CIC dependence: none.
-/
import found.Pnp2576
namespace Found.Pnp2577
set_option autoImplicit false
open Found.Pnp2576 (F4 add mul one zero bit prodF prod_congr prod_out)

def upd (x : Nat -> Bool) (k : Nat) (b : Bool) (i : Nat) : Bool := cond (Nat.beq i k) b (x i)

def ext (g : (Nat -> Bool) -> F4) (z : Nat -> F4) : Nat -> (Nat -> Bool) -> F4
  | 0, x => g x
  | k + 1, x => add (mul (add one (z k)) (ext g z k (upd x k false))) (mul (z k) (ext g z k (upd x k true)))

theorem add4 (a b c d : F4) : add (add a b) (add c d) = add (add a c) (add b d) := by
  cases a with | mk a1 a2 => cases b with | mk b1 b2 => cases c with | mk c1 c2 => cases d with | mk d1 d2 =>
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> cases d1 <;> cases d2 <;> rfl

theorem ext_congr (g h : (Nat -> Bool) -> F4) (z : Nat -> F4) (e : forall x, g x = h x) :
    forall (k : Nat) (x : Nat -> Bool), ext g z k x = ext h z k x
  | 0, x => e x
  | k + 1, x => by
    show add (mul (add one (z k)) (ext g z k (upd x k false))) (mul (z k) (ext g z k (upd x k true))) =
      add (mul (add one (z k)) (ext h z k (upd x k false))) (mul (z k) (ext h z k (upd x k true)))
    rw [ext_congr g h z e k (upd x k false), ext_congr g h z e k (upd x k true)]

theorem ext_add (g h : (Nat -> Bool) -> F4) (z : Nat -> F4) :
    forall (k : Nat) (x : Nat -> Bool), ext (fun y => add (g y) (h y)) z k x = add (ext g z k x) (ext h z k x)
  | 0, _ => rfl
  | k + 1, x => by
    show add (mul (add one (z k)) (ext (fun y => add (g y) (h y)) z k (upd x k false)))
        (mul (z k) (ext (fun y => add (g y) (h y)) z k (upd x k true))) =
      add (add (mul (add one (z k)) (ext g z k (upd x k false))) (mul (z k) (ext g z k (upd x k true))))
        (add (mul (add one (z k)) (ext h z k (upd x k false))) (mul (z k) (ext h z k (upd x k true))))
    rw [ext_add g h z k (upd x k false), ext_add g h z k (upd x k true), Found.Pnp2576.distL, Found.Pnp2576.distL, add4]

theorem lin_c (c u v a b : F4) : add (mul u (mul c a)) (mul v (mul c b)) = mul c (add (mul u a) (mul v b)) := by
  cases c with | mk c1 c2 => cases u with | mk u1 u2 => cases v with | mk v1 v2 => cases a with | mk a1 a2 =>
  cases b with | mk b1 b2 =>
  cases c1 <;> cases c2 <;> cases u1 <;> cases u2 <;> cases v1 <;> cases v2 <;> cases a1 <;> cases a2 <;>
    cases b1 <;> cases b2 <;> rfl

theorem ext_mul (c : F4) (g : (Nat -> Bool) -> F4) (z : Nat -> F4) :
    forall (k : Nat) (x : Nat -> Bool), ext (fun y => mul c (g y)) z k x = mul c (ext g z k x)
  | 0, _ => rfl
  | k + 1, x => by
    show add (mul (add one (z k)) (ext (fun y => mul c (g y)) z k (upd x k false)))
        (mul (z k) (ext (fun y => mul c (g y)) z k (upd x k true))) =
      mul c (add (mul (add one (z k)) (ext g z k (upd x k false))) (mul (z k) (ext g z k (upd x k true))))
    rw [ext_mul c g z k (upd x k false), ext_mul c g z k (upd x k true), lin_c]

def fac (al be : Nat -> F4) (x : Nat -> Bool) (j : Nat) : F4 := add (al j) (mul (be j) (bit (x j)))

def mixF (al be z : Nat -> F4) (k : Nat) (x : Nat -> Bool) (j : Nat) : F4 :=
  cond (Nat.blt j k) (add (al j) (mul (be j) (z j))) (fac al be x j)

theorem upd_ne (x : Nat -> Bool) (k : Nat) (b : Bool) (j : Nat) (h : j ≠ k) : upd x k b j = x j := by
  show cond (Nat.beq j k) b (x j) = x j
  rw [Found.Pnp2565.beq_ne' h]; rfl

theorem upd_eq (x : Nat -> Bool) (k : Nat) (b : Bool) : upd x k b k = b := by
  show cond (Nat.beq k k) b (x k) = b
  rw [Found.Pnp2565.beq_self]; rfl

theorem le_tot : forall a b : Nat, a ≤ b \/ b ≤ a
  | 0, _ => Or.inl (Nat.zero_le _)
  | _ + 1, 0 => Or.inr (Nat.zero_le _)
  | a + 1, b + 1 => match le_tot a b with
    | Or.inl h => Or.inl (Nat.succ_le_succ h)
    | Or.inr h => Or.inr (Nat.succ_le_succ h)

theorem blt_lt (j k : Nat) (h : j < k) : Nat.blt j k = true := Nat.ble_eq_true_of_le h

/-- The factors other than k agree for mixF k (upd x k b) and mixF (k+1) x. -/
theorem mix_out (al be z : Nat -> F4) (k : Nat) (x : Nat -> Bool) (b : Bool) (j : Nat) :
    cond (Nat.beq j k) one (mixF al be z k (upd x k b) j) = cond (Nat.beq j k) one (mixF al be z (k + 1) x j) := by
  cases hb : Nat.beq j k with
  | true => rfl
  | false =>
    have hjk : j ≠ k := fun e => by rw [e, Found.Pnp2565.beq_self] at hb; exact Bool.noConfusion hb
    show cond (Nat.blt j k) (add (al j) (mul (be j) (z j))) (add (al j) (mul (be j) (bit (upd x k b j)))) =
      cond (Nat.blt j (k + 1)) (add (al j) (mul (be j) (z j))) (add (al j) (mul (be j) (bit (x j))))
    rw [upd_ne x k b j hjk]
    cases le_tot j k with
    | inl l =>
      cases Found.Pnp2566.le_cases j k l with
      | inl e => exact absurd e hjk
      | inr l2 => rw [blt_lt j k l2, blt_lt j (k + 1) (Nat.lt_succ_of_lt l2)]
    | inr l =>
      cases Found.Pnp2566.le_cases k j l with
      | inl e => exact absurd e.symm hjk
      | inr l2 => rw [Found.Pnp2566.blt_false j k l, Found.Pnp2566.blt_false j (k + 1) l2]

theorem ext_step (z al be P : F4) :
    add (mul (add one z) (mul P (add al (mul be (bit false))))) (mul z (mul P (add al (mul be (bit true))))) =
      mul P (add al (mul be z)) := by
  cases z with | mk z1 z2 => cases al with | mk a1 a2 => cases be with | mk b1 b2 => cases P with | mk p1 p2 =>
  cases z1 <;> cases z2 <;> cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases p1 <;> cases p2 <;> rfl

/-- **The extension of a product of affine factors.** -/
theorem ext_prod (al be z : Nat -> F4) (n : Nat) : forall (k : Nat), k ≤ n -> forall x : Nat -> Bool,
    ext (fun y => prodF (fac al be y) n) z k x = prodF (mixF al be z k x) n
  | 0, _, x => prod_congr (fac al be x) (mixF al be z 0 x) n (fun _ _ => rfl)
  | k + 1, hk, x => by
    have hkn : k < n := hk
    show add (mul (add one (z k)) (ext (fun y => prodF (fac al be y) n) z k (upd x k false)))
        (mul (z k) (ext (fun y => prodF (fac al be y) n) z k (upd x k true))) = prodF (mixF al be z (k + 1) x) n
    rw [ext_prod al be z n k (Nat.le_of_lt hkn) (upd x k false), ext_prod al be z n k (Nat.le_of_lt hkn) (upd x k true),
      prod_out (mixF al be z k (upd x k false)) k n hkn, prod_out (mixF al be z k (upd x k true)) k n hkn,
      prod_out (mixF al be z (k + 1) x) k n hkn,
      prod_congr _ _ n (fun j _ => mix_out al be z k x false j),
      prod_congr _ _ n (fun j _ => mix_out al be z k x true j)]
    have e0 : forall b, mixF al be z k (upd x k b) k = add (al k) (mul (be k) (bit b)) := fun b => by
      show cond (Nat.blt k k) _ (add (al k) (mul (be k) (bit (upd x k b k)))) = _
      rw [Found.Pnp2566.blt_false k k (Nat.le_refl k), upd_eq]; rfl
    have e1 : mixF al be z (k + 1) x k = add (al k) (mul (be k) (z k)) := by
      show cond (Nat.blt k (k + 1)) _ _ = _
      rw [blt_lt k (k + 1) (Nat.lt_succ_self k)]; rfl
    rw [e0, e0, e1, ext_step]

end Found.Pnp2577

#print axioms Found.Pnp2577.add4
#print axioms Found.Pnp2577.ext_congr
#print axioms Found.Pnp2577.ext_add
#print axioms Found.Pnp2577.lin_c
#print axioms Found.Pnp2577.ext_mul
#print axioms Found.Pnp2577.upd_ne
#print axioms Found.Pnp2577.upd_eq
#print axioms Found.Pnp2577.le_tot
#print axioms Found.Pnp2577.blt_lt
#print axioms Found.Pnp2577.mix_out
#print axioms Found.Pnp2577.ext_step
#print axioms Found.Pnp2577.ext_prod
