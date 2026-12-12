/-
  T330 piece 631. found/Pnp631 -- the binary accumulator of the search stays short (route W,
  algorithmic side: the second half of the state length bound for the while stage of Pnp613).

  The accumulator has no high zero bits (NZ; kept by inc and addP: nz_inc, nz_addP, nz_iter), so
  2^|a| <= 2 val a when a is not empty (nz_len). Its value never decreases along the loop and is
  the count after nd steps, so it is at most the count at every step (val_le_count). The count is
  at most lv 2^n (count_le), the leaves at most (w + 1)^t on a CNF of width w (lv_le), and
  (w + 1)^t <= 2^(w t). So the accumulator has length at most w t + n + 1 at every step (acc_len).
    * NZ;
    * nz_tail, inc_cons, addP_cons, nz_cons2, nz_inc, nz_addP, step_nz, nz_iter, e_two, nz_len,
      step_mono, iter_mono, val_le_count, free_le, pow_mono2, am, om, cntW_le, count_le, lvW_le, pos2,
      lv_le, two_mul', w_pow, ma3, pow_add', wt_pow, pow_inv, acc_len.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp630
import lib.Semi

namespace Found.Pnp631

open Found.RootComp (Lit Clause CNF)
open Found.Pnp327 (upd uns firstOpen free isNone lvW lv)
open Found.Pnp335 (cntW count)
open Found.Pnp607 (Asg nd)
open Found.Pnp611 (bitv val inc addP val_addP)
open Found.Pnp623 (stepC iterC runC_count)
open Found.Pnp629 (fix_after le_ex)
open Found.Pnp630 (WdF uns_len open_wd)

/-- No high zero bit. -/
def NZ : List Bool -> Prop
  | [] => True
  | [b] => b = true
  | _ :: c :: l => NZ (c :: l)

theorem nz_tail : forall (b : Bool) (bs : List Bool), NZ (b :: bs) -> NZ bs
  | _, [], _ => True.intro
  | _, _ :: _, h => h

theorem inc_cons : forall x : List Bool, Exists fun c => Exists fun l => inc x = c :: l
  | [] => ⟨true, [], rfl⟩
  | false :: bs => ⟨true, bs, rfl⟩
  | true :: bs => ⟨false, inc bs, rfl⟩

theorem addP_cons : forall (j : Nat) (x : List Bool), Exists fun c => Exists fun l => addP j x = c :: l
  | 0, x => inc_cons x
  | j + 1, [] => ⟨false, addP j [], rfl⟩
  | j + 1, b :: bs => ⟨b, addP j bs, rfl⟩

theorem nz_cons2 (b : Bool) (y : List Bool) (hy : Exists fun c => Exists fun l => y = c :: l) (h : NZ y) : NZ (b :: y) := by
  have ⟨c, l, e⟩ := hy
  rw [e] at h
  rw [e]
  exact h

theorem nz_inc : forall x : List Bool, NZ x -> NZ (inc x)
  | [], _ => rfl
  | false :: bs, h => by
    cases bs with
    | nil => cases h
    | cons c l => exact h
  | true :: bs, h => nz_cons2 false (inc bs) (inc_cons bs) (nz_inc bs (nz_tail true bs h))

theorem nz_addP : forall (j : Nat) (x : List Bool), NZ x -> NZ (addP j x)
  | 0, x, h => nz_inc x h
  | j + 1, [], _ => nz_cons2 false (addP j []) (addP_cons j []) (nz_addP j [] True.intro)
  | j + 1, b :: bs, h => nz_cons2 b (addP j bs) (addP_cons j bs) (nz_addP j bs (nz_tail b bs h))

theorem step_nz (F : CNF) (n : Nat) (a : List Bool) (h : NZ a) : forall S : List (Nat × Asg), NZ (stepC F n a S).1
  | [] => h
  | (0, _) :: _ => h
  | (t + 1, rho) :: S => by
    show NZ (match firstOpen rho F with
      | none => (addP (free rho n) a, S)
      | some C => (a, Found.Pnp607.kids t rho (uns rho C) ++ S)).1
    cases firstOpen rho F with
    | none => exact nz_addP _ a h
    | some _ => exact h

theorem nz_iter (F : CNF) (n : Nat) (x : List Bool × List (Nat × Asg)) (h : NZ x.1) : forall m, NZ (iterC F n m x).1
  | 0 => h
  | m + 1 => step_nz F n _ (nz_iter F n x h m) _

theorem e_two (B V : Nat) : 2 * (B + 2 * V) = 2 * B + (2 * V) * 2 := by lib_nat

theorem nz_len : forall (b : Bool) (bs : List Bool), NZ (b :: bs) -> 2 ^ (bs.length + 1) <= 2 * val (b :: bs)
  | b, [], h => by
    have hb : b = true := h
    rw [hb]
    exact Nat.le_refl 2
  | b, c :: l, h => by
    have ih := nz_len c l h
    show 2 ^ (l.length + 1) * 2 <= 2 * (bitv b + 2 * val (c :: l))
    rw [e_two]
    exact Nat.le_trans (Nat.mul_le_mul_right 2 ih) (Nat.le_add_left _ _)

theorem step_mono (F : CNF) (n : Nat) (a : List Bool) : forall S : List (Nat × Asg), val a <= val (stepC F n a S).1
  | [] => Nat.le_refl _
  | (0, _) :: _ => Nat.le_refl _
  | (t + 1, rho) :: S => by
    show val a <= val (match firstOpen rho F with
      | none => (addP (free rho n) a, S)
      | some C => (a, Found.Pnp607.kids t rho (uns rho C) ++ S)).1
    cases firstOpen rho F with
    | none =>
      show val a <= val (addP (free rho n) a)
      rw [val_addP]
      exact Nat.le_add_right _ _
    | some _ => exact Nat.le_refl _

theorem iter_mono (F : CNF) (n : Nat) (x : List Bool × List (Nat × Asg)) (m : Nat) :
    forall j, val (iterC F n m x).1 <= val (iterC F n (m + j) x).1
  | 0 => Nat.le_refl _
  | j + 1 => Nat.le_trans (iter_mono F n x m j) (step_mono F n _ _)

/-- The accumulator is at most the count at every step. -/
theorem val_le_count (F : CNF) (n t : Nat) (rho : Asg) (m : Nat) :
    val (iterC F n m ([], [(t, rho)])).1 <= count F n t rho := by
  have ⟨h1, h2, _⟩ := runC_count F n t rho
  cases Nat.lt_or_ge (nd F t rho) m with
  | inl hlt =>
    have ⟨j, ej⟩ := le_ex (Nat.le_of_lt hlt)
    have fx := fix_after F n ([], [(t, rho)]) (nd F t rho) h2 j
    rw [ej, fx]
    exact Nat.le_of_eq h1
  | inr hge =>
    have ⟨j, ej⟩ := le_ex hge
    have mo := iter_mono F n ([], [(t, rho)]) m j
    rw [← ej, h1] at mo
    exact mo

theorem free_le (rho : Asg) : forall n : Nat, free rho n <= n
  | 0 => Nat.le_refl 0
  | n + 1 => by
    show free rho n + isNone (rho n) <= n + 1
    refine Nat.add_le_add (free_le rho n) ?_
    cases rho n with
    | none => exact Nat.le_refl 1
    | some _ => exact Nat.zero_le 1

theorem pow_mono2 : forall (p q : Nat), p <= q -> 2 ^ p <= 2 ^ q
  | p, 0, h => by
    have e : p = 0 := Nat.le_antisymm h (Nat.zero_le _)
    rw [e]
    exact Nat.le_refl _
  | p, q + 1, h => by
    cases Nat.lt_or_ge p (q + 1) with
    | inl hl => exact Nat.le_trans (pow_mono2 p q (Nat.le_of_lt_succ hl)) (Nat.le_add_left (2 ^ q) (2 ^ q * 1))
    | inr hg =>
      have e : p = q + 1 := Nat.le_antisymm h hg
      rw [e]
      exact Nat.le_refl _

theorem am (A B P : Nat) : (A + B) * P = A * P + B * P := by lib_nat
theorem om (P : Nat) : 1 * P = P := by lib_nat

theorem cntW_le (n : Nat) (c c' : Asg -> Nat) (hc : forall r, c r <= c' r * 2 ^ n) :
    forall (rho : Asg) (C : Clause), cntW c rho C <= lvW c' rho C * 2 ^ n
  | _, [] => Nat.zero_le _
  | rho, l :: ls => by
    show c (upd rho l.2 l.1) + cntW c (upd rho l.2 (!l.1)) ls <=
      (c' (upd rho l.2 l.1) + lvW c' (upd rho l.2 (!l.1)) ls) * 2 ^ n
    rw [am]
    exact Nat.add_le_add (hc _) (cntW_le n c c' hc _ ls)

theorem count_le (F : CNF) (n : Nat) : forall (t : Nat) (rho : Asg), count F n t rho <= lv F t rho * 2 ^ n
  | 0, _ => Nat.zero_le _
  | t + 1, rho => by
    show (match firstOpen rho F with
      | none => 2 ^ free rho n
      | some C => cntW (count F n t) rho (uns rho C)) <=
      (match firstOpen rho F with
      | none => 1
      | some C => lvW (lv F t) rho (uns rho C)) * 2 ^ n
    cases firstOpen rho F with
    | none =>
      rw [om]
      exact pow_mono2 _ _ (free_le rho n)
    | some C => exact cntW_le n _ _ (count_le F n t) rho _

theorem lvW_le (M : Nat) (c : Asg -> Nat) (hc : forall r, c r <= M) :
    forall (rho : Asg) (C : Clause), lvW c rho C <= C.length * M + 1
  | _, [] => by
    show 1 <= 0 * M + 1
    exact Nat.le_add_left 1 _
  | rho, l :: ls => by
    show c (upd rho l.2 l.1) + lvW c (upd rho l.2 (!l.1)) ls <= (ls.length + 1) * M + 1
    rw [am, om, Nat.add_comm (ls.length * M) M, Nat.add_assoc]
    exact Nat.add_le_add (hc _) (lvW_le M c hc _ ls)

theorem pos2 (w : Nat) : forall t : Nat, 1 <= (w + 1) ^ t
  | 0 => Nat.le_refl 1
  | t + 1 => by
    show 1 <= (w + 1) ^ t * w + (w + 1) ^ t
    exact Nat.le_trans (pos2 w t) (Nat.le_add_left _ _)

theorem lv_le (F : CNF) (w : Nat) (hW : WdF w F) : forall (t : Nat) (rho : Asg), lv F t rho <= (w + 1) ^ t
  | 0, _ => Nat.le_refl 1
  | t + 1, rho => by
    show (match firstOpen rho F with
      | none => 1
      | some C => lvW (lv F t) rho (uns rho C)) <= (w + 1) ^ t * (w + 1)
    cases hf : firstOpen rho F with
    | none => exact pos2 w (t + 1)
    | some C =>
      refine Nat.le_trans (lvW_le _ (lv F t) (lv_le F w hW t) rho (uns rho C)) ?_
      have hk : (uns rho C).length <= w := Nat.le_trans (uns_len rho C) (open_wd w rho C F hW hf)
      show (uns rho C).length * (w + 1) ^ t + 1 <= (w + 1) ^ t * w + (w + 1) ^ t
      rw [Nat.mul_comm ((w + 1) ^ t) w]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ hk) (pos2 w t)

theorem two_mul' (x : Nat) : x * 2 = x + x := by lib_nat

theorem w_pow : forall w : Nat, w + 1 <= 2 ^ w
  | 0 => Nat.le_refl 1
  | w + 1 => by
    show w + 1 + 1 <= 2 ^ w * 2
    have h := w_pow w
    have h1 : 1 <= 2 ^ w := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le w)) h
    rw [two_mul' (2 ^ w)]
    exact Nat.add_le_add h h1

theorem ma3 (a b c : Nat) : a * b * c = a * (b * c) := by lib_nat

theorem pow_add' (x a : Nat) : forall b : Nat, x ^ (a + b) = x ^ a * x ^ b
  | 0 => (Nat.mul_one _).symm
  | b + 1 => by
    show x ^ (a + b) * x = x ^ a * (x ^ b * x)
    rw [pow_add' x a b, ma3]

theorem wt_pow (w : Nat) : forall t : Nat, (w + 1) ^ t <= 2 ^ (w * t)
  | 0 => Nat.le_refl 1
  | t + 1 => by
    show (w + 1) ^ t * (w + 1) <= 2 ^ (w * t + w)
    rw [pow_add']
    exact Nat.mul_le_mul (wt_pow w t) (w_pow w)

theorem pow_inv (p q : Nat) (h : 2 ^ p <= 2 ^ q) : p <= q := by
  cases Nat.lt_or_ge q p with
  | inr r => exact r
  | inl r =>
    have h1 : 2 ^ (q + 1) <= 2 ^ p := pow_mono2 (q + 1) p r
    have hq : 1 <= 2 ^ q := pow_mono2 0 q (Nat.zero_le q)
    have h2 : 2 ^ q < 2 ^ (q + 1) := by
      show 2 ^ q < 2 ^ q * 2
      rw [two_mul' (2 ^ q)]
      exact Nat.add_lt_add_left hq (2 ^ q)
    exact absurd (Nat.le_trans h1 h) (Nat.not_le_of_gt h2)

/-- The accumulator has length at most w t + n + 1 at every step of the loop. -/
theorem acc_len (F : CNF) (n w t : Nat) (hW : WdF w F) (rho : Asg) (m : Nat) :
    (iterC F n m ([], [(t, rho)])).1.length <= w * t + n + 1 := by
  have hnz := nz_iter F n ([], [(t, rho)]) True.intro m
  cases ha : (iterC F n m ([], [(t, rho)])).1 with
  | nil => exact Nat.zero_le _
  | cons b bs =>
    rw [ha] at hnz
    have h1 := nz_len b bs hnz
    have h2 := val_le_count F n t rho m
    rw [ha] at h2
    have h3 : 2 * val (b :: bs) <= 2 ^ (w * t + n + 1) := by
      have e : 2 ^ (w * t + n + 1) = 2 * (2 ^ (w * t) * 2 ^ n) := by
        rw [Nat.pow_succ, pow_add', Nat.mul_comm (2 ^ (w * t) * 2 ^ n) 2]
      rw [e]
      exact Nat.mul_le_mul_left 2 (Nat.le_trans h2 (Nat.le_trans (count_le F n t rho)
        (Nat.mul_le_mul_right _ (Nat.le_trans (lv_le F w hW t rho) (wt_pow w t)))))
    exact pow_inv _ _ (Nat.le_trans h1 h3)

end Found.Pnp631

#print axioms Found.Pnp631.nz_tail
#print axioms Found.Pnp631.inc_cons
#print axioms Found.Pnp631.addP_cons
#print axioms Found.Pnp631.nz_cons2
#print axioms Found.Pnp631.nz_inc
#print axioms Found.Pnp631.nz_addP
#print axioms Found.Pnp631.step_nz
#print axioms Found.Pnp631.nz_iter
#print axioms Found.Pnp631.e_two
#print axioms Found.Pnp631.nz_len
#print axioms Found.Pnp631.step_mono
#print axioms Found.Pnp631.iter_mono
#print axioms Found.Pnp631.val_le_count
#print axioms Found.Pnp631.free_le
#print axioms Found.Pnp631.pow_mono2
#print axioms Found.Pnp631.am
#print axioms Found.Pnp631.om
#print axioms Found.Pnp631.cntW_le
#print axioms Found.Pnp631.count_le
#print axioms Found.Pnp631.lvW_le
#print axioms Found.Pnp631.pos2
#print axioms Found.Pnp631.lv_le
#print axioms Found.Pnp631.two_mul'
#print axioms Found.Pnp631.w_pow
#print axioms Found.Pnp631.ma3
#print axioms Found.Pnp631.pow_add'
#print axioms Found.Pnp631.wt_pow
#print axioms Found.Pnp631.pow_inv
#print axioms Found.Pnp631.acc_len
