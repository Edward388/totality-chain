/-
  T330 piece 334. found/Pnp334 -- k-SAT by branching beats exhaustive search by any constant
  factor, for every clause width (route W, algorithmic side).

  On a CNF whose clauses have at most k + 1 literals on distinct variables below n, the search
  (Pnp327) has at most Bk k n leaves (lv_boundK, lv_emptyK; the proof of Pnp328 with Pnp333 G_le).
  Bk at most doubles (B_pow: Bk (m+t) <= 2^t Bk m), so the k + 1 window values after m sum to at
  most (2^(k+2) - 2) Bk m and Bk (m + k + 2) <= d Bk m with d + 1 = 2^(k+2) (B_block). Hence on
  q (k+2) + r variables the search has at most d^q 2^r leaves (lv_fastK), and Bernoulli (Pnp221
  bern) gives C d^q <= (d+1)^q once q >= C d: for every C, C times the leaves is at most 2^n
  (lv_beats).
    * lvW_leK, lv_boundK, lv_emptyK, one_mul', B_pow, pre_sum, sum_zeros, pow2_pos, add_cancel_eq,
      B_block, B_iter, B_base, lv_fastK, beats_d, lv_beats.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp333

namespace Found.Pnp334

open Found.RootComp (Clause CNF)
open Found.Pnp9 (pow2)
open Found.Pnp327 (upd free firstOpen uns lvW lv upd_other free_upd)
open Found.Pnp328 (Dist VB OpenOK uns_mem uns_len uns_dist firstOpen_mem free_split free_none)
open Found.Pnp333 (Wk Bk pre Gk sumL sum_app len_W len_app len_pre W_pre G_le B_dbl B_pos)
open Found.Pnp221 (bern)
open Found.Owf10 (mul_cancel_le exists_add)
open Found.Owf3 (add_cancel_le)

theorem lvW_leK (k n : Nat) (c : (Nat -> Option Bool) -> Nat) (hc : forall r, c r <= Bk k (free r n)) :
    forall (ls : Clause) (rho : Nat -> Option Bool) (f : Nat), free rho n = f + ls.length -> OpenOK rho n ls -> Dist ls ->
      lvW c rho ls <= Gk k ls.length f
  | [], _, _, _, _, _ => Nat.le_refl 1
  | l :: ls, rho, f, ef, ho, hd => by
    have ⟨h1, h2⟩ := ho l (List.Mem.head _)
    have e1 : free (upd rho l.2 l.1) n = f + ls.length := by
      have t := free_upd rho l.2 l.1 h1 n h2
      rw [ef] at t
      exact Nat.succ.inj t
    have e2 : free (upd rho l.2 (!l.1)) n = f + ls.length := by
      have t := free_upd rho l.2 (!l.1) h1 n h2
      rw [ef] at t
      exact Nat.succ.inj t
    have ho' : OpenOK (upd rho l.2 (!l.1)) n ls := fun m hm => by
      rw [upd_other rho l.2 m.2 (!l.1) (hd.1 m hm)]
      exact ho m (List.Mem.tail _ hm)
    show c (upd rho l.2 l.1) + lvW c (upd rho l.2 (!l.1)) ls <= Bk k (f + ls.length) + Gk k ls.length f
    have a := hc (upd rho l.2 l.1)
    rw [e1] at a
    exact Nat.add_le_add a (lvW_leK k n c hc ls (upd rho l.2 (!l.1)) f e2 ho' hd.2)

/-- Clauses of at most k + 1 literals: at most Bk k (free rho n) leaves. -/
theorem lv_boundK (k : Nat) (F : CNF) (n : Nat) (hF : forall C, C ∈ F -> Dist C /\ VB n C /\ C.length <= k + 1) :
    forall (t : Nat) (rho : Nat -> Option Bool), lv F t rho <= Bk k (free rho n)
  | 0, _ => B_pos k _
  | t + 1, rho => by
    cases e : firstOpen rho F with
    | none =>
      have t1 : lv F (t + 1) rho = 1 := by
        show (match firstOpen rho F with | none => 1 | some C => lvW (lv F t) rho (uns rho C)) = 1
        rw [e]
      rw [t1]
      exact B_pos k _
    | some C =>
      have t1 : lv F (t + 1) rho = lvW (lv F t) rho (uns rho C) := by
        show (match firstOpen rho F with | none => 1 | some C => lvW (lv F t) rho (uns rho C)) = _
        rw [e]
      rw [t1]
      have ⟨hd, hv, hl⟩ := hF C (firstOpen_mem rho C F e)
      have ho : OpenOK rho n (uns rho C) := fun m hm =>
        have u := uns_mem rho m C hm
        And.intro u.2 (hv m u.1)
      have hd' := uns_dist rho C hd
      have ⟨f, ef⟩ := free_split n (uns rho C) rho ho hd'
      have a := lvW_leK k n (lv F t) (lv_boundK k F n hF t) (uns rho C) rho f ef ho hd'
      rw [ef]
      exact Nat.le_trans a (G_le k f _ (Nat.le_trans (uns_len rho C) hl))

theorem lv_emptyK (k : Nat) (F : CNF) (n : Nat) (hF : forall C, C ∈ F -> Dist C /\ VB n C /\ C.length <= k + 1) (t : Nat) :
    lv F t (fun _ => none) <= Bk k n := by
  have a := lv_boundK k F n hF t (fun _ => none)
  rw [free_none] at a
  exact a

theorem one_mul' (x : Nat) : 1 * x = x := by lib_nat

theorem B_pow (k m : Nat) : forall t, Bk k (m + t) <= pow2 t * Bk k m
  | 0 => Nat.le_of_eq (one_mul' _).symm
  | t + 1 => by
    have e : (pow2 t + pow2 t) * Bk k m = pow2 t * Bk k m + pow2 t * Bk k m := by lib_nat
    show Bk k (m + t + 1) <= (pow2 t + pow2 t) * Bk k m
    rw [e]
    exact Nat.le_trans (B_dbl k (m + t)) (Nat.add_le_add (B_pow k m t) (B_pow k m t))

theorem pre_sum (k m : Nat) : forall j, sumL (pre k (m + 1) j) + (Bk k m + Bk k m) <= pow2 (j + 1) * Bk k m
  | 0 => by
    show 0 + (Bk k m + Bk k m) <= (1 + 1) * Bk k m
    exact Nat.le_of_eq (by lib_nat)
  | j + 1 => by
    have e1 : m + 1 + j = m + (j + 1) := by lib_nat
    have e2 : (pow2 (j + 1) + pow2 (j + 1)) * Bk k m = pow2 (j + 1) * Bk k m + pow2 (j + 1) * Bk k m := by lib_nat
    show Bk k (m + 1 + j) + sumL (pre k (m + 1) j) + (Bk k m + Bk k m) <= (pow2 (j + 1) + pow2 (j + 1)) * Bk k m
    rw [e1, e2, Nat.add_assoc]
    exact Nat.add_le_add (B_pow k m (j + 1)) (pre_sum k m j)

theorem sum_zeros : forall n, sumL (Found.Pnp333.zeros n) = 0
  | 0 => rfl
  | n + 1 => (Nat.zero_add _).trans (sum_zeros n)

theorem pow2_pos : forall n, 1 <= pow2 n
  | 0 => Nat.le_refl 1
  | n + 1 => Nat.le_trans (pow2_pos n) (Nat.le_add_right _ _)

theorem add_cancel_eq {a b c : Nat} (h : a + b = a + c) : b = c :=
  Nat.le_antisymm (add_cancel_le a b c (Nat.le_of_eq h)) (add_cancel_le a c b (Nat.le_of_eq h.symm))

/-- One block of k + 2 steps: Bk (m + k + 2) <= d Bk m where 1 + d = 2^(k+2). -/
theorem B_block (k m d : Nat) (hd : 1 + d = pow2 (k + 2)) : Bk k (m + 1 + (k + 1)) <= d * Bk k m := by
  have ⟨R, e⟩ := W_pre k (m + 1) (k + 1) (Nat.le_refl _)
  have hl : (pre k (m + 1) (k + 1) ++ R).length = k + 1 := e ▸ len_W k (m + 1 + (k + 1))
  rw [len_app, len_pre] at hl
  have hR : R = [] := by
    cases R with
    | nil => rfl
    | cons _ R' => exact Nat.noConfusion (add_cancel_eq (hl.trans (Nat.add_zero (k + 1)).symm))
  have bk : Bk k (m + 1 + (k + 1)) = 1 + sumL (pre k (m + 1) (k + 1)) := by
    show 1 + sumL (Wk k (m + 1 + (k + 1))) = _
    rw [e, hR, sum_app]
    rfl
  have ps : sumL (pre k (m + 1) (k + 1)) + (Bk k m + Bk k m) <= pow2 (k + 2) * Bk k m := pre_sum k m (k + 1)
  rw [<- hd] at ps
  have e3 : (1 + d) * Bk k m = Bk k m + d * Bk k m := by lib_nat
  rw [e3] at ps
  rw [bk]
  apply add_cancel_le (Bk k m)
  have h1 : 1 + sumL (pre k (m + 1) (k + 1)) <= Bk k m + sumL (pre k (m + 1) (k + 1)) :=
    Nat.add_le_add_right (B_pos k m) _
  have e4 : Bk k m + (Bk k m + sumL (pre k (m + 1) (k + 1))) =
      sumL (pre k (m + 1) (k + 1)) + (Bk k m + Bk k m) := by lib_nat
  exact Nat.le_trans (Nat.add_le_add_left h1 _) (Nat.le_trans (Nat.le_of_eq e4) ps)

theorem B_iter (k m d : Nat) (hd : 1 + d = pow2 (k + 2)) : forall q, Bk k (m + q * (k + 2)) <= d ^ q * Bk k m
  | 0 => by
    have e : m + 0 * (k + 2) = m := by lib_nat
    show Bk k (m + 0 * (k + 2)) <= 1 * Bk k m
    rw [e, one_mul']
    exact Nat.le_refl _
  | q + 1 => by
    have e : m + (q + 1) * (k + 2) = m + q * (k + 2) + 1 + (k + 1) := by lib_nat
    have e2 : d * (d ^ q * Bk k m) = d ^ q * d * Bk k m := by lib_nat
    show Bk k (m + (q + 1) * (k + 2)) <= d ^ q * d * Bk k m
    rw [e, <- e2]
    exact Nat.le_trans (B_block k (m + q * (k + 2)) d hd) (Nat.mul_le_mul (Nat.le_refl d) (B_iter k m d hd q))

theorem B_base (k r : Nat) : Bk k r <= pow2 r := by
  have t := B_pow k 0 r
  have e0 : Bk k 0 = 1 := congrArg (fun x => 1 + x) (sum_zeros (k + 1))
  have e1 : pow2 r * 1 = pow2 r := by lib_nat
  rw [Nat.zero_add, e0, e1] at t
  exact t

/-- On q (k+2) + r variables, clauses of width <= k + 1: at most d^q 2^r leaves (1 + d = 2^(k+2)). -/
theorem lv_fastK (k q r d : Nat) (hd : 1 + d = pow2 (k + 2)) (F : CNF)
    (hF : forall C, C ∈ F -> Dist C /\ VB (q * (k + 2) + r) C /\ C.length <= k + 1) (t : Nat) :
    lv F t (fun _ => none) <= d ^ q * pow2 r := by
  have a := lv_emptyK k F _ hF t
  have e : q * (k + 2) + r = r + q * (k + 2) := Nat.add_comm _ _
  rw [e] at a
  exact Nat.le_trans a (Nat.le_trans (B_iter k r d hd q) (Nat.mul_le_mul (Nat.le_refl _) (B_base k r)))

theorem beats_d (C d q : Nat) (hd1 : 1 <= d) (hq : C * d <= q) : C * d ^ q <= (d + 1) ^ q := by
  have b := bern d 1 q
  have h1 : C * d <= d + q * 1 := Nat.le_trans hq (Nat.le_trans (Nat.le_of_eq (by lib_nat)) (Nat.le_add_left (q * 1) d))
  have h2 := Nat.le_trans (Nat.mul_le_mul (Nat.le_refl (d ^ q)) h1) b
  have e1 : d ^ q * (C * d) = d * (C * d ^ q) := by lib_nat
  have e2 : (d + 1) ^ q * d = d * (d + 1) ^ q := Nat.mul_comm _ _
  rw [e1, e2] at h2
  exact mul_cancel_le d _ _ hd1 h2

/-- For every constant C: once q >= C d, C times the leaves is at most 2^(q(k+2)) 2^r = 2^n. -/
theorem lv_beats (k q r d C : Nat) (hd : 1 + d = pow2 (k + 2)) (hq : C * d <= q) (F : CNF)
    (hF : forall C, C ∈ F -> Dist C /\ VB (q * (k + 2) + r) C /\ C.length <= k + 1) (t : Nat) :
    C * lv F t (fun _ => none) <= pow2 (k + 2) ^ q * pow2 r := by
  have hd1 : 1 <= d := by
    have t2 : 1 + 1 <= 1 + d := by
      rw [hd]
      exact Nat.add_le_add (pow2_pos (k + 1)) (pow2_pos (k + 1))
    exact add_cancel_le 1 1 d t2
  have a := Nat.mul_le_mul (Nat.le_refl C) (lv_fastK k q r d hd F hF t)
  have e : C * (d ^ q * pow2 r) = C * d ^ q * pow2 r := by lib_nat
  rw [e] at a
  have b := beats_d C d q hd1 hq
  rw [Nat.add_comm d 1, hd] at b
  exact Nat.le_trans a (Nat.mul_le_mul b (Nat.le_refl _))

end Found.Pnp334

#print axioms Found.Pnp334.lvW_leK
#print axioms Found.Pnp334.lv_boundK
#print axioms Found.Pnp334.lv_emptyK
#print axioms Found.Pnp334.one_mul'
#print axioms Found.Pnp334.B_pow
#print axioms Found.Pnp334.pre_sum
#print axioms Found.Pnp334.sum_zeros
#print axioms Found.Pnp334.pow2_pos
#print axioms Found.Pnp334.add_cancel_eq
#print axioms Found.Pnp334.B_block
#print axioms Found.Pnp334.B_iter
#print axioms Found.Pnp334.B_base
#print axioms Found.Pnp334.lv_fastK
#print axioms Found.Pnp334.beats_d
#print axioms Found.Pnp334.lv_beats
