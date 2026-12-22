/-
  T330 piece 2559. found/Pnp2559 -- W59, steps P4-P5: the greedy choice and the linear Davenport bound for Z_6^t.
  Following Alford, Granville and Pomerance (Annals 139, 1994, proof of Theorem 1.1, original checked): character
  values om e lie in {1,...,6}; for a column g and a list S of characters, the value best taken most often by
  chi_c(g) on S is hit by at least |S|/6 characters, so the characters it misses (rest) satisfy 6|rest| <= 5|S|
  (shrink). Iterating from all 6^T characters (st, aG), after j steps 6^j |st j| <= 5^j 6^T (inv), and every
  character is either still in st j or killed by a column before j (cov). For T = t+1 and N = 10(t+1),
  5^N 6^T < 6^N (gap), so st N is empty, and Pnp2558.kill gives: a sequence of columns of Z_6^(t+1) with no nonempty
  zero-sum subsequence has length < 10(t+1) (zsf_bound).
    * In6, om6, cntv, rest, len_split, one6, sum6, le_tot, mx, mx_ge, mx_in, best, best_ge, best_in, best_cnt,
      add_le_cancel, shrink, fj, st, aG, inv, mem_rest, cov, powadd, gap0, gap, len0, nz6, kill_eq, lt_or_ge',
      zsf_mono, zsf_bound.
  CIC dependence: none.
-/
import found.Pnp2558
namespace Found.Pnp2559
set_option autoImplicit false
open LibMod (md)
open Found.Pnp2557 (E om dot allC p7)
open Found.Pnp2558 (ZSF kill zsf_le)

def In6 (x : Nat) : Prop := x = 1 \/ x = 2 \/ x = 3 \/ x = 4 \/ x = 5 \/ x = 6

theorem om6r : forall r : Nat, r < 6 -> In6 (Found.Pnp2557.tb r)
  | 0, _ => Or.inl rfl
  | 1, _ => Or.inr (Or.inr (Or.inl rfl))
  | 2, _ => Or.inr (Or.inl rfl)
  | 3, _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  | 4, _ => Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | 5, _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | _ + 6, h => absurd h (Found.Pnp2557.le6 _)

theorem om6 (e : Nat) : In6 (om e) := om6r _ (LibMod.md_lt Found.Pnp2557.p6 e)

def cntv (f : List Nat -> Nat) (v : Nat) : List (List Nat) -> Nat
  | [] => 0
  | c :: S => cond (Nat.beq (f c) v) 1 0 + cntv f v S

def rest (f : List Nat -> Nat) (v : Nat) : List (List Nat) -> List (List Nat)
  | [] => []
  | c :: S => cond (Nat.beq (f c) v) (rest f v S) (c :: rest f v S)

theorem len_split (f : List Nat -> Nat) (v : Nat) : forall S : List (List Nat),
    cntv f v S + (rest f v S).length = S.length
  | [] => rfl
  | c :: S => by
    have ih := len_split f v S
    show cond (Nat.beq (f c) v) 1 0 + cntv f v S + (cond (Nat.beq (f c) v) (rest f v S) (c :: rest f v S)).length =
      S.length + 1
    cases Nat.beq (f c) v with
    | true =>
      show 1 + cntv f v S + (rest f v S).length = S.length + 1
      rw [Nat.add_assoc, ih, Nat.add_comm]
    | false =>
      show 0 + cntv f v S + ((rest f v S).length + 1) = S.length + 1
      rw [Nat.zero_add, <- Nat.add_assoc, ih]

theorem one6 (x : Nat) (h : In6 x) : cond (Nat.beq x 1) 1 0 + cond (Nat.beq x 2) 1 0 + cond (Nat.beq x 3) 1 0 +
    cond (Nat.beq x 4) 1 0 + cond (Nat.beq x 5) 1 0 + cond (Nat.beq x 6) 1 0 = 1 :=
  match h with
  | Or.inl e => by rw [e]; rfl
  | Or.inr (Or.inl e) => by rw [e]; rfl
  | Or.inr (Or.inr (Or.inl e)) => by rw [e]; rfl
  | Or.inr (Or.inr (Or.inr (Or.inl e))) => by rw [e]; rfl
  | Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e)))) => by rw [e]; rfl
  | Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e)))) => by rw [e]; rfl

theorem sum6 (f : List Nat -> Nat) (hf : forall c, In6 (f c)) : forall S : List (List Nat),
    cntv f 1 S + cntv f 2 S + cntv f 3 S + cntv f 4 S + cntv f 5 S + cntv f 6 S = S.length
  | [] => rfl
  | c :: S => by
    have ih := sum6 f hf S
    have e1 := one6 (f c) (hf c)
    show cond (Nat.beq (f c) 1) 1 0 + cntv f 1 S + (cond (Nat.beq (f c) 2) 1 0 + cntv f 2 S) +
      (cond (Nat.beq (f c) 3) 1 0 + cntv f 3 S) + (cond (Nat.beq (f c) 4) 1 0 + cntv f 4 S) +
      (cond (Nat.beq (f c) 5) 1 0 + cntv f 5 S) + (cond (Nat.beq (f c) 6) 1 0 + cntv f 6 S) = S.length + 1
    calc _ = (cond (Nat.beq (f c) 1) 1 0 + cond (Nat.beq (f c) 2) 1 0 + cond (Nat.beq (f c) 3) 1 0 +
          cond (Nat.beq (f c) 4) 1 0 + cond (Nat.beq (f c) 5) 1 0 + cond (Nat.beq (f c) 6) 1 0) +
          (cntv f 1 S + cntv f 2 S + cntv f 3 S + cntv f 4 S + cntv f 5 S + cntv f 6 S) := by lib_nat
      _ = 1 + S.length := by rw [e1, ih]
      _ = S.length + 1 := Nat.add_comm _ _

theorem le_tot : forall a b : Nat, a ≤ b \/ b ≤ a
  | 0, _ => Or.inl (Nat.zero_le _)
  | _ + 1, 0 => Or.inr (Nat.zero_le _)
  | a + 1, b + 1 => match le_tot a b with
    | Or.inl h => Or.inl (Nat.succ_le_succ h)
    | Or.inr h => Or.inr (Nat.succ_le_succ h)

def mx (f : List Nat -> Nat) (S : List (List Nat)) (v w : Nat) : Nat :=
  cond (Nat.ble (cntv f w S) (cntv f v S)) v w

theorem mx_ge (f : List Nat -> Nat) (S : List (List Nat)) (v w : Nat) :
    cntv f v S ≤ cntv f (mx f S v w) S /\ cntv f w S ≤ cntv f (mx f S v w) S := by
  show cntv f v S ≤ cntv f (cond (Nat.ble (cntv f w S) (cntv f v S)) v w) S /\
    cntv f w S ≤ cntv f (cond (Nat.ble (cntv f w S) (cntv f v S)) v w) S
  cases hb : Nat.ble (cntv f w S) (cntv f v S) with
  | true => exact ⟨Nat.le_refl _, Nat.le_of_ble_eq_true hb⟩
  | false =>
    refine ⟨?_, Nat.le_refl _⟩
    cases le_tot (cntv f v S) (cntv f w S) with
    | inl h => exact h
    | inr h => exact Bool.noConfusion ((Nat.ble_eq_true_of_le h).symm.trans hb)

theorem mx_in (f : List Nat -> Nat) (S : List (List Nat)) (v w : Nat) (hv : In6 v) (hw : In6 w) :
    In6 (mx f S v w) := by
  show In6 (cond (Nat.ble (cntv f w S) (cntv f v S)) v w)
  cases Nat.ble (cntv f w S) (cntv f v S) with
  | true => exact hv
  | false => exact hw

def best (f : List Nat -> Nat) (S : List (List Nat)) : Nat :=
  mx f S (mx f S (mx f S (mx f S (mx f S 1 2) 3) 4) 5) 6

theorem i1 : In6 1 := Or.inl rfl
theorem i2 : In6 2 := Or.inr (Or.inl rfl)
theorem i3 : In6 3 := Or.inr (Or.inr (Or.inl rfl))
theorem i4 : In6 4 := Or.inr (Or.inr (Or.inr (Or.inl rfl)))
theorem i5 : In6 5 := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
theorem i6 : In6 6 := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

theorem best_in (f : List Nat -> Nat) (S : List (List Nat)) : In6 (best f S) :=
  mx_in f S _ _ (mx_in f S _ _ (mx_in f S _ _ (mx_in f S _ _ (mx_in f S _ _ i1 i2) i3) i4) i5) i6

theorem best_cnt (f : List Nat -> Nat) (hf : forall c, In6 (f c)) (S : List (List Nat)) :
    S.length ≤ 6 * cntv f (best f S) S := by
  have m1 := mx_ge f S 1 2
  have m2 := mx_ge f S (mx f S 1 2) 3
  have m3 := mx_ge f S (mx f S (mx f S 1 2) 3) 4
  have m4 := mx_ge f S (mx f S (mx f S (mx f S 1 2) 3) 4) 5
  have m5 := mx_ge f S (mx f S (mx f S (mx f S (mx f S 1 2) 3) 4) 5) 6
  have b1 : cntv f 1 S ≤ cntv f (best f S) S :=
    Nat.le_trans m1.1 (Nat.le_trans m2.1 (Nat.le_trans m3.1 (Nat.le_trans m4.1 m5.1)))
  have b2 : cntv f 2 S ≤ cntv f (best f S) S :=
    Nat.le_trans m1.2 (Nat.le_trans m2.1 (Nat.le_trans m3.1 (Nat.le_trans m4.1 m5.1)))
  have b3 : cntv f 3 S ≤ cntv f (best f S) S := Nat.le_trans m2.2 (Nat.le_trans m3.1 (Nat.le_trans m4.1 m5.1))
  have b4 : cntv f 4 S ≤ cntv f (best f S) S := Nat.le_trans m3.2 (Nat.le_trans m4.1 m5.1)
  have b5 : cntv f 5 S ≤ cntv f (best f S) S := Nat.le_trans m4.2 m5.1
  have b6 : cntv f 6 S ≤ cntv f (best f S) S := m5.2
  rw [<- sum6 f hf S]
  have e : 6 * cntv f (best f S) S = cntv f (best f S) S + cntv f (best f S) S + cntv f (best f S) S +
      cntv f (best f S) S + cntv f (best f S) S + cntv f (best f S) S := by lib_nat
  rw [e]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add b1 b2) b3) b4) b5) b6

theorem add_le_cancel : forall (a b c : Nat), a + c ≤ b + c -> a ≤ b
  | _, _, 0, h => h
  | a, b, c + 1, h => add_le_cancel a b c (Nat.le_of_succ_le_succ h)

theorem shrink (f : List Nat -> Nat) (hf : forall c, In6 (f c)) (S : List (List Nat)) :
    6 * (rest f (best f S) S).length ≤ 5 * S.length := by
  have h1 := len_split f (best f S) S
  have h2 := best_cnt f hf S
  apply add_le_cancel _ _ S.length
  calc 6 * (rest f (best f S) S).length + S.length
      ≤ 6 * (rest f (best f S) S).length + 6 * cntv f (best f S) S := Nat.add_le_add_left h2 _
    _ = 6 * (cntv f (best f S) S + (rest f (best f S) S).length) := by lib_nat
    _ = 6 * S.length := by rw [h1]
    _ = 5 * S.length + S.length := by lib_nat

theorem idA (P R : Nat) : P * 6 * R = P * (6 * R) := by lib_nat
theorem mulAs (a b c : Nat) : a * b * c = a * (b * c) := by lib_nat
theorem idB (P L : Nat) : P * (5 * L) = 5 * (P * L) := by lib_nat
theorem idC (Q S : Nat) : 5 * (Q * S) = Q * 5 * S := by lib_nat
theorem idD (p q r s : Nat) : p * r * (q * s) = (p * q) * (r * s) := by lib_nat
theorem idE (a X : Nat) : a * X + 1 + (a + X) = (a + 1) * (X + 1) := by lib_nat
theorem idF (m : Nat) : 10 * (m + 1 + 1) = 10 * (m + 1) + 10 := by lib_nat

def fj (g : Nat -> Nat -> Nat) (j : Nat) (c : List Nat) : Nat := om (dot c (g j))

def st (T : Nat) (g : Nat -> Nat -> Nat) : Nat -> List (List Nat)
  | 0 => allC T
  | j + 1 => rest (fj g j) (best (fj g j) (st T g j)) (st T g j)

def aG (T : Nat) (g : Nat -> Nat -> Nat) (j : Nat) : Nat := best (fj g j) (st T g j)

theorem inv (T : Nat) (g : Nat -> Nat -> Nat) : forall j : Nat, 6 ^ j * (st T g j).length ≤ 5 ^ j * 6 ^ T
  | 0 => by
    show 1 * (allC T).length ≤ 1 * 6 ^ T
    rw [Found.Pnp2557.len_allC]; exact Nat.le_refl _
  | j + 1 => by
    have ih := inv T g j
    have sh := shrink (fj g j) (fun c => om6 _) (st T g j)
    show 6 ^ (j + 1) * (rest (fj g j) (best (fj g j) (st T g j)) (st T g j)).length ≤ 5 ^ (j + 1) * 6 ^ T
    calc 6 ^ (j + 1) * (rest (fj g j) (best (fj g j) (st T g j)) (st T g j)).length
        = 6 ^ j * (6 * (rest (fj g j) (best (fj g j) (st T g j)) (st T g j)).length) := by
          rw [Nat.pow_succ, idA]
      _ ≤ 6 ^ j * (5 * (st T g j).length) := Nat.mul_le_mul_left _ sh
      _ = 5 * (6 ^ j * (st T g j).length) := idB _ _
      _ ≤ 5 * (5 ^ j * 6 ^ T) := Nat.mul_le_mul_left _ ih
      _ = 5 ^ (j + 1) * 6 ^ T := by rw [Nat.pow_succ]; exact idC _ _

theorem mem_rest (f : List Nat -> Nat) (v : Nat) : forall (S : List (List Nat)) (c : List Nat),
    List.Mem c S -> List.Mem c (rest f v S) \/ f c = v
  | [], _, h => nomatch h
  | d :: S, c, h => by
    show List.Mem c (cond (Nat.beq (f d) v) (rest f v S) (d :: rest f v S)) \/ f c = v
    cases hb : Nat.beq (f d) v with
    | true =>
      cases h with
      | head => exact Or.inr (LibMod.beq_true hb)
      | tail _ h' => exact mem_rest f v S c h'
    | false =>
      cases h with
      | head => exact Or.inl (List.Mem.head _)
      | tail _ h' => cases mem_rest f v S c h' with
        | inl m => exact Or.inl (List.Mem.tail _ m)
        | inr e => exact Or.inr e

theorem cov (T : Nat) (g : Nat -> Nat -> Nat) (c : List Nat) (hc : List.Mem c (allC T)) : forall j : Nat,
    List.Mem c (st T g j) \/ exists i, i < j /\ fj g i c = aG T g i
  | 0 => Or.inl hc
  | j + 1 => match cov T g c hc j with
    | Or.inr ⟨i, hi, he⟩ => Or.inr ⟨i, Nat.lt_succ_of_lt hi, he⟩
    | Or.inl m => match mem_rest (fj g j) (best (fj g j) (st T g j)) (st T g j) c m with
      | Or.inl m' => Or.inl m'
      | Or.inr e => Or.inr ⟨j, Nat.lt_succ_self j, e⟩

theorem powadd (b m : Nat) : forall k : Nat, b ^ (m + k) = b ^ m * b ^ k
  | 0 => (Nat.mul_one _).symm
  | k + 1 => by
    show b ^ (m + k) * b = b ^ m * (b ^ k * b)
    rw [powadd b m k, mulAs]

theorem gap0 : 5 ^ 10 * 6 + 1 ≤ 6 ^ 10 := Nat.le_of_ble_eq_true rfl

/-- 5^(10(m+1)) 6^(m+1) < 6^(10(m+1)). -/
theorem gap : forall m : Nat, 5 ^ (10 * (m + 1)) * 6 ^ (m + 1) + 1 ≤ 6 ^ (10 * (m + 1))
  | 0 => gap0
  | m + 1 => by
    have ih := gap m
    have ea : 5 ^ (10 * (m + 1 + 1)) * 6 ^ (m + 1 + 1) = (5 ^ (10 * (m + 1)) * 6 ^ (m + 1)) * (5 ^ 10 * 6) := by
      rw [idF, powadd 5 _ 10, Nat.pow_succ 6 (m + 1)]; exact idD _ _ _ _
    have eb : 6 ^ (10 * (m + 1 + 1)) = 6 ^ (10 * (m + 1)) * 6 ^ 10 := by
      rw [idF, powadd 6 _ 10]
    rw [ea, eb]
    calc (5 ^ (10 * (m + 1)) * 6 ^ (m + 1)) * (5 ^ 10 * 6) + 1
        ≤ (5 ^ (10 * (m + 1)) * 6 ^ (m + 1)) * (5 ^ 10 * 6) + 1 +
          ((5 ^ (10 * (m + 1)) * 6 ^ (m + 1)) + 5 ^ 10 * 6) := Nat.le_add_right _ _
      _ = (5 ^ (10 * (m + 1)) * 6 ^ (m + 1) + 1) * (5 ^ 10 * 6 + 1) := idE _ _
      _ ≤ 6 ^ (10 * (m + 1)) * 6 ^ 10 := Nat.mul_le_mul ih gap0

theorem len0 (S : List (List Nat)) (B A : Nat) (h : B * S.length ≤ A) (hg : A + 1 ≤ B) : S.length = 0 := by
  cases hs : S.length with
  | zero => rfl
  | succ k =>
    rw [hs] at h
    have h1 : B ≤ B * (k + 1) := by
      show B ≤ B * k + B
      exact Nat.le_add_left _ _
    exact absurd (Nat.le_trans hg (Nat.le_trans h1 h)) (Nat.not_succ_le_self A)

theorem nz6 (x : Nat) (h : In6 x) : md 7 x ≠ 0 :=
  match h with
  | Or.inl e => by rw [e]; exact fun q => nomatch (q : (1 : Nat) = 0)
  | Or.inr (Or.inl e) => by rw [e]; exact fun q => nomatch (q : (2 : Nat) = 0)
  | Or.inr (Or.inr (Or.inl e)) => by rw [e]; exact fun q => nomatch (q : (3 : Nat) = 0)
  | Or.inr (Or.inr (Or.inr (Or.inl e))) => by rw [e]; exact fun q => nomatch (q : (4 : Nat) = 0)
  | Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e)))) => by rw [e]; exact fun q => nomatch (q : (5 : Nat) = 0)
  | Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e)))) => by rw [e]; exact fun q => nomatch (q : (6 : Nat) = 0)

theorem idG (v : Nat) : v + 6 * v = 7 * v := by lib_nat
theorem kill_eq (v : Nat) : E (v + 6 * v) 0 :=
  LibMod.md_zero_of_dvd p7 ⟨v, idG v⟩

theorem lt_or_ge' : forall a b : Nat, a < b \/ b ≤ a
  | 0, 0 => Or.inr (Nat.le_refl 0)
  | 0, _ + 1 => Or.inl (Nat.zero_lt_succ _)
  | _ + 1, 0 => Or.inr (Nat.zero_le _)
  | a + 1, b + 1 => match lt_or_ge' a b with
    | Or.inl h => Or.inl (Nat.succ_lt_succ h)
    | Or.inr h => Or.inr (Nat.succ_le_succ h)

theorem zsf_mono (t : Nat) (g : Nat -> Nat -> Nat) (N n : Nat) (h : N ≤ n) : ZSF t g n -> ZSF t g N := by
  induction h with
  | refl => exact id
  | step _ ih => exact fun hz => ih (zsf_le t g _ hz)

/-- **Linear Davenport bound for Z_6^(t+1)** (W59): a zero-sum free sequence of columns has length < 10(t+1). -/
theorem zsf_bound (t : Nat) (g : Nat -> Nat -> Nat) (n : Nat) (hz : ZSF (t + 1) g n) : n < 10 * (t + 1) := by
  cases lt_or_ge' n (10 * (t + 1)) with
  | inl h => exact h
  | inr h =>
    have hz' := zsf_mono (t + 1) g (10 * (t + 1)) n h hz
    have h0 : (st (t + 1) g (10 * (t + 1))).length = 0 :=
      len0 _ _ _ (inv (t + 1) g (10 * (t + 1))) (gap t)
    refine absurd (kill (t + 1) (10 * (t + 1)) g (aG (t + 1) g) hz' (fun j => nz6 _ (best_in _ _)) ?_) id
    intro c hc
    cases cov (t + 1) g c hc (10 * (t + 1)) with
    | inl m =>
      cases hs : st (t + 1) g (10 * (t + 1)) with
      | nil => rw [hs] at m; exact nomatch m
      | cons d S => rw [hs] at h0; exact Nat.noConfusion h0
    | inr q =>
      obtain ⟨i, hi, he⟩ := q
      refine ⟨i, hi, ?_⟩
      have e2 : om (dot c (g i)) = aG (t + 1) g i := he
      rw [e2]
      exact kill_eq _

end Found.Pnp2559

#print axioms Found.Pnp2559.om6r
#print axioms Found.Pnp2559.om6
#print axioms Found.Pnp2559.len_split
#print axioms Found.Pnp2559.one6
#print axioms Found.Pnp2559.sum6
#print axioms Found.Pnp2559.le_tot
#print axioms Found.Pnp2559.mx_ge
#print axioms Found.Pnp2559.mx_in
#print axioms Found.Pnp2559.i1
#print axioms Found.Pnp2559.i2
#print axioms Found.Pnp2559.i3
#print axioms Found.Pnp2559.i4
#print axioms Found.Pnp2559.i5
#print axioms Found.Pnp2559.i6
#print axioms Found.Pnp2559.best_in
#print axioms Found.Pnp2559.best_cnt
#print axioms Found.Pnp2559.add_le_cancel
#print axioms Found.Pnp2559.shrink
#print axioms Found.Pnp2559.idA
#print axioms Found.Pnp2559.mulAs
#print axioms Found.Pnp2559.idB
#print axioms Found.Pnp2559.idC
#print axioms Found.Pnp2559.idD
#print axioms Found.Pnp2559.idE
#print axioms Found.Pnp2559.idF
#print axioms Found.Pnp2559.inv
#print axioms Found.Pnp2559.mem_rest
#print axioms Found.Pnp2559.cov
#print axioms Found.Pnp2559.powadd
#print axioms Found.Pnp2559.gap0
#print axioms Found.Pnp2559.gap
#print axioms Found.Pnp2559.len0
#print axioms Found.Pnp2559.nz6
#print axioms Found.Pnp2559.idG
#print axioms Found.Pnp2559.kill_eq
#print axioms Found.Pnp2559.lt_or_ge'
#print axioms Found.Pnp2559.zsf_mono
#print axioms Found.Pnp2559.zsf_bound
