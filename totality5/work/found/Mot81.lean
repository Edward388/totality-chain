/-
  T333 piece Mot81. found/Mot81 -- if both top coefficients vanish, the resultant vanishes; with
  Mot53 res_root and Mot80 res_cases this gives the projective form of one-variable elimination:
  over an algebraically closed field, Res(f, g) = 0 iff f and g have a common root or both top
  coefficients vanish (a common zero in P^1, possibly at infinity).

  The last column (index n + m) of the Sylvester matrix reads, in row r < n (x^r f), the
  coefficient f_j with j + r = n + m, so j >= m + 1: f_(m+1) = 0 or beyond the length; in row
  r = s + n < N (x^s g), the coefficient g_j with j + s = n + m and s <= m, so j >= n: g_n = 0 or
  beyond the length (last_col). The columns split as the first N - 1 and the last (cols_snoc), and
  a zero column gives determinant 0 (DetN.det_zero_col).
    * le_cancel, uc_eq, uc_big, uc_hg, hrow_f, top_or_big, cols_snoc, last_col, res_top,
      proj_iff.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Mot80

namespace Found.Mot81

open DetChain (CRing)
open Found.Mot1 (Fld)
open Found.Mot53 (uc evalU hg hrow col cols res hrow_g len_cols le_ex res_root)
open Found.Mot57 (coef)
open Found.Mot80 (res_cases)

theorem le_cancel (a b : Nat) : forall c, a + c <= b + c -> a <= b
  | 0, h => h
  | c + 1, h => le_cancel a b c (Nat.le_of_succ_le_succ h)

section
variable {R : Type} (K : CRing R)

theorem uc_eq : forall (l : List R) (k : Nat), uc K l k = coef K l k
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: l, k + 1 => uc_eq l k

theorem uc_big : forall (l : List R) (k : Nat), l.length <= k -> uc K l k = K.zero
  | [], _, _ => rfl
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: l, k + 1, h => uc_big l k (Nat.le_of_succ_le_succ h)

theorem uc_hg : forall (r : Nat) (l : List R) (k : Nat), (forall j, j + r = k -> uc K l j = K.zero) ->
    uc K (hg K l r) k = K.zero
  | 0, _, k, h => h k rfl
  | r + 1, l, k, h => uc_hg r (K.zero :: l) k (fun j hj => by
      cases j with
      | zero => rfl
      | succ j' => exact h j' ((Nat.succ_add j' r).symm.trans hj))

theorem hrow_f (g : List R) : forall (n r : Nat) (f : List R), r < n -> hrow K f g n r = hg K f r
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _, _ => rfl
  | n + 1, r + 1, f, h => hrow_f g n r (K.zero :: f) (Nat.lt_of_succ_lt_succ h)

/-- A coefficient at index >= d + 1 of a list of length d + 1 with top coefficient 0 is 0. -/
theorem top_or_big (l : List R) (d j : Nat) (hl : l.length = d + 1) (ht : coef K l d = K.zero) (hj : d <= j) :
    uc K l j = K.zero := by
  have ⟨s, e⟩ := le_ex d j hj
  rw [e]
  cases s with
  | zero => rw [Nat.zero_add, uc_eq]; exact ht
  | succ s => exact uc_big K l _ (by rw [hl, Nat.succ_add]; exact Nat.succ_le_succ (Nat.le_add_left d s))

theorem cols_snoc (f g : List R) (n : Nat) : forall N k, cols K f g n k (N + 1) = cols K f g n k N ++ [col K f g n (k + N)]
  | 0, _ => rfl
  | N + 1, k => by
    show col K f g n k :: cols K f g n (k + 1) (N + 1) = col K f g n k :: (cols K f g n (k + 1) N ++ [col K f g n (k + (N + 1))])
    rw [cols_snoc f g n N (k + 1), Nat.succ_add]
    rfl

theorem last_col (f g : List R) (n m : Nat) (hf : f.length = m + 2) (hgl : g.length = n + 1)
    (tf : coef K f (m + 1) = K.zero) (tg : coef K g n = K.zero) :
    forall r, r < n + (m + 1) -> col K f g n (n + m) r = K.zero := fun r hr => by
  show uc K (hrow K f g n r) (n + m) = K.zero
  cases Nat.lt_or_ge r n with
  | inl h =>
    rw [hrow_f K g n r f h]
    exact uc_hg K r f (n + m) (fun j hj => top_or_big K f (m + 1) j hf tf
      (le_cancel _ _ r (by
        rw [hj, Nat.add_comm n m, Nat.succ_add]
        exact Nat.add_le_add_left h m)))
  | inr h =>
    have ⟨s, e⟩ := le_ex n r h
    rw [e, hrow_g]
    have hs : s <= m := by
      rw [e, Nat.add_comm s n] at hr
      exact Nat.le_of_lt_succ (Found.Mot53.lt_cancel s (m + 1) 0 (Nat.lt_of_add_lt_add_left hr))
    exact uc_hg K s g (n + m) (fun j hj => top_or_big K g n j hgl tg
      (le_cancel _ _ m (by
        rw [Nat.add_comm n m]
        exact Nat.le_trans (Nat.le_of_eq (Nat.add_comm m n)) (by rw [<- hj]; exact Nat.add_le_add_left hs j))))

/-- Both top coefficients zero: the resultant is zero. -/
theorem res_top (f g : List R) (n m : Nat) (hf : f.length = m + 2) (hgl : g.length = n + 1)
    (tf : coef K f (m + 1) = K.zero) (tg : coef K g n = K.zero) : res K f g n (n + (m + 1)) = K.zero := by
  show DetN.det K (n + (m + 1)) (cols K f g n 0 (n + m + 1)) = K.zero
  have e := cols_snoc K f g n (n + m) 0
  have hl := len_cols K f g n (n + m + 1) 0
  rw [e] at hl
  rw [e]
  have hz : forall r, r < n + (m + 1) -> col K f g n (0 + (n + m)) r = K.zero := by
    rw [Nat.zero_add]
    exact last_col K f g n m hf hgl tf tg
  exact DetN.det_zero_col K (n + (m + 1)) _ [] _ hl hz

end

section
variable {R : Type} (F : Fld R)

/-- Projective one-variable elimination. -/
theorem proj_iff (closed : forall (h : List R) (k : Nat), (coef F.toCRing h (k + 1) = F.zero -> False) ->
      Exists fun a => evalU F.toCRing a h = F.zero)
    (f g : List R) (n m : Nat) (hf : f.length = m + 2) (hgl : g.length = n + 1) :
    res F.toCRing f g n (n + (m + 1)) = F.zero <->
      ((Exists fun a => evalU F.toCRing a f = F.zero /\ evalU F.toCRing a g = F.zero) \/
        (coef F.toCRing f (m + 1) = F.zero /\ coef F.toCRing g n = F.zero)) :=
  ⟨res_cases F closed f g n m hf hgl, fun h => match h with
    | Or.inl ⟨a, ha, hb⟩ => res_root F a f g n m hf hgl ha hb
    | Or.inr ⟨t1, t2⟩ => res_top F.toCRing f g n m hf hgl t1 t2⟩

end

end Found.Mot81

#print axioms Found.Mot81.le_cancel
#print axioms Found.Mot81.uc_eq
#print axioms Found.Mot81.uc_big
#print axioms Found.Mot81.uc_hg
#print axioms Found.Mot81.hrow_f
#print axioms Found.Mot81.top_or_big
#print axioms Found.Mot81.cols_snoc
#print axioms Found.Mot81.last_col
#print axioms Found.Mot81.res_top
#print axioms Found.Mot81.proj_iff
