/-
  T333 piece Mot68. found/Mot68 -- over a field, a vanishing resultant gives an identity of
  polynomials u f + v g = 0 (coefficientwise), with u of length n, v of length m + 1 and
  (u, v) /= 0.

  The coefficients of a product are the dependency of the shifted copies: coefficient k of u f is
  sum_r u_r (x^r f)_k (conv, from hg_succ, hg_zero). The Sylvester rows are x^r f for r < n and
  x^s g after (hrow_lt, hrow_ge), so for k < N coefficient k of u f + v g is the row dependency y =
  u ++ v of Mot66 applied to column k (mem_cols), hence 0; for k >= N every x^r f, x^s g has
  length at most N, so the coefficient is 0 as well (coef_len). Hence res_poly.
    * uc_coef, hg_succ, hg_zero, conv, hrow_lt, hrow_ge, coef_len, mem_cols, res_poly.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Mot67

namespace Found.Mot68

open DetChain (add_zero' mul_zero)
open Found.Mot1 (Fld)
open Found.Mot53 (uc hg hrow col cols res len_cols len_hg)
open Found.Mot57 (coef Ext)
open Found.Mot58 (addR scal mulR coef_add coef_scal)
open Found.Mot64 (nz)
open Found.Mot65 (sing)
open Found.Mot66 (dotR dot_congr dot_nil dot_zero rowdep)
open Found.Mot67 (dot_congr_lt dot_app split_n lcancel)

section
variable {R : Type} (F : Fld R)

theorem uc_coef : forall (l : List R) (i : Nat), uc F.toCRing l i = coef F.toCRing l i
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: l, i + 1 => uc_coef l i

theorem hg_succ (k : Nat) : forall (r : Nat) (f : List R),
    coef F.toCRing (hg F.toCRing f (r + 1)) (k + 1) = coef F.toCRing (hg F.toCRing f r) k
  | 0, _ => rfl
  | r + 1, f => hg_succ k r (F.zero :: f)

theorem hg_zero : forall (r : Nat) (f : List R), coef F.toCRing (hg F.toCRing f (r + 1)) 0 = F.zero
  | 0, _ => rfl
  | r + 1, f => hg_zero r (F.zero :: f)

/-- Coefficient k of u f is sum_r u_r (x^r f)_k. -/
theorem conv (f : List R) : forall (u : List R) (k : Nat),
    coef F.toCRing (mulR F.toCRing u f) k = dotR F u (fun r => coef F.toCRing (hg F.toCRing f r) k)
  | [], _ => rfl
  | b :: u, k => by
    show coef F.toCRing (addR F.toCRing (scal F.toCRing b f) (F.zero :: mulR F.toCRing u f)) k =
      F.add (F.mul b (coef F.toCRing f k)) (dotR F u (fun r => coef F.toCRing (hg F.toCRing f (r + 1)) k))
    rw [coef_add, coef_scal]
    apply congrArg (F.add (F.mul b (coef F.toCRing f k)))
    cases k with
    | zero =>
      show F.zero = _
      rw [dot_congr F u _ (fun _ => F.zero) (fun r => hg_zero F r f), dot_nil]
    | succ k =>
      show coef F.toCRing (mulR F.toCRing u f) k = _
      rw [conv f u k]
      exact dot_congr F u _ _ (fun r => (hg_succ F k r f).symm)

theorem hrow_lt (g : List R) : forall (n r : Nat) (f : List R), r < n -> hrow F.toCRing f g n r = hg F.toCRing f r
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _, _ => rfl
  | n + 1, r + 1, f, h => hrow_lt g n r (F.zero :: f) (Nat.lt_of_succ_lt_succ h)

theorem hrow_ge (g : List R) : forall (n s : Nat) (f : List R), hrow F.toCRing f g n (n + s) = hg F.toCRing g s
  | 0, s, _ => by
    rw [Nat.zero_add]
    rfl
  | n + 1, s, f => by
    rw [Nat.add_right_comm n 1 s]
    exact hrow_ge g n s (F.zero :: f)

theorem coef_len : forall (l : List R) (k : Nat), l.length <= k -> coef F.toCRing l k = F.zero
  | [], _, _ => rfl
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: l, k + 1, h => coef_len l k (Nat.le_of_succ_le_succ h)

theorem mem_cols (f g : List R) (n : Nat) : forall (N j i : Nat), i < N ->
    col F.toCRing f g n (j + i) ∈ cols F.toCRing f g n j N
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, _, 0, _ => List.Mem.head _
  | N + 1, j, i + 1, h => by
    have e : j + (i + 1) = (j + 1) + i := (Nat.succ_add j i).symm
    rw [e]
    exact List.Mem.tail _ (mem_cols f g n N (j + 1) i (Nat.lt_of_succ_lt_succ h))

/-- Res(f, g) = 0 gives the polynomial identity u f + v g = 0 with (u, v) /= 0. -/
theorem res_poly (f g : List R) (n m : Nat) (hf : f.length = m + 2) (hgl : g.length = n + 1)
    (h : res F.toCRing f g n (n + (m + 1)) = F.zero) :
    Exists fun u : List R => Exists fun v : List R => u.length = n /\ v.length = m + 1 /\ nz F (u ++ v) /\
      Ext F.toCRing (addR F.toCRing (mulR F.toCRing u f) (mulR F.toCRing v g)) [] := by
  have hcl := len_cols F.toCRing f g n (n + (m + 1)) 0
  have ⟨x, hxl, hxnz, hx⟩ := sing F (n + (m + 1)) _ hcl h
  have ⟨y, hyl, hynz, hy⟩ := rowdep F (n + (m + 1)) _ x hcl (hxl.trans hcl) hxnz hx
  have ⟨u, v, e, hu⟩ := split_n n y (by rw [hyl]; exact Nat.le_add_right n (m + 1))
  subst e
  have hv : v.length = m + 1 := by
    rw [DetN.len_app', hu] at hyl
    exact lcancel n _ _ hyl
  refine ⟨u, v, hu, hv, hynz, fun k => ?_⟩
  show coef F.toCRing (addR F.toCRing (mulR F.toCRing u f) (mulR F.toCRing v g)) k = F.zero
  rw [coef_add, conv F f u k, conv F g v k]
  cases Nat.lt_or_ge k (n + (m + 1)) with
  | inl hk =>
    have hc := hy _ (mem_cols F f g n (n + (m + 1)) 0 k hk)
    rw [Nat.zero_add] at hc
    rw [dot_app] at hc
    have e1 : dotR F u (col F.toCRing f g n k) = dotR F u (fun r => coef F.toCRing (hg F.toCRing f r) k) :=
      dot_congr_lt F u _ _ (fun r hr => by
        show uc F.toCRing (hrow F.toCRing f g n r) k = _
        rw [hrow_lt F g n r f (by rw [<- hu]; exact hr), uc_coef])
    have e2 : dotR F v (fun r => col F.toCRing f g n k (u.length + r)) = dotR F v (fun r => coef F.toCRing (hg F.toCRing g r) k) :=
      dot_congr F v _ _ (fun r => by
        show uc F.toCRing (hrow F.toCRing f g n (u.length + r)) k = _
        rw [hu, hrow_ge F g n r f, uc_coef])
    rw [e1, e2] at hc
    exact hc
  | inr hk =>
    have z1 : dotR F u (fun r => coef F.toCRing (hg F.toCRing f r) k) = F.zero :=
      dot_zero F u _ (fun r hr => coef_len F _ k (by
        rw [len_hg, hf]
        have hr' : r + 1 <= n := by rw [<- hu]; exact hr
        exact Nat.le_trans (Nat.le_of_eq (Nat.succ_add r (m + 1)).symm)
          (Nat.le_trans (Nat.add_le_add_right hr' (m + 1)) hk)))
    have z2 : dotR F v (fun r => coef F.toCRing (hg F.toCRing g r) k) = F.zero :=
      dot_zero F v _ (fun r hr => coef_len F _ k (by
        rw [len_hg, hgl]
        have hr' : r <= m := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hr (Nat.le_of_eq hv))
        have e : m + (n + 1) = n + (m + 1) := congrArg Nat.succ (Nat.add_comm m n)
        exact Nat.le_trans (Nat.add_le_add_right hr' (n + 1)) (Nat.le_trans (Nat.le_of_eq e) hk)))
    rw [z1, z2, F.zero_add]

end

end Found.Mot68

#print axioms Found.Mot68.uc_coef
#print axioms Found.Mot68.hg_succ
#print axioms Found.Mot68.hg_zero
#print axioms Found.Mot68.conv
#print axioms Found.Mot68.hrow_lt
#print axioms Found.Mot68.hrow_ge
#print axioms Found.Mot68.coef_len
#print axioms Found.Mot68.mem_cols
#print axioms Found.Mot68.res_poly
