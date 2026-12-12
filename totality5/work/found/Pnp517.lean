/-
  T330 piece 517. found/Pnp517 -- the completion count of a partial assignment is the count of the
  consistent bit lists (route W, algorithmic side: Impagliazzo, Matthews and Paturi 2012, Section 3;
  the restriction of the last level splits the count over its fixed places).

  optG pre v is the partial assignment with the bits pre first and the vector v after. Appending a
  bit updates it at |pre| when the next place of v is a star (optG_none) and leaves it unchanged
  when the place is fixed to that bit (optG_some). By induction on |v| (cmp_splitB at a star,
  agreement at a fixed place), for P respecting pointwise equality
      cntB (consB v . && P . toF) (BL |v|) = cmp P |v| (get v)          (cmp_get).
    * optG, optG_none, optG_some, optG_len, optG_lt, ext_optG, len_snoc, cmp_gen, cmp_get.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp516

namespace Found.Pnp517

open Found.Pnp327 (upd)
open Found.Pnp329 (ext)
open Found.Pnp335 (Resp cmp b2n cmp_splitB upd_congr cmp_congr)
open Found.Pnp365 (get)
open Found.Pnp439 (BL)
open Found.Pnp478 (cntB bv)
open Found.Pnp480 (cnt_app cnt_map cnt_congr cnt_zero consB)
open Found.Pnp481 (toF)
open Found.Pnp507 (cmp_fixed ar1 bv_b2n)

/-- The bits pre first, then the vector v. -/
def optG : List Bool -> List (Option Bool) -> Nat -> Option Bool
  | [], v, w => get v w
  | x :: _, _, 0 => some x
  | _ :: pre, v, w + 1 => optG pre v w

theorem optG_none : forall (pre : List Bool) (b : Bool) (v : List (Option Bool)) (w : Nat),
    optG (pre ++ [b]) v w = upd (optG pre (none :: v)) pre.length b w
  | [], _, _, 0 => rfl
  | [], _, _, _ + 1 => rfl
  | _ :: _, _, _, 0 => rfl
  | _ :: pre, b, v, w + 1 => optG_none pre b v w

theorem optG_some : forall (pre : List Bool) (c : Bool) (v : List (Option Bool)) (w : Nat),
    optG (pre ++ [c]) v w = optG pre (some c :: v) w
  | [], _, _, 0 => rfl
  | [], _, _, _ + 1 => rfl
  | _ :: _, _, _, 0 => rfl
  | _ :: pre, c, v, w + 1 => optG_some pre c v w

theorem optG_len : forall (pre : List Bool) (v : List (Option Bool)), optG pre v pre.length = get v 0
  | [], _ => rfl
  | _ :: pre, v => optG_len pre v

theorem optG_lt (v : List (Option Bool)) : forall (pre : List Bool) (w : Nat), w < pre.length ->
    Exists fun b => optG pre v w = some b
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | x :: _, 0, _ => ⟨x, rfl⟩
  | _ :: xs, w + 1, h => optG_lt v xs w (Nat.lt_of_succ_lt_succ h)

theorem ext_optG : forall (pre : List Bool) (w : Nat), ext (optG pre []) w = toF pre w
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, w + 1 => ext_optG xs w

theorem len_snoc (pre : List Bool) (b : Bool) (m : Nat) : (pre ++ [b]).length + m = pre.length + (m + 1) := by
  rw [Found.Pnp368.len_app]
  exact ar1 pre.length m

theorem cmp_gen (P : (Nat -> Bool) -> Bool) (hP : Resp P) : forall (m : Nat) (pre : List Bool)
    (v : List (Option Bool)) (rho : Nat -> Option Bool), v.length = m -> (forall w, rho w = optG pre v w) ->
    cntB (fun as => consB v as && P (toF (pre ++ as))) (BL m) = cmp P (pre.length + m) rho
  | 0, pre, [], rho, _, h => by
    show bv (P (toF (pre ++ []))) + 0 = cmp P (pre.length + 0) rho
    rw [Found.Pnp364.app_nil', Nat.add_zero, Nat.add_zero, bv_b2n,
      cmp_fixed P pre.length rho (fun w hw => by rw [h w]; exact optG_lt [] pre w hw)]
    exact congrArg b2n (hP _ _ (fun w => by
      show toF pre w = (match rho w with | some b => b | none => false)
      rw [h w]
      exact (ext_optG pre w).symm))
  | 0, _, _ :: _, _, hv, _ => by cases hv
  | _ + 1, _, [], _, hv, _ => by cases hv
  | m + 1, pre, o :: v, rho, hv, h => by
    have hv' : v.length = m := Nat.succ.inj hv
    show cntB (fun as => consB (o :: v) as && P (toF (pre ++ as)))
        ((BL m).map (List.cons false) ++ (BL m).map (List.cons true)) = _
    rw [cnt_app, cnt_map, cnt_map]
    have app : forall (b : Bool) (a : List Bool), pre ++ b :: a = (pre ++ [b]) ++ a :=
      fun b a => (Found.Owf140.app_assoc' pre [b] a).symm
    cases o with
    | none =>
      have key : forall b : Bool,
          cntB (fun a => consB (none :: v) (b :: a) && P (toF (pre ++ b :: a))) (BL m) =
            cmp P (pre.length + (m + 1)) (upd rho pre.length b) := fun b => by
        have e1 : cntB (fun a => consB (none :: v) (b :: a) && P (toF (pre ++ b :: a))) (BL m) =
            cntB (fun a => consB v a && P (toF ((pre ++ [b]) ++ a))) (BL m) :=
          cnt_congr _ _ (BL m) (fun a _ => by
            show (consB v a && P (toF (pre ++ b :: a))) = _
            rw [app b a])
        rw [e1, cmp_gen P hP m (pre ++ [b]) v (upd rho pre.length b) hv'
          (fun w => (upd_congr rho (optG pre (none :: v)) h pre.length b w).trans (optG_none pre b v w).symm),
          len_snoc]
      show cntB (fun a => consB (none :: v) (false :: a) && P (toF (pre ++ false :: a))) (BL m) +
          cntB (fun a => consB (none :: v) (true :: a) && P (toF (pre ++ true :: a))) (BL m) = _
      rw [key false, key true]
      have hn : rho pre.length = none := (h pre.length).trans (optG_len pre (none :: v))
      exact (cmp_splitB P hP (pre.length + (m + 1)) rho pre.length hn
        (Nat.lt_add_of_pos_right (Nat.succ_pos m)) false).symm
    | some c =>
      have hit : cntB (fun a => consB v a && P (toF (pre ++ c :: a))) (BL m) =
          cmp P (pre.length + (m + 1)) rho := by
        have e1 : cntB (fun a => consB v a && P (toF (pre ++ c :: a))) (BL m) =
            cntB (fun a => consB v a && P (toF ((pre ++ [c]) ++ a))) (BL m) :=
          cnt_congr _ _ (BL m) (fun a _ => by
            show (consB v a && P (toF (pre ++ c :: a))) = _
            rw [app c a])
        rw [e1, cmp_gen P hP m (pre ++ [c]) v rho hv' (fun w => (h w).trans (optG_some pre c v w).symm),
          len_snoc]
      cases c with
      | false =>
        show cntB (fun a => consB v a && P (toF (pre ++ false :: a))) (BL m) +
            cntB (fun a => (false && consB v a) && P (toF (pre ++ true :: a))) (BL m) = _
        rw [cnt_zero (fun a => (false && consB v a) && P (toF (pre ++ true :: a))) (BL m) (fun _ _ => rfl),
          Nat.add_zero]
        exact hit
      | true =>
        show cntB (fun a => (false && consB v a) && P (toF (pre ++ false :: a))) (BL m) +
            cntB (fun a => consB v a && P (toF (pre ++ true :: a))) (BL m) = _
        rw [cnt_zero (fun a => (false && consB v a) && P (toF (pre ++ false :: a))) (BL m) (fun _ _ => rfl),
          Nat.zero_add]
        exact hit

/-- The completion count of get v is the count of the bit lists consistent with v. -/
theorem cmp_get (P : (Nat -> Bool) -> Bool) (hP : Resp P) (v : List (Option Bool)) :
    cntB (fun as => consB v as && P (toF as)) (BL v.length) = cmp P v.length (get v) := by
  have h : cntB (fun as => consB v as && P (toF as)) (BL v.length) = cmp P (0 + v.length) (get v) :=
    cmp_gen P hP v.length [] v (get v) rfl (fun _ => rfl)
  rw [Nat.zero_add] at h
  exact h

end Found.Pnp517

#print axioms Found.Pnp517.optG_none
#print axioms Found.Pnp517.optG_some
#print axioms Found.Pnp517.optG_len
#print axioms Found.Pnp517.optG_lt
#print axioms Found.Pnp517.ext_optG
#print axioms Found.Pnp517.len_snoc
#print axioms Found.Pnp517.cmp_gen
#print axioms Found.Pnp517.cmp_get
