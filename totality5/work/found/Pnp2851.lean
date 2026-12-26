/-
  T330 piece 2851. found/Pnp2851 -- H67 path (i), piece K6f-24b: tables as inputs of the deciding circuit.
  The truth table T of length 2^m lists the values in the order of LibAccRestrict.allBits m, and the point z sits at
  position idx z (Pnp2694.rdW_tab). Here: the point list allBits m is nonempty (ab_cons), has 2^m entries, and all
  its entries have length m (ab_len); reading the table as input x = asg T gives
  x (0 + idx z) = rdW T (idx z) (inp_tab); a table is rebuilt from its readings (tab_rec); for T = tabN m C o the
  circuit (C, o) votes rdW T (idx y) at every point (yes_votes); two Boolean functions agree on a list or differ at
  a listed point, by a finite search (agree_or); so a circuit whose table is not T differs from T at a point of
  allBits m (no_diff). These are the bridges from the gap-MCSP instances to the hypotheses of decide_par (Pnp2850).
    * ab_cons, mem_mapL, ab_len, pw_ge, inp_tab, rdW_app0, tk, dp, tk_dp, len_tk, len_dp, add_cancel,
      mapL_cg, tab_rec, yes_votes, agree_or, no_diff.
  CIC dependence: none.
-/
import found.Pnp2850
namespace Found.Pnp2851
set_option autoImplicit false
open Found.Pnp679 (rdW)
open Found.Pnp2512 (NG runN tabN)
open Found.Pnp2694 (idx)

theorem ab_cons : forall m, Exists fun y1 : List Bool => Exists fun ys : List (List Bool) => LibAccRestrict.allBits m = y1 :: ys
  | 0 => ⟨[], [], rfl⟩
  | m + 1 => by
    obtain ⟨a, r, h⟩ := ab_cons m
    refine ⟨false :: a, LibAccFqRounds.mapL (fun a => false :: a) r ++ LibAccFqRounds.mapL (fun a => true :: a) (LibAccRestrict.allBits m), ?_⟩
    show LibAccFqRounds.mapL _ (LibAccRestrict.allBits m) ++ _ = _
    rw [h]
    rfl

theorem mem_mapL (b : Bool) (m : Nat) (P : List (List Bool)) (hP : forall y, List.Mem y P -> y.length = m) :
    forall y, List.Mem y (LibAccFqRounds.mapL (fun a => b :: a) P) -> y.length = m + 1 := by
  induction P with
  | nil => intro y h; exact nomatch h
  | cons a P ih =>
    intro y h
    cases h with
    | head => exact congrArg (· + 1) (hP a (.head _))
    | tail _ h' => exact ih (fun y hy => hP y (.tail _ hy)) y h'

theorem ab_len : forall m (y : List Bool), List.Mem y (LibAccRestrict.allBits m) -> y.length = m
  | 0, y, h => by
    cases h with
    | head => rfl
    | tail _ h' => exact nomatch h'
  | m + 1, y, h => by
    cases Found.Pnp2691.mem_app_inv _ _ _ h with
    | inl h1 => exact mem_mapL false m _ (ab_len m) y h1
    | inr h2 => exact mem_mapL true m _ (ab_len m) y h2

theorem pw_ge : forall m, m + 1 ≤ 2 ^ (m + 1)
  | 0 => Nat.le_of_ble_eq_true rfl
  | m + 1 => by
    show m + 1 + 1 ≤ 2 ^ (m + 1) * 2
    rw [Nat.mul_two]
    exact Nat.add_le_add (pw_ge m) (Found.Pnp2845.pw_pos _)

theorem inp_tab (T : List Bool) (z : List Bool) : Found.Pnp191.asg T (0 + idx z) = rdW T (idx z) := by
  rw [Nat.zero_add]
  exact Found.Pnp1049.asg_rdW T (idx z)

theorem rdW_app0 (A B : List Bool) (i : Nat) (h : i < A.length) : rdW (A ++ B) i = rdW A i :=
  Found.Pnp679.nthW_app A B i h

def tk : Nat -> List Bool -> List Bool
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, b :: T => b :: tk n T

def dp : Nat -> List Bool -> List Bool
  | 0, T => T
  | _ + 1, [] => []
  | n + 1, _ :: T => dp n T

theorem tk_dp : forall (n : Nat) (T : List Bool), tk n T ++ dp n T = T
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, b :: T => congrArg (b :: ·) (tk_dp n T)

theorem len_tk : forall (n : Nat) (T : List Bool), n ≤ T.length -> (tk n T).length = n
  | 0, _, _ => rfl
  | _ + 1, [], h => absurd h (Nat.not_succ_le_zero _)
  | n + 1, _ :: T, h => congrArg (· + 1) (len_tk n T (Nat.le_of_succ_le_succ h))

theorem len_dp : forall (n : Nat) (T : List Bool), n ≤ T.length -> (dp n T).length + n = T.length
  | 0, _, _ => rfl
  | _ + 1, [], h => absurd h (Nat.not_succ_le_zero _)
  | n + 1, _ :: T, h => congrArg (· + 1) (len_dp n T (Nat.le_of_succ_le_succ h))

theorem add_cancel (a b : Nat) : forall n, a + n = b + n -> a = b
  | 0, h => h
  | n + 1, h => add_cancel a b n (Nat.succ.inj h)

theorem mapL_cg (f g : List Bool -> Bool) : forall P : List (List Bool), (forall y, List.Mem y P -> f y = g y) ->
    Found.Pnp2512.mapL f P = Found.Pnp2512.mapL g P
  | [], _ => rfl
  | a :: P, h => by
    show f a :: Found.Pnp2512.mapL f P = g a :: Found.Pnp2512.mapL g P
    rw [h a (.head _), mapL_cg f g P (fun y hy => h y (.tail _ hy))]

/-- **A table is rebuilt from its readings.** -/
theorem tab_rec : forall m (T : List Bool), T.length = 2 ^ m ->
    Found.Pnp2512.mapL (fun y => rdW T (idx y)) (LibAccRestrict.allBits m) = T
  | 0, [], h => Nat.noConfusion h
  | 0, [_], _ => rfl
  | 0, _ :: _ :: _, h => Nat.noConfusion (Nat.succ.inj h)
  | m + 1, T, h => by
    have h2 : T.length = 2 ^ m + 2 ^ m := by rw [h]; exact Nat.mul_two _
    have hle : 2 ^ m ≤ T.length := by rw [h2]; exact Nat.le_add_right _ _
    have hA : (tk (2 ^ m) T).length = 2 ^ m := len_tk _ T hle
    have hB : (dp (2 ^ m) T).length = 2 ^ m := add_cancel _ _ _ ((len_dp _ T hle).trans h2)
    have e : Found.Pnp2512.mapL (fun y => rdW T (idx y)) (LibAccRestrict.allBits (m + 1)) =
        Found.Pnp2512.mapL (fun a => rdW T (idx (false :: a))) (LibAccRestrict.allBits m) ++
        Found.Pnp2512.mapL (fun a => rdW T (idx (true :: a))) (LibAccRestrict.allBits m) := by
      show Found.Pnp2512.mapL _ (LibAccFqRounds.mapL _ (LibAccRestrict.allBits m) ++ LibAccFqRounds.mapL _ (LibAccRestrict.allBits m)) = _
      rw [Found.Pnp2694.mapL_app, Found.Pnp2694.mapL_comp, Found.Pnp2694.mapL_comp]
    rw [e]
    have eT := tk_dp (2 ^ m) T
    have e1 : Found.Pnp2512.mapL (fun a => rdW T (idx (false :: a))) (LibAccRestrict.allBits m) =
        Found.Pnp2512.mapL (fun y => rdW (tk (2 ^ m) T) (idx y)) (LibAccRestrict.allBits m) :=
      mapL_cg _ _ _ (fun y hy => by
        show rdW T (0 + idx y) = _
        rw [Nat.zero_add]
        have hi : idx y < (tk (2 ^ m) T).length := by
          rw [hA, <- ab_len m y hy]
          exact Found.Pnp2694.idx_lt y
        exact (congrArg (fun Z => rdW Z (idx y)) eT).symm.trans (rdW_app0 _ _ _ hi))
    have e2 : Found.Pnp2512.mapL (fun a => rdW T (idx (true :: a))) (LibAccRestrict.allBits m) =
        Found.Pnp2512.mapL (fun y => rdW (dp (2 ^ m) T) (idx y)) (LibAccRestrict.allBits m) :=
      mapL_cg _ _ _ (fun y hy => by
        show rdW T (2 ^ y.length + idx y) = _
        rw [ab_len m y hy, Nat.add_comm]
        have q := Found.Pnp2693.rdW_shift (tk (2 ^ m) T) (dp (2 ^ m) T) (idx y)
        rw [hA, eT] at q
        exact q)
    rw [e1, e2, tab_rec m _ hA, tab_rec m _ hB]
    exact eT

/-- **The circuit with table T votes T at every point.** -/
theorem yes_votes (m : Nat) (C : List NG) (o : Nat) (y : List Bool) (hy : y.length = m) :
    Found.Pnp2600.votes y (C, o) = rdW (tabN m C o) (idx y) :=
  (Found.Pnp2694.rdW_tab m (fun x => rdW (runN x C) o) y hy).symm

/-- **Two Boolean functions agree on a list or differ at a listed point.** -/
theorem agree_or (g h : List Bool -> Bool) : forall P : List (List Bool),
    Or (forall y, List.Mem y P -> g y = h y) (Exists fun y => List.Mem y P /\ Not (g y = h y))
  | [] => Or.inl (fun _ h => nomatch h)
  | a :: P => by
    cases e : Found.Pnp2512.beqB (g a) (h a) with
    | false =>
      refine Or.inr ⟨a, .head _, fun q => ?_⟩
      rw [q] at e
      cases hh : h a <;> rw [hh] at e <;> exact nomatch e
    | true =>
      have q : g a = h a := by
        cases ga : g a <;> cases ha : h a <;> rw [ga, ha] at e <;> first | rfl | exact nomatch e
      cases agree_or g h P with
      | inl hl => exact Or.inl (fun y hy => by
          cases hy with
          | head => exact q
          | tail _ h' => exact hl y h')
      | inr hr => obtain ⟨y, hy, hn⟩ := hr; exact Or.inr ⟨y, .tail _ hy, hn⟩

/-- **A circuit whose table is not T differs from T at a point.** -/
theorem no_diff (m : Nat) (T : List Bool) (hT : T.length = 2 ^ m) (C : List NG) (o : Nat) (hne : Not (tabN m C o = T)) :
    Exists fun y => List.Mem y (LibAccRestrict.allBits m) /\ Not (rdW (runN y C) o = rdW T (idx y)) := by
  cases agree_or (fun y => rdW (runN y C) o) (fun y => rdW T (idx y)) (LibAccRestrict.allBits m) with
  | inr hr => exact hr
  | inl hl =>
    apply False.elim (hne _)
    show Found.Pnp2512.mapL (fun x => rdW (runN x C) o) (LibAccRestrict.allBits m) = T
    rw [mapL_cg _ _ _ hl]
    exact tab_rec m T hT

end Found.Pnp2851

#print axioms Found.Pnp2851.ab_cons
#print axioms Found.Pnp2851.mem_mapL
#print axioms Found.Pnp2851.ab_len
#print axioms Found.Pnp2851.pw_ge
#print axioms Found.Pnp2851.inp_tab
#print axioms Found.Pnp2851.rdW_app0
#print axioms Found.Pnp2851.tk_dp
#print axioms Found.Pnp2851.len_tk
#print axioms Found.Pnp2851.len_dp
#print axioms Found.Pnp2851.add_cancel
#print axioms Found.Pnp2851.mapL_cg
#print axioms Found.Pnp2851.tab_rec
#print axioms Found.Pnp2851.yes_votes
#print axioms Found.Pnp2851.agree_or
#print axioms Found.Pnp2851.no_diff
