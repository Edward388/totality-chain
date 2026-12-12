/-
  T330 piece 725. found/Pnp725 -- the reversed input as circuit variables, and the layout bit that
  reads one tape track (route (a)-3, step (a3-2): the input layer of the circuit).

  With subR (structural, n = d + 1 + subR n d for d < n) bit d of the reversed list rv l is bit
  subR |l| d of l (nth_rv). So rvF n d, the input variable subR n d (or false when d >= n), has as
  value bit d of rv l whenever the circuit input x agrees with l (rvF_val). In the cell layout of a
  multi-track machine (Pnp43.cellK) track i0 + 1 is read only by bit m + i0 + 2 (cellK_ne): two cells
  that differ only on that track agree on every other layout bit.
    * subR, rvF; subR_spec, nthd_app_l, nthd_app_r, nth_rv, rvF_val (with nthd_ge), pick_ne, cellK_ne.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp722

namespace Found.Pnp725

open Found.Pnp7 (nthd)
open Found.Pnp52 (rv rv_len)
open Found.Pnp314 (FmV evV)
open Found.Pnp43 (TMk pick cellK)

/-- n - 1 - d by structural recursion. -/
def subR : Nat -> Nat -> Nat
  | 0, _ => 0
  | n + 1, 0 => n
  | n + 1, d + 1 => subR n d

theorem subR_spec : forall n d, d < n -> n = d + 1 + subR n d
  | 0, d, h => absurd h (Nat.not_lt_zero d)
  | n + 1, 0, _ => by show n + 1 = 0 + 1 + n; rw [Nat.zero_add, Nat.add_comm]
  | n + 1, d + 1, h => by
    show n + 1 = d + 1 + 1 + subR n d
    rw [Nat.add_right_comm (d + 1) 1]
    exact congrArg Nat.succ (subR_spec n d (Nat.lt_of_succ_lt_succ h))

theorem nthd_app_l : forall (A B : List Bool) (i : Nat), i < A.length -> nthd (A ++ B) i = nthd A i
  | [], _, i, h => absurd h (Nat.not_lt_zero i)
  | _ :: _, _, 0, _ => rfl
  | _ :: A, B, i + 1, h => nthd_app_l A B i (Nat.lt_of_succ_lt_succ h)

theorem nthd_app_r : forall (A B : List Bool) (i : Nat), nthd (A ++ B) (A.length + i) = nthd B i
  | [], B, i => by show nthd B (0 + i) = nthd B i; rw [Nat.zero_add]
  | _ :: A, B, i => by
    show nthd (_ :: (A ++ B)) (A.length + 1 + i) = nthd B i
    rw [Nat.add_right_comm A.length 1 i]
    exact nthd_app_r A B i

/-- Bit d of the reversed list is bit e of the list when |l| = d + 1 + e. -/
theorem nth_rv : forall (l : List Bool) (d e : Nat), l.length = d + 1 + e -> nthd (rv l) d = nthd l e
  | [], d, e, h => by
    have q : 0 = d + 1 + e := h
    rw [Nat.add_right_comm] at q
    exact Nat.noConfusion q
  | a :: l, d, e, h => by
    show nthd (rv l ++ [a]) d = nthd (a :: l) e
    have hl : l.length + 1 = d + 1 + e := h
    cases e with
    | zero =>
      have e1 : l.length = d := Nat.succ.inj hl
      have e2 : d = (rv l).length + 0 := by show d = (rv l).length; rw [rv_len, e1]
      rw [e2, nthd_app_r]
      rfl
    | succ e =>
      have e1 : l.length = d + 1 + e := by
        have q : l.length + 1 = d + 1 + e + 1 := hl
        exact Nat.succ.inj q
      have hd : d < (rv l).length := by
        rw [rv_len, e1, Nat.add_assoc]
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_self d) (Nat.add_le_add_left (Nat.le_add_right 1 e) d)
      rw [nthd_app_l _ _ d hd]
      exact nth_rv l d e e1

/-- Bit d of the reversed input of length n as a formula on the inputs. -/
def rvF (n d : Nat) : FmV (Sum Nat Nat) :=
  match Nat.blt d n with
  | true => .var (.inl (subR n d))
  | false => .cst false

theorem rvF_val (l : List Bool) (a : Sum Nat Nat -> Bool) (hx : forall i, a (.inl i) = nthd l i) (d : Nat) :
    evV a (rvF l.length d) = nthd (rv l) d := by
  show evV a (match Nat.blt d l.length with
    | true => .var (.inl (subR l.length d))
    | false => .cst false) = _
  cases e : Nat.blt d l.length with
  | true =>
    have hd := Nat.le_of_ble_eq_true e
    show a (.inl (subR l.length d)) = _
    rw [hx, nth_rv l d _ (subR_spec l.length d hd)]
  | false =>
    show false = nthd (rv l) d
    have hd : l.length <= d := by
      cases Nat.lt_or_ge d l.length with
      | inl hl =>
        have q : Nat.blt d l.length = true := Nat.ble_eq_true_of_le hl
        rw [e] at q; exact Bool.noConfusion q
      | inr hg => exact hg
    have q : (rv l).length <= d := by rw [rv_len]; exact hd
    exact (nthd_ge (rv l) d q).symm
where
  nthd_ge : forall (L : List Bool) (d : Nat), L.length <= d -> nthd L d = false
    | [], _, _ => rfl
    | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
    | _ :: L, d + 1, h => nthd_ge L d (Nat.le_of_succ_le_succ h)

/-- pick reads g at i0 only at m + i0. -/
theorem pick_ne : forall (m b i0 : Nat) (f g g' : Nat -> Bool), (forall i, Not (i = i0) -> g i = g' i) ->
    Not (b = m + i0) -> pick m b f g = pick m b f g'
  | 0, b, i0, _, _, _, hg, hb => hg b (fun e => hb (by rw [Nat.zero_add]; exact e))
  | _ + 1, 0, _, _, _, _, _, _ => rfl
  | m + 1, b + 1, i0, f, g, g', hg, hb =>
    pick_ne m b i0 (fun j => f (j + 1)) g g' hg (fun e => hb (by rw [e, Nat.add_right_comm]))

/-- Track i0 + 1 enters the layout only at bit m + i0 + 2. -/
theorem cellK_ne (M : TMk) (h : Bool) (q : List Bool) (s s' : Nat -> Bool) (i0 : Nat)
    (hs : forall i, Not (i = i0 + 1) -> s i = s' i) (b : Nat) (hb : Not (b = M.m + i0 + 2)) :
    cellK M h q s b = cellK M h q s' b := by
  cases b with
  | zero => exact hs 0 (fun e => Nat.noConfusion e)
  | succ b =>
    cases b with
    | zero => rfl
    | succ b =>
      show pick M.m b _ (fun i => s (i + 1)) = pick M.m b _ (fun i => s' (i + 1))
      exact pick_ne M.m b i0 _ _ _ (fun i hi => hs (i + 1) (fun e => hi (Nat.succ.inj e)))
        (fun e => hb (by rw [e]))

end Found.Pnp725

#print axioms Found.Pnp725.subR_spec
#print axioms Found.Pnp725.nthd_app_l
#print axioms Found.Pnp725.nthd_app_r
#print axioms Found.Pnp725.nth_rv
#print axioms Found.Pnp725.rvF_val
#print axioms Found.Pnp725.pick_ne
#print axioms Found.Pnp725.cellK_ne
#print axioms Found.Pnp725.rvF_val.nthd_ge
