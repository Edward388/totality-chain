/-
  T330 piece 2243. found/Pnp2243 -- the step windows of a machine tableau as a Boolean-indexed clause
  family (gap reduction, window 5 side).

  An index y = addr(t, j, b) ++ p (p of 3k bits) names the window clause "the neighbourhood of cell j at time
  t differs from p, or bit b of cell j at time t + 1 is delta p b"; fields out of range are replaced by
  (0, 0, 0) (fix). Literal i < 3k has sign !p_i and reads the i-th neighbourhood variable, literal 3k has sign
  delta p b and reads (t + 1, (j, b)); a literal reads the table tb at the reversed address of its variable,
  so the assignment seen is S tb v = tb (pk L (addr v)). With T, W, k positive and T, W, k at most the field
  ranges: every indexed clause is satisfied by tb exactly when S tb satisfies the step condition of the
  tableau (win_yes, win_no). Combined with Pnp2241 (fam_cube) the family polynomial vanishes on the Boolean
  cube exactly when the table follows the machine.
    * nthV, nth_mapv, eqP_ex, ble_ss, fix, fix_lt, fix_id, len_dr, fld, varI, sgnI, posI, S, satI_of, satI_ex,
      win_yes, win_no.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2242

namespace Found.Pnp2243

set_option autoImplicit false

open Found.Pnp8 (pol eqP mapv beqB pol_neq beqB_refl beqB_eq pol_self pol_eq eqP_eq length_mapv)
open Found.Pnp9 (V nbV length_nbV Steps)
open Found.Pnp2217 (nthB)
open Found.Pnp2241 (genL satI)
open Found.Pnp2242 (tkL drL tk_app dr_app addr len_addr dec dec_addr pk len_app')

def nthV : List V -> Nat -> V
  | [], _ => (0, (0, 0))
  | v :: _, 0 => v
  | _ :: l, i + 1 => nthV l i

theorem nth_mapv (s : V -> Bool) : forall (ys : List V) (i : Nat), i < ys.length -> nthB (mapv s ys) i = s (nthV ys i)
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: ys, i + 1, h => nth_mapv s ys i (Nat.lt_of_succ_lt_succ h)

theorem eqP_ex : forall (L p : List Bool), L.length = p.length -> eqP L p = false ->
    Exists fun i => i < L.length /\ Not (nthB L i = nthB p i)
  | [], _, _, h => Bool.noConfusion h
  | _ :: _, [], hl, _ => Nat.noConfusion hl
  | a :: as, b :: bs, hl, h => by
    cases hb : beqB a b with
    | false =>
      refine Exists.intro 0 (And.intro (Nat.zero_lt_succ _) (fun e => ?_))
      have e' : a = b := e
      rw [e', beqB_refl] at hb
      exact Bool.noConfusion hb
    | true =>
      have h' : (beqB a b && eqP as bs) = false := h
      rw [hb] at h'
      have ⟨i, hi, hn⟩ := eqP_ex as bs (Nat.succ.inj hl) h'
      exact Exists.intro (i + 1) (And.intro (Nat.succ_lt_succ hi) hn)

theorem ble_ss : forall n : Nat, Nat.ble (n + 1) n = false
  | 0 => rfl
  | n + 1 => ble_ss n

theorem band_l {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with
  | true => rfl
  | false => exact Bool.noConfusion h

theorem band_r {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with
  | true => exact h
  | false => exact Bool.noConfusion h

/-- Replace an out-of-range triple by (0, 0, 0). -/
def fix (T W k : Nat) (v : V) : V :=
  cond (Nat.ble (v.1 + 1) T && (Nat.ble (v.2.1 + 1) W && Nat.ble (v.2.2 + 1) k)) v (0, (0, 0))

theorem fix_lt (T W k : Nat) (hT : 0 < T) (hW : 0 < W) (hk : 0 < k) (v : V) :
    (fix T W k v).1 < T /\ (fix T W k v).2.1 < W /\ (fix T W k v).2.2 < k := by
  unfold fix
  cases hc : (Nat.ble (v.1 + 1) T && (Nat.ble (v.2.1 + 1) W && Nat.ble (v.2.2 + 1) k)) with
  | true =>
    exact And.intro (Nat.le_of_ble_eq_true (band_l hc))
      (And.intro (Nat.le_of_ble_eq_true (band_l (band_r hc))) (Nat.le_of_ble_eq_true (band_r (band_r hc))))
  | false => exact And.intro hT (And.intro hW hk)

theorem fix_id (T W k : Nat) (v : V) (ht : v.1 < T) (hj : v.2.1 < W) (hb : v.2.2 < k) : fix T W k v = v := by
  unfold fix
  rw [Nat.ble_eq_true_of_le ht, Nat.ble_eq_true_of_le hj, Nat.ble_eq_true_of_le hb]
  rfl

theorem len_dr : forall (n w : Nat) (y : List Bool), y.length = n + w -> (drL n y).length = w
  | 0, w, y, h => by rw [Nat.zero_add] at h; exact h
  | n + 1, w, [], h => by rw [Nat.add_right_comm] at h; exact Nat.noConfusion h
  | n + 1, w, _ :: y, h => by
    rw [Nat.add_right_comm] at h
    exact len_dr n w y (Nat.succ.inj h)

variable (delta : List Bool -> Nat -> Bool) (LT LW LK k W T : Nat)

/-- The decoded (and fixed) triple of an index. -/
def fld (y : List Bool) : V := fix T W k (dec LT LW (tkL (LT + (LW + LK)) y))

/-- The variable read by literal i. -/
def varI (i : Nat) (y : List Bool) : V :=
  cond (Nat.ble (i + 1) (k + (k + k)))
    (nthV (nbV k W (fld LT LW LK k W T y).1 (fld LT LW LK k W T y).2.1) i)
    ((fld LT LW LK k W T y).1 + 1, ((fld LT LW LK k W T y).2.1, (fld LT LW LK k W T y).2.2))

/-- The sign of literal i. -/
def sgnI (i : Nat) (y : List Bool) : Bool :=
  cond (Nat.ble (i + 1) (k + (k + k))) (!nthB (drL (LT + (LW + LK)) y) i)
    (delta (drL (LT + (LW + LK)) y) (fld LT LW LK k W T y).2.2)

/-- Position bit j of literal i. -/
def posI (i j : Nat) (y : List Bool) : Bool := nthB (addr LT LW LK (varI LT LW LK k W T i y)) j

/-- The assignment the table gives to the tableau variables. -/
def S (tb : List Bool -> Bool) (v : V) : Bool := tb (pk (LT + (LW + LK)) (addr LT LW LK v))

theorem satI_of (L : Nat) (sgn : Nat -> List Bool -> Bool) (pos : Nat -> Nat -> List Bool -> Bool) (tb : List Bool -> Bool)
    (y : List Bool) (i : Nat) (hi : pol (sgn i y) (tb (genL L (fun j => pos i j y))) = true) :
    forall c, i < c -> satI L sgn pos tb y c = true
  | 0, h => absurd h (Nat.not_lt_zero _)
  | c + 1, h => by
    show (pol (sgn c y) (tb (genL L (fun j => pos c j y))) || satI L sgn pos tb y c) = true
    cases Nat.lt_or_ge i c with
    | inl l => rw [satI_of L sgn pos tb y i hi c l, Bool.or_true]
    | inr g =>
      have e : i = c := Nat.le_antisymm (Nat.le_of_lt_succ h) g
      rw [<- e, hi]
      rfl

theorem satI_ex (L : Nat) (sgn : Nat -> List Bool -> Bool) (pos : Nat -> Nat -> List Bool -> Bool) (tb : List Bool -> Bool)
    (y : List Bool) : forall c, satI L sgn pos tb y c = true ->
    Exists fun i => i < c /\ pol (sgn i y) (tb (genL L (fun j => pos i j y))) = true
  | 0, h => Bool.noConfusion h
  | c + 1, h => by
    have h' : (pol (sgn c y) (tb (genL L (fun j => pos c j y))) || satI L sgn pos tb y c) = true := h
    cases hc : pol (sgn c y) (tb (genL L (fun j => pos c j y))) with
    | true => exact Exists.intro c (And.intro (Nat.lt_succ_self c) hc)
    | false =>
      rw [hc] at h'
      have ⟨i, hi, hl⟩ := satI_ex L sgn pos tb y c h'
      exact Exists.intro i (And.intro (Nat.lt_trans hi (Nat.lt_succ_self c)) hl)

/-- Completeness: a table following the machine satisfies every indexed clause. -/
theorem win_yes (hT : 0 < T) (hW : 0 < W) (hk : 0 < k) (tb : List Bool -> Bool)
    (hs : Steps (S LT LW LK tb) delta k W T) (y : List Bool) (hy : y.length = LT + (LW + LK) + (k + (k + k))) :
    satI (LT + (LW + LK)) (sgnI delta LT LW LK k W T) (posI LT LW LK k W T) tb y (k + (k + k) + 1) = true := by
  have hb := fix_lt T W k hT hW hk (dec LT LW (tkL (LT + (LW + LK)) y))
  generalize hv : fld LT LW LK k W T y = v at *
  have hv' : fix T W k (dec LT LW (tkL (LT + (LW + LK)) y)) = v := hv
  rw [hv'] at hb
  have hst := hs v.1 hb.1 v.2.1 hb.2.1 v.2.2 hb.2.2
  have hp : (drL (LT + (LW + LK)) y).length = k + (k + k) := len_dr _ _ y hy
  have hlen : (mapv (S LT LW LK tb) (nbV k W v.1 v.2.1)).length = (drL (LT + (LW + LK)) y).length := by
    rw [length_mapv, length_nbV, hp]
  cases hq : eqP (mapv (S LT LW LK tb) (nbV k W v.1 v.2.1)) (drL (LT + (LW + LK)) y) with
  | true =>
    have he := eqP_eq _ _ hq hlen
    apply satI_of _ _ _ tb y (k + (k + k)) _ _ (Nat.lt_succ_self _)
    show pol (sgnI delta LT LW LK k W T (k + (k + k)) y) (S LT LW LK tb (varI LT LW LK k W T (k + (k + k)) y)) = true
    unfold sgnI varI
    rw [ble_ss, hv]
    show pol (delta (drL (LT + (LW + LK)) y) v.2.2) (S LT LW LK tb (v.1 + 1, (v.2.1, v.2.2))) = true
    rw [hst, he]
    exact pol_self _
  | false =>
    have ⟨i, hi, hn⟩ := eqP_ex _ _ hlen hq
    have hi3 : i < k + (k + k) := by rw [length_mapv, length_nbV] at hi; exact hi
    apply satI_of _ _ _ tb y i _ _ (Nat.lt_trans hi3 (Nat.lt_succ_self _))
    show pol (sgnI delta LT LW LK k W T i y) (S LT LW LK tb (varI LT LW LK k W T i y)) = true
    unfold sgnI varI
    rw [Nat.ble_eq_true_of_le hi3, hv]
    show pol (!nthB (drL (LT + (LW + LK)) y) i) (S LT LW LK tb (nthV (nbV k W v.1 v.2.1) i)) = true
    rw [pol_neq]
    have hm := nth_mapv (S LT LW LK tb) (nbV k W v.1 v.2.1) i (by rw [length_nbV]; exact hi3)
    rw [hm] at hn
    cases hbq : beqB (S LT LW LK tb (nthV (nbV k W v.1 v.2.1) i)) (nthB (drL (LT + (LW + LK)) y) i) with
    | false => rfl
    | true => exact absurd (beqB_eq _ _ hbq) hn

/-- Soundness: a table satisfying every indexed clause follows the machine. -/
theorem win_no (hT : T <= 2 ^ LT) (hW : W <= 2 ^ LW) (hk : k <= 2 ^ LK) (tb : List Bool -> Bool)
    (h : forall y : List Bool, y.length = LT + (LW + LK) + (k + (k + k)) ->
      satI (LT + (LW + LK)) (sgnI delta LT LW LK k W T) (posI LT LW LK k W T) tb y (k + (k + k) + 1) = true) :
    Steps (S LT LW LK tb) delta k W T := by
  intro t ht j hj b hb
  have hy : (addr LT LW LK (t, (j, b)) ++ mapv (S LT LW LK tb) (nbV k W t j)).length =
      LT + (LW + LK) + (k + (k + k)) := by
    rw [len_app', len_addr, length_mapv, length_nbV]
  have ⟨i, _, hl⟩ := satI_ex _ _ _ tb _ _ (h _ hy)
  have htk : tkL (LT + (LW + LK)) (addr LT LW LK (t, (j, b)) ++ mapv (S LT LW LK tb) (nbV k W t j)) = addr LT LW LK (t, (j, b)) := by
    have r := tk_app (mapv (S LT LW LK tb) (nbV k W t j)) (addr LT LW LK (t, (j, b)))
    rw [len_addr] at r
    exact r
  have hdr : drL (LT + (LW + LK)) (addr LT LW LK (t, (j, b)) ++ mapv (S LT LW LK tb) (nbV k W t j)) = mapv (S LT LW LK tb) (nbV k W t j) := by
    have r := dr_app (mapv (S LT LW LK tb) (nbV k W t j)) (addr LT LW LK (t, (j, b)))
    rw [len_addr] at r
    exact r
  have hf : fld LT LW LK k W T (addr LT LW LK (t, (j, b)) ++ mapv (S LT LW LK tb) (nbV k W t j)) = (t, (j, b)) := by
    show fix T W k (dec LT LW (tkL (LT + (LW + LK)) _)) = _
    rw [htk, dec_addr LT LW LK (t, (j, b)) (Nat.lt_of_lt_of_le ht hT) (Nat.lt_of_lt_of_le hj hW) (Nat.lt_of_lt_of_le hb hk)]
    exact fix_id T W k (t, (j, b)) ht hj hb
  have hl' : pol (sgnI delta LT LW LK k W T i (addr LT LW LK (t, (j, b)) ++ mapv (S LT LW LK tb) (nbV k W t j)))
      (S LT LW LK tb (varI LT LW LK k W T i (addr LT LW LK (t, (j, b)) ++ mapv (S LT LW LK tb) (nbV k W t j)))) = true := hl
  unfold sgnI varI at hl'
  rw [hdr, hf] at hl'
  cases hc : Nat.ble (i + 1) (k + (k + k)) with
  | true =>
    rw [hc] at hl'
    have hi3 : i < k + (k + k) := Nat.le_of_ble_eq_true hc
    have hm := nth_mapv (S LT LW LK tb) (nbV k W t j) i (by rw [length_nbV]; exact hi3)
    have hl2 : pol (!nthB (mapv (S LT LW LK tb) (nbV k W t j)) i) (S LT LW LK tb (nthV (nbV k W t j) i)) = true := hl'
    rw [hm, pol_neq, beqB_refl] at hl2
    exact Bool.noConfusion hl2
  | false =>
    rw [hc] at hl'
    exact pol_eq _ _ hl'

end Found.Pnp2243

#print axioms Found.Pnp2243.nthV
#print axioms Found.Pnp2243.nth_mapv
#print axioms Found.Pnp2243.eqP_ex
#print axioms Found.Pnp2243.ble_ss
#print axioms Found.Pnp2243.band_l
#print axioms Found.Pnp2243.band_r
#print axioms Found.Pnp2243.fix
#print axioms Found.Pnp2243.fix_lt
#print axioms Found.Pnp2243.fix_id
#print axioms Found.Pnp2243.len_dr
#print axioms Found.Pnp2243.fld
#print axioms Found.Pnp2243.varI
#print axioms Found.Pnp2243.sgnI
#print axioms Found.Pnp2243.posI
#print axioms Found.Pnp2243.S
#print axioms Found.Pnp2243.satI_of
#print axioms Found.Pnp2243.satI_ex
#print axioms Found.Pnp2243.win_yes
#print axioms Found.Pnp2243.win_no
