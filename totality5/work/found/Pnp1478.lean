/-
  T330 piece 1478. found/Pnp1478 -- one witness item value against F2 (route (a)-2, PNP_MAP note 91
  progress 108 (a)): the value part of F2 at block j + 1 is the pc of the block run and the output
  lists outL r, r < k. A witness value made of the same pc and own cell lists that are the outL lists
  followed by none cells (what Pnp1365.out_F2 gives for a passed readout) agrees with it up to padding
  (f2_padV); this is the hypothesis hW of Pnp1476.pad_ind for one item. nthLL reads gLL f k as f below
  k and as the empty list from k on (gLL_lt, gLL_ge).

  nthLL_app_l, nthLL_app_r, gLL_lt, gLL_ge, f2_padV.
    * gLL_lt, gLL_ge, f2_padV.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1477

namespace Found.Pnp1478

open Found.Pnp774 (IIns)
open Found.Pnp20 (Cfg)
open Found.Pnp1237 (irunW)
open Found.Pnp743 (Val nthLL gLL gLL_len)
open Found.Pnp746 (winCfg)
open Found.Pnp752 (V2 mapFst)
open Found.Pnp1259 (outL)
open Found.Pnp1261 (F2)
open Found.Pnp1475 (PadO PadV)

theorem nthLL_app_l : forall (A B : List (List (Option Bool))) (r : Nat), r < A.length -> nthLL (A ++ B) r = nthLL A r
  | [], _, r, h => absurd h (Nat.not_lt_zero r)
  | _ :: _, _, 0, _ => rfl
  | _ :: A, B, r + 1, h => nthLL_app_l A B r (Nat.lt_of_succ_lt_succ h)

theorem nthLL_app_r : forall (A B : List (List (Option Bool))) (i : Nat), nthLL (A ++ B) (A.length + i) = nthLL B i
  | [], B, i => by show nthLL B (0 + i) = nthLL B i; rw [Nat.zero_add]
  | x :: A, B, i => by
    have e : A.length + 1 + i = (A.length + i) + 1 := by rw [Nat.add_assoc, Nat.add_comm 1 i, ← Nat.add_assoc]
    show nthLL (x :: (A ++ B)) (A.length + 1 + i) = nthLL B i
    rw [e]
    exact nthLL_app_r A B i

theorem gLL_lt (f : Nat -> List (Option Bool)) : forall k r, r < k -> nthLL (gLL f k) r = f r
  | 0, r, h => absurd h (Nat.not_lt_zero r)
  | k + 1, r, h => by
    show nthLL (gLL f k ++ [f k]) r = f r
    cases Nat.lt_or_ge r k with
    | inl lt => rw [nthLL_app_l _ _ r (by rw [gLL_len]; exact lt)]; exact gLL_lt f k r lt
    | inr ge =>
      have rk : r = k := Nat.le_antisymm (Nat.le_of_lt_succ h) ge
      rw [rk]
      have t := nthLL_app_r (gLL f k) [f k] 0
      rw [gLL_len, Nat.add_zero] at t
      exact t

theorem nthLL_nil : forall r, nthLL [] r = []
  | 0 => rfl
  | _ + 1 => rfl

theorem gLL_ge (f : Nat -> List (Option Bool)) : forall k r, k <= r -> nthLL (gLL f k) r = []
  | 0, r, _ => nthLL_nil r
  | k + 1, r, h => by
    show nthLL (gLL f k ++ [f k]) r = []
    obtain ⟨d, he⟩ := Found.Pnp1466.ex_add k r h
    have t := nthLL_app_r (gLL f k) [f k] (d + 1)
    rw [gLL_len] at t
    rw [he, Nat.add_assoc, Nat.add_comm 1 d]
    exact t.trans (nthLL_nil d)

/-- A witness value with the block pc and padded output lists agrees with F2 up to padding. -/
theorem f2_padV (mw : Nat) (xw : List (List Bool)) (p : List IIns) (bb sz : Nat) (c : Cfg) (k : Nat)
    (H : Nat -> List (Prod Nat Nat)) (vals : List V2) (j : Nat) (pcW : Nat) (own : Nat -> List (Option Bool))
    (hpc : (irunW mw xw p bb (winCfg c sz H (mapFst vals) (j + 1))).pc = pcW)
    (hown : forall r, r < k -> PadO (outL mw xw p bb sz c H (mapFst vals) (j + 1) r) (own r)) :
    PadV (F2 mw xw p bb sz c k H (j + 1) vals).1 (pcW, gLL own k) := by
  refine ⟨hpc, fun r => ?_⟩
  show PadO (nthLL (gLL (fun r => outL mw xw p bb sz c H (mapFst vals) (j + 1) r) k) r) (nthLL (gLL own k) r)
  cases Nat.lt_or_ge r k with
  | inl lt => rw [gLL_lt _ k r lt, gLL_lt own k r lt]; exact hown r lt
  | inr ge => rw [gLL_ge _ k r ge, gLL_ge own k r ge]; exact ⟨0, rfl⟩

end Found.Pnp1478

#print axioms Found.Pnp1478.nthLL_app_l
#print axioms Found.Pnp1478.nthLL_app_r
#print axioms Found.Pnp1478.gLL_lt
#print axioms Found.Pnp1478.nthLL_nil
#print axioms Found.Pnp1478.gLL_ge
#print axioms Found.Pnp1478.f2_padV
