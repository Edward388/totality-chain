/-
  T330 piece 1265. found/Pnp1265 -- (Pnp756 for the short-read machine of Pnp1237) the true guess passes every check (route (a)-2, step (v):
  completeness of the PPST check, the converse of Pnp755.full_sound).

  Guess the true skeleton skT and the true values v2 on J. Then every recomputed value is the true
  one (compJ_true, by Pnp752.F2_true), so every block of J passes its local rule and every skeleton
  entry matches (full_complete). Together with full_sound: the run of the program is accepted by
  the check exactly through its true skeleton and values.
    * compJ_true, full_complete.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1264

namespace Found.Pnp1265

open Found.Pnp774 (IIns)
open Found.Pnp1237 (istepW irunW)
open Found.Pnp1238 (irunW_add)
open Found.Pnp1239 (cells_stayW cells_fromW)
open Found.Pnp1240 (blkS block_runS)
open Found.Pnp1238 (blocks_runW)
open Found.Pnp20 (Cfg)
open Found.Pnp1256 (ProgOK)
open Found.Pnp690 (look look_congr)
open Found.Pnp716 (compJ)
open Found.Pnp1254 (skT)
open Found.Pnp741 (prH prH_lt)
open Found.Pnp752 (V2)
open Found.Pnp1261 (F2)
open Found.Pnp1261 (v2)
open Found.Pnp1261 (F2_true)
open Found.Pnp755 (uJ)

theorem compJ_true (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (hsz : mw + b <= sz) (hb : 1 <= sz) (c : Cfg) (k : Nat) (hok : ProgOK mw xw p k) (d : V2)
    (J : Nat -> Bool) : forall n j, j < n ->
      compJ d (prH sz k (skT mw xw p b sz c k)) (F2 mw xw p b sz c k (skT mw xw p b sz c k)) J (v2 mw xw p b sz c k) n j = v2 mw xw p b sz c k j
  | 0, j, h => absurd h (Nat.not_lt_zero j)
  | n + 1, j, h => by
    show (match J j with
      | true => v2 mw xw p b sz c k j
      | false => F2 mw xw p b sz c k (skT mw xw p b sz c k) j (look (compJ d (prH sz k (skT mw xw p b sz c k)) (F2 mw xw p b sz c k (skT mw xw p b sz c k)) J
          (v2 mw xw p b sz c k) n) (prH sz k (skT mw xw p b sz c k) j))) = v2 mw xw p b sz c k j
    cases J j with
    | true => rfl
    | false =>
      show F2 mw xw p b sz c k (skT mw xw p b sz c k) j _ = _
      rw [look_congr _ (v2 mw xw p b sz c k) _ (fun i hi => compJ_true mw xw p b sz hsz hb c k hok d J n i
        (Nat.lt_of_lt_of_le (prH_lt sz k _ j i hi) (Nat.le_of_lt_succ h)))]
      exact (F2_true mw xw p b sz hsz hb c k hok j).symm

/-- The true skeleton and the true values on J pass every check. -/
theorem full_complete (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (hsz : mw + b <= sz) (hb : 1 <= sz) (c : Cfg) (k : Nat) (hok : ProgOK mw xw p k) (d : V2)
    (J : Nat -> Bool) :
    (forall j, J j = true -> v2 mw xw p b sz c k j = F2 mw xw p b sz c k (skT mw xw p b sz c k) j
      (look (uJ d (prH sz k (skT mw xw p b sz c k)) (F2 mw xw p b sz c k (skT mw xw p b sz c k)) J (v2 mw xw p b sz c k)) (prH sz k (skT mw xw p b sz c k) j))) /\
    (forall j, skT mw xw p b sz c k (j + 1) = (uJ d (prH sz k (skT mw xw p b sz c k)) (F2 mw xw p b sz c k (skT mw xw p b sz c k)) J (v2 mw xw p b sz c k) j).2) := by
  have hu : forall j, uJ d (prH sz k (skT mw xw p b sz c k)) (F2 mw xw p b sz c k (skT mw xw p b sz c k)) J (v2 mw xw p b sz c k) j = v2 mw xw p b sz c k j :=
    fun j => compJ_true mw xw p b sz hsz hb c k hok d J (j + 1) j (Nat.lt_succ_self j)
  refine And.intro (fun j _ => ?_) (fun j => by rw [hu j]; rfl)
  rw [look_congr _ (v2 mw xw p b sz c k) _ (fun i _ => hu i)]
  exact F2_true mw xw p b sz hsz hb c k hok j

end Found.Pnp1265

#print axioms Found.Pnp1265.compJ_true
#print axioms Found.Pnp1265.full_complete
