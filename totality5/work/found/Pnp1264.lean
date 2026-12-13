/-
  T330 piece 1264. found/Pnp1264 -- (Pnp755 for the short-read machine of Pnp1237) the guess on a segregator together with the skeleton check
  (route (a)-2, steps (v)-(v'): soundness of the whole PPST check).

  The existential player guesses a skeleton H and values g on a set J of blocks; every other block
  is recomputed from its predecessors under H (Pnp716.compJ; uJ j uses fuel j + 1). The universal
  player checks, for every block j: if j is in J, its guess passes the local rule F2 under H from
  the recomputed predecessors; and H (j + 1) is the skeleton entry of the recomputed value of j.
  With H 0 the true first entry, every check passing forces H to be the true skeleton and every
  recomputed value to be the true one (full_sound). compJ does not depend on the fuel beyond the
  block (compJ_eq).
    * uJ; compJ_eq, full_sound.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1263
import found.Pnp716
import found.Pnp755

namespace Found.Pnp1264

open Found.Pnp774 (IIns)
open Found.Pnp1237 (istepW irunW)
open Found.Pnp1238 (irunW_add)
open Found.Pnp1239 (cells_stayW cells_fromW)
open Found.Pnp1240 (blkS block_runS)
open Found.Pnp1238 (blocks_runW)
open Found.Pnp755 (compJ_eq uJ)

open Found.Pnp20 (Cfg)
open Found.Pnp1256 (ProgOK)
open Found.Pnp690 (look comp look_congr)
open Found.Pnp716 (compJ segr_sound)
open Found.Pnp737 (diag comp_diag)
open Found.Pnp1254 (skT)
open Found.Pnp741 (prH prH_lt)
open Found.Pnp752 (V2)
open Found.Pnp1261 (F2)
open Found.Pnp1261 (v2)
open Found.Pnp1263 (check_sound)

/-- Guessed skeleton and segregator values that pass every universal check give the true run. -/
theorem full_sound (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (hsz : mw + b <= sz) (hb : 1 <= sz) (c : Cfg) (k : Nat) (hok : ProgOK mw xw p k) (d : V2)
    (H : Nat -> List (Prod Nat Nat)) (J : Nat -> Bool) (g : Nat -> V2)
    (hJ : forall j, J j = true -> g j = F2 mw xw p b sz c k H j (look (uJ d (prH sz k H) (F2 mw xw p b sz c k H) J g) (prH sz k H j)))
    (hS : forall j, H (j + 1) = (uJ d (prH sz k H) (F2 mw xw p b sz c k H) J g j).2)
    (h0 : H 0 = skT mw xw p b sz c k 0) :
    forall j, H j = skT mw xw p b sz c k j /\ uJ d (prH sz k H) (F2 mw xw p b sz c k H) J g j = v2 mw xw p b sz c k j := by
  have hpr : forall j i, i ∈ prH sz k H j -> i < j := fun j i hi => prH_lt sz k H j i hi
  have hg : forall n j, J j = true -> j < n + 1 ->
      g j = F2 mw xw p b sz c k H j (look (compJ d (prH sz k H) (F2 mw xw p b sz c k H) J g n) (prH sz k H j)) := by
    intro n j hj hjn
    rw [hJ j hj]
    exact congrArg (F2 mw xw p b sz c k H j) (look_congr _ _ _ (fun i hi =>
      compJ_eq d _ _ J g hpr (i + 1) n i (Nat.lt_succ_self i)
        (Nat.lt_of_lt_of_le (hpr j i hi) (Nat.le_of_lt_succ hjn))))
  have hd : forall j, uJ d (prH sz k H) (F2 mw xw p b sz c k H) J g j = diag d (prH sz k H) (F2 mw xw p b sz c k H) j :=
    fun j => segr_sound d _ _ J g hpr hg (j + 1) j (Nat.lt_succ_self j)
  have cs := check_sound mw xw p b sz hsz hb c k hok (diag d (prH sz k H) (F2 mw xw p b sz c k H)) H
    (fun j => comp_diag d _ _ hpr j) h0 (fun j => by rw [hS j, hd j])
  intro j
  refine And.intro ((cs j).1 j (Nat.le_refl j)) ?_
  rw [hd j]
  exact (cs (j + 1)).2 j (Nat.lt_succ_self j)

end Found.Pnp1264

#print axioms Found.Pnp1264.full_sound
