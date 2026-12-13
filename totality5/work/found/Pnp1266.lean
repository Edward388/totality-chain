/-
  T330 piece 1266. found/Pnp1266 -- (Pnp770 for the short-read machine of Pnp1237) the bounded PPST check and the acceptance equivalence (route
  (a)-2, steps (v)-(viii): the logical core of the simulation DTIME in Sigma_2, Santhanam
  Proposition 2.4, for any set J).

  The checks of Pnp755 are needed only for the blocks before N: skel_sound_b is Pnp753.skel_sound2
  with the hypotheses for j < N and the conclusion up to N, and full_sound_b follows. So for any
  acceptance test Acc on the value of block N and any set J of blocks: Acc holds on the true value
  of block N iff there are a skeleton H (with the true first entry) and values g on J such that
  every block j < N passes its checks (local rule if j is in J, skeleton entry) and Acc holds on
  the recomputed value of block N (ppst_iff). The existential part is the guess (H and g on J), the
  universal part is the choice of j; the cost of the universal check is the cone of j outside J
  (Pnp758, Pnp759), to be bounded by a segregator (step (vii), open).
    * skel_sound_b, check_sound_b, segr_sound_b, full_sound_b, ppst_iff.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1265
import found.Pnp770

namespace Found.Pnp1266

open Found.Pnp774 (IIns)
open Found.Pnp1237 (istepW irunW)
open Found.Pnp1238 (irunW_add)
open Found.Pnp1239 (cells_stayW cells_fromW)
open Found.Pnp1240 (blkS block_runS)
open Found.Pnp1238 (blocks_runW)
open Found.Pnp770 (skel_sound_b segr_sound_b)

open Found.Pnp20 (Cfg)
open Found.Pnp1256 (ProgOK)
open Found.Pnp690 (look look_congr comp)
open Found.Pnp716 (compJ segr_sound)
open Found.Pnp737 (diag comp_diag le_succ_cases lt_succ_cases')
open Found.Pnp1254 (skT)
open Found.Pnp741 (prH prH_lt prH_loc)
open Found.Pnp752 (V2)
open Found.Pnp1261 (F2)
open Found.Pnp1261 (v2)
open Found.Pnp1261 (F2_true)
open Found.Pnp1263 (F2_loc)
open Found.Pnp755 (uJ)
open Found.Pnp755 (compJ_eq)
open Found.Pnp1265 (compJ_true)
open Found.Pnp1265 (full_complete)

theorem check_sound_b (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (hsz : mw + b <= sz) (hb : 1 <= sz) (c : Cfg) (k : Nat) (hok : ProgOK mw xw p k) (N : Nat)
    (u : Nat -> V2) (H : Nat -> List (Prod Nat Nat))
    (hu : forall j, j < N -> u j = F2 mw xw p b sz c k H j (look u (prH sz k H j)))
    (h0 : H 0 = skT mw xw p b sz c k 0) (hs : forall j, j < N -> H (j + 1) = (u j).2) :
    forall n, n <= N -> (forall j, j <= n -> H j = skT mw xw p b sz c k j) /\ (forall j, j < n -> u j = v2 mw xw p b sz c k j) :=
  skel_sound_b (prH sz k) (F2 mw xw p b sz c k) (fun x => x.2) (skT mw xw p b sz c k 0)
    (fun H j i hi => prH_lt sz k H j i hi) (fun H H' j h => prH_loc sz k H H' j h)
    (fun H H' j h vs => F2_loc mw xw p b sz c k H H' j h vs)
    (v2 mw xw p b sz c k) (skT mw xw p b sz c k) (F2_true mw xw p b sz hsz hb c k hok) rfl (fun _ => rfl) N u H hu h0 hs

/-- The bounded form of Pnp755.full_sound: checks before N give the true values up to N. -/
theorem full_sound_b (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (hsz : mw + b <= sz) (hb : 1 <= sz) (c : Cfg) (k : Nat) (hok : ProgOK mw xw p k) (d : V2) (N : Nat)
    (H : Nat -> List (Prod Nat Nat)) (J : Nat -> Bool) (g : Nat -> V2)
    (hJ : forall j, j < N + 1 -> J j = true -> g j = F2 mw xw p b sz c k H j (look (uJ d (prH sz k H) (F2 mw xw p b sz c k H) J g) (prH sz k H j)))
    (hS : forall j, j < N -> H (j + 1) = (uJ d (prH sz k H) (F2 mw xw p b sz c k H) J g j).2)
    (h0 : H 0 = skT mw xw p b sz c k 0) :
    uJ d (prH sz k H) (F2 mw xw p b sz c k H) J g N = v2 mw xw p b sz c k N := by
  have hpr : forall j i, i ∈ prH sz k H j -> i < j := fun j i hi => prH_lt sz k H j i hi
  have hg : forall n j, J j = true -> j < n + 1 -> j < N + 1 ->
      g j = F2 mw xw p b sz c k H j (look (compJ d (prH sz k H) (F2 mw xw p b sz c k H) J g n) (prH sz k H j)) := by
    intro n j hj hjn hjN
    rw [hJ j hjN hj]
    exact congrArg (F2 mw xw p b sz c k H j) (look_congr _ _ _ (fun i hi =>
      compJ_eq d _ _ J g hpr (i + 1) n i (Nat.lt_succ_self i)
        (Nat.lt_of_lt_of_le (hpr j i hi) (Nat.le_of_lt_succ hjn))))
  -- the recomputed values agree with the diagonal (true-under-H) values up to N
  have hd : forall j, j < N + 1 -> uJ d (prH sz k H) (F2 mw xw p b sz c k H) J g j = diag d (prH sz k H) (F2 mw xw p b sz c k H) j :=
    fun j hj => segr_sound_b d _ _ J g hpr N hg (j + 1) j (Nat.lt_succ_self j) hj
  have cs := check_sound_b mw xw p b sz hsz hb c k hok N (diag d (prH sz k H) (F2 mw xw p b sz c k H)) H
    (fun j _ => comp_diag d _ _ hpr j) h0
    (fun j hj => by rw [hS j hj, hd j (Nat.lt_succ_of_lt hj)])
  have cN := cs N (Nat.le_refl N)
  rw [hd N (Nat.lt_succ_self N), comp_diag d _ _ hpr N, prH_loc sz k H (skT mw xw p b sz c k) N cN.1,
    F2_loc mw xw p b sz c k H (skT mw xw p b sz c k) N cN.1, F2_true mw xw p b sz hsz hb c k hok N]
  exact congrArg (F2 mw xw p b sz c k (skT mw xw p b sz c k) N) (look_congr _ _ _ (fun i hi =>
    cN.2 i (prH_lt sz k (skT mw xw p b sz c k) N i hi)))

/-- Acceptance on block N holds iff some skeleton and values on J pass the checks before N and
    the recomputed value of block N is accepted. -/
theorem ppst_iff (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (hsz : mw + b <= sz) (hb : 1 <= sz) (c : Cfg) (k : Nat) (hok : ProgOK mw xw p k) (d : V2)
    (J : Nat -> Bool) (N : Nat) (Acc : V2 -> Bool) :
    Acc (v2 mw xw p b sz c k N) = true <->
      Exists fun H : Nat -> List (Prod Nat Nat) => Exists fun g : Nat -> V2 =>
        H 0 = skT mw xw p b sz c k 0 /\
        (forall j, j < N + 1 -> J j = true ->
          g j = F2 mw xw p b sz c k H j (look (uJ d (prH sz k H) (F2 mw xw p b sz c k H) J g) (prH sz k H j))) /\
        (forall j, j < N -> H (j + 1) = (uJ d (prH sz k H) (F2 mw xw p b sz c k H) J g j).2) /\
        Acc (uJ d (prH sz k H) (F2 mw xw p b sz c k H) J g N) = true := by
  refine Iff.intro (fun h => ?_) (fun h => ?_)
  · have fc := full_complete mw xw p b sz hsz hb c k hok d J
    refine ⟨skT mw xw p b sz c k, v2 mw xw p b sz c k, rfl, fun j _ hj => fc.1 j hj, fun j _ => fc.2 j, ?_⟩
    have e : uJ d (prH sz k (skT mw xw p b sz c k)) (F2 mw xw p b sz c k (skT mw xw p b sz c k)) J (v2 mw xw p b sz c k) N = v2 mw xw p b sz c k N :=
      compJ_true mw xw p b sz hsz hb c k hok d J (N + 1) N (Nat.lt_succ_self N)
    rw [e]
    exact h
  · obtain ⟨H, g, h0, hJ, hS, hA⟩ := h
    rw [<- full_sound_b mw xw p b sz hsz hb c k hok d N H J g hJ hS h0]
    exact hA

end Found.Pnp1266

#print axioms Found.Pnp1266.check_sound_b
#print axioms Found.Pnp1266.full_sound_b
#print axioms Found.Pnp1266.ppst_iff
