/-
  T330 piece 1285. found/Pnp1285 -- the Sigma_2 form of a block run (route (a)-2, step (viii), part
  (b), PNP_MAP note 91 progress 35: when the segregator parameter q = qOf (2k+1) (N+1) is at least 4
  and M bounds |L| + 1 for every list L with q |L| <= N + 1, acceptance on block N holds exactly when
  some skeleton H, set J and values g pass two universal checks: every witness list (Pnp1282) of a
  block j <= N has at most M members, and through every consistent list (Pnp1279) covering j with at
  most (2k+1) M entries the check Qc of block j holds (its value on J agrees with F2, its skeleton
  entry H (j + 1) is the read value's, and block N is accepted). From left to right H is the true
  skeleton, g the true values and J the segregator of the true block graph (seg_q on Gb, cones by
  up_count with prH_edge); from right to left chk_iff gives the checks of ppst_iff).

  Qc; len_prH, ppst_list.
    * Qc; ppst_list.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1284
import found.Pnp1278

namespace Found.Pnp1285

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns)
open Found.Pnp690 (look)
open Found.Pnp741 (prH prR prR_len prH_lt)
open Found.Pnp752 (V2)
open Found.Pnp755 (uJ)
open Found.Pnp1254 (skT)
open Found.Pnp1256 (ProgOK)
open Found.Pnp1261 (F2 v2)
open Found.Pnp1265 (compJ_true full_complete)
open Found.Pnp1277 (qOf)
open Found.Pnp1279 (vw Cons CovW)
open Found.Pnp1282 (Up Inc up_count)
open Found.Pnp1283 (valW chk_iff)
open Found.Pnp1284 (Gb gb_page gb_len prH_edge)

/-- The check of block j on its value v and its predecessors' values ps. -/
def Qc (F : Nat -> List V2 -> V2) (J : Nat -> Bool) (g : Nat -> V2) (H : Nat -> List (Prod Nat Nat))
    (Acc : V2 -> Bool) (N : Nat) (j : Nat) (v : V2) (ps : List V2) : Prop :=
  (J j = true -> g j = F j ps) /\ (j < N -> H (j + 1) = v.2) /\ (j = N -> Acc v = true)

theorem len_prH (sz k : Nat) (H : Nat -> List (Prod Nat Nat)) : forall j, (prH sz k H j).length <= k + k + 1
  | 0 => Nat.zero_le _
  | j + 1 => by
    show (prR sz H (j + 1) j k).length + 1 <= k + k + 1
    rw [prR_len]
    exact Nat.le_refl _

/-- Acceptance on block N in the Sigma_2 form with witness lists and consistent lists. -/
theorem ppst_list (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat)
    (hsz : mw + b <= sz) (hb : 1 <= sz) (c : Cfg) (k : Nat) (hok : ProgOK mw xw p k) (d : V2)
    (N M : Nat) (Acc : V2 -> Bool) (hq : 4 <= qOf (k + k + 1) (N + 1))
    (hM : forall x, qOf (k + k + 1) (N + 1) * x <= N + 1 -> x + 1 <= M) :
    Acc (v2 mw xw p b sz c k N) = true <->
      Exists fun H : Nat -> List (Prod Nat Nat) => Exists fun J : Nat -> Bool => Exists fun g : Nat -> V2 =>
        H 0 = skT mw xw p b sz c k 0 /\
        (forall j, j < N + 1 -> forall l, Up (prH sz k H) J j l -> Inc l -> l.length <= M) /\
        (forall j, j < N + 1 -> forall w, w.length <= (k + k + 1) * M ->
          Cons d (prH sz k H) (F2 mw xw p b sz c k H) J g w -> CovW (prH sz k H) J w j ->
          Qc (F2 mw xw p b sz c k H) J g H Acc N j
            (valW d (prH sz k H) (F2 mw xw p b sz c k H) J g w j) (look (vw d J g w) (prH sz k H j))) := by
  have hB : forall (H : Nat -> List (Prod Nat Nat)) j, (prH sz k H j).length * M <= (k + k + 1) * M :=
    fun H j => Nat.mul_le_mul_right M (len_prH sz k H j)
  refine Iff.intro (fun h => ?_) (fun h => ?_)
  · let H := skT mw xw p b sz c k
    obtain ⟨J, _, hL⟩ := Found.Pnp1278.seg_q (k + k + 1) (N + 1) hq (Gb mw xw p b sz c k)
      (Nat.le_of_eq (gb_len mw xw p b sz c k)) (gb_page mw xw p b sz hb c k)
    have hcone : forall j, j < N + 1 -> forall l, Up (prH sz k H) J j l -> Inc l -> l.length <= M := by
      intro j hj l hu hi
      obtain ⟨L, hLq, hLm⟩ := hL j hj
      exact Nat.le_trans (up_count (Gb mw xw p b sz c k) (prH sz k H) J j
        (fun i u hu' _ _ => prH_edge mw xw p b sz c k i u hu') L hLm l hu hi) (hM L.length hLq)
    refine ⟨H, J, v2 mw xw p b sz c k, rfl, hcone, ?_⟩
    have fc := full_complete mw xw p b sz hsz hb c k hok d J
    refine (chk_iff d (prH sz k H) (F2 mw xw p b sz c k H) J (v2 mw xw p b sz c k) (prH_lt sz k H)
      N M ((k + k + 1) * M) (hB H) hcone _).mp (fun j hj => ⟨fun hJ => fc.1 j hJ, fun _ => fc.2 j, fun e => ?_⟩)
    rw [e]
    show Acc (Found.Pnp716.compJ d _ _ J _ (N + 1) N) = true
    rw [compJ_true mw xw p b sz hsz hb c k hok d J (N + 1) N (Nat.lt_succ_self N)]
    exact h
  · obtain ⟨H, J, g, h0, hcone, hchk⟩ := h
    have q := (chk_iff d (prH sz k H) (F2 mw xw p b sz c k H) J g (prH_lt sz k H)
      N M ((k + k + 1) * M) (hB H) hcone (Qc (F2 mw xw p b sz c k H) J g H Acc N)).mpr hchk
    refine (Found.Pnp1266.ppst_iff mw xw p b sz hsz hb c k hok d J N Acc).mpr
      ⟨H, g, h0, fun j hj hJ => (q j hj).1 hJ, fun j hj => (q j (Nat.lt_succ_of_lt hj)).2.1 hj,
        (q N (Nat.lt_succ_self N)).2.2 rfl⟩

end Found.Pnp1285

#print axioms Found.Pnp1285.len_prH
#print axioms Found.Pnp1285.ppst_list
