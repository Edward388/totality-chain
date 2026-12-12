/-
  T330 piece 770. found/Pnp770 -- the bounded PPST check and the acceptance equivalence (route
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
import found.Pnp756

namespace Found.Pnp770

open Found.Pnp20 (Ins Cfg)
open Found.Pnp57 (ProgOK)
open Found.Pnp690 (look look_congr comp)
open Found.Pnp716 (compJ segr_sound)
open Found.Pnp737 (diag comp_diag le_succ_cases lt_succ_cases')
open Found.Pnp740 (skT)
open Found.Pnp741 (prH prH_lt prH_loc)
open Found.Pnp752 (V2 F2 v2 F2_true)
open Found.Pnp753 (F2_loc)
open Found.Pnp755 (uJ compJ_eq)
open Found.Pnp756 (compJ_true full_complete)

/-- Pnp753.skel_sound2 with the checks only before N. -/
theorem skel_sound_b {α σ : Type} (pr : (Nat -> σ) -> Nat -> List Nat) (F : (Nat -> σ) -> Nat -> List α -> α)
    (sk : α -> σ) (s0 : σ)
    (hpr : forall H j i, i ∈ pr H j -> i < j)
    (lpr : forall H H' j, (forall m, m <= j -> H m = H' m) -> pr H j = pr H' j)
    (lF : forall H H' j, (forall m, m <= j -> H m = H' m) -> forall vs, F H j vs = F H' j vs)
    (v : Nat -> α) (Ht : Nat -> σ) (hv : forall j, v j = F Ht j (look v (pr Ht j)))
    (ht0 : Ht 0 = s0) (hts : forall j, Ht (j + 1) = sk (v j))
    (N : Nat) (u : Nat -> α) (H : Nat -> σ) (hu : forall j, j < N -> u j = F H j (look u (pr H j)))
    (h0 : H 0 = s0) (hs : forall j, j < N -> H (j + 1) = sk (u j)) :
    forall n, n <= N -> (forall j, j <= n -> H j = Ht j) /\ (forall j, j < n -> u j = v j)
  | 0, _ => by
    refine And.intro (fun j hj => ?_) (fun j hj => absurd hj (Nat.not_lt_zero j))
    cases j with
    | zero => rw [h0, ht0]
    | succ j => exact absurd hj (Nat.not_succ_le_zero j)
  | n + 1, hn => by
    have ih := skel_sound_b pr F sk s0 hpr lpr lF v Ht hv ht0 hts N u H hu h0 hs n (Nat.le_of_succ_le hn)
    have un : u n = v n := by
      rw [hu n hn, hv n, lpr H Ht n ih.1, lF H Ht n ih.1]
      exact congrArg (F Ht n) (look_congr u v (pr Ht n) (fun i hi => ih.2 i (hpr Ht n i hi)))
    refine And.intro (fun j hj => ?_) (fun j hj => ?_)
    · cases le_succ_cases j n hj with
      | inl hl => exact ih.1 j hl
      | inr he => rw [he, hs n hn, hts n, un]
    · cases lt_succ_cases' j n hj with
      | inl hl => exact ih.2 j hl
      | inr he => rw [he]; exact un

theorem check_sound_b (p : List Ins) (b : Nat) (hb : 1 <= b) (c : Cfg) (k : Nat) (hok : ProgOK p k) (N : Nat)
    (u : Nat -> V2) (H : Nat -> List (Prod Nat Nat))
    (hu : forall j, j < N -> u j = F2 p b c k H j (look u (prH b k H j)))
    (h0 : H 0 = skT p b c k 0) (hs : forall j, j < N -> H (j + 1) = (u j).2) :
    forall n, n <= N -> (forall j, j <= n -> H j = skT p b c k j) /\ (forall j, j < n -> u j = v2 p b c k j) :=
  skel_sound_b (prH b k) (F2 p b c k) (fun x => x.2) (skT p b c k 0)
    (fun H j i hi => prH_lt b k H j i hi) (fun H H' j h => prH_loc b k H H' j h)
    (fun H H' j h vs => F2_loc p b c k H H' j h vs)
    (v2 p b c k) (skT p b c k) (F2_true p b hb c k hok) rfl (fun _ => rfl) N u H hu h0 hs

/-- Pnp716.segr_sound with the guesses checked only up to N. -/
theorem segr_sound_b {α : Type} (d : α) (pr : Nat -> List Nat) (F : Nat -> List α -> α) (J : Nat -> Bool)
    (g : Nat -> α) (hpr : forall j i, i ∈ pr j -> i < j) (N : Nat)
    (hg : forall n j, J j = true -> j < n + 1 -> j < N + 1 -> g j = F j (look (compJ d pr F J g n) (pr j))) :
    forall n j, j < n -> j < N + 1 -> compJ d pr F J g n j = comp d pr F n j
  | 0, j, h, _ => absurd h (Nat.not_lt_zero j)
  | n + 1, j, h, hN => by
    have ih : look (compJ d pr F J g n) (pr j) = look (comp d pr F n) (pr j) :=
      look_congr _ _ (pr j) (fun i hi =>
        segr_sound_b d pr F J g hpr N hg n i (Nat.lt_of_lt_of_le (hpr j i hi) (Nat.le_of_lt_succ h))
          (Nat.lt_trans (hpr j i hi) hN))
    show (match J j with
      | true => g j
      | false => F j (look (compJ d pr F J g n) (pr j))) = F j (look (comp d pr F n) (pr j))
    cases e : J j with
    | true => show g j = _; rw [hg n j e h hN, ih]
    | false => show F j _ = _; rw [ih]

/-- The bounded form of Pnp755.full_sound: checks before N give the true values up to N. -/
theorem full_sound_b (p : List Ins) (b : Nat) (hb : 1 <= b) (c : Cfg) (k : Nat) (hok : ProgOK p k) (d : V2) (N : Nat)
    (H : Nat -> List (Prod Nat Nat)) (J : Nat -> Bool) (g : Nat -> V2)
    (hJ : forall j, j < N + 1 -> J j = true -> g j = F2 p b c k H j (look (uJ d (prH b k H) (F2 p b c k H) J g) (prH b k H j)))
    (hS : forall j, j < N -> H (j + 1) = (uJ d (prH b k H) (F2 p b c k H) J g j).2)
    (h0 : H 0 = skT p b c k 0) :
    uJ d (prH b k H) (F2 p b c k H) J g N = v2 p b c k N := by
  have hpr : forall j i, i ∈ prH b k H j -> i < j := fun j i hi => prH_lt b k H j i hi
  have hg : forall n j, J j = true -> j < n + 1 -> j < N + 1 ->
      g j = F2 p b c k H j (look (compJ d (prH b k H) (F2 p b c k H) J g n) (prH b k H j)) := by
    intro n j hj hjn hjN
    rw [hJ j hjN hj]
    exact congrArg (F2 p b c k H j) (look_congr _ _ _ (fun i hi =>
      compJ_eq d _ _ J g hpr (i + 1) n i (Nat.lt_succ_self i)
        (Nat.lt_of_lt_of_le (hpr j i hi) (Nat.le_of_lt_succ hjn))))
  -- the recomputed values agree with the diagonal (true-under-H) values up to N
  have hd : forall j, j < N + 1 -> uJ d (prH b k H) (F2 p b c k H) J g j = diag d (prH b k H) (F2 p b c k H) j :=
    fun j hj => segr_sound_b d _ _ J g hpr N hg (j + 1) j (Nat.lt_succ_self j) hj
  have cs := check_sound_b p b hb c k hok N (diag d (prH b k H) (F2 p b c k H)) H
    (fun j _ => comp_diag d _ _ hpr j) h0
    (fun j hj => by rw [hS j hj, hd j (Nat.lt_succ_of_lt hj)])
  have cN := cs N (Nat.le_refl N)
  rw [hd N (Nat.lt_succ_self N), comp_diag d _ _ hpr N, prH_loc b k H (skT p b c k) N cN.1,
    F2_loc p b c k H (skT p b c k) N cN.1, F2_true p b hb c k hok N]
  exact congrArg (F2 p b c k (skT p b c k) N) (look_congr _ _ _ (fun i hi =>
    cN.2 i (prH_lt b k (skT p b c k) N i hi)))

/-- Acceptance on block N holds iff some skeleton and values on J pass the checks before N and
    the recomputed value of block N is accepted. -/
theorem ppst_iff (p : List Ins) (b : Nat) (hb : 1 <= b) (c : Cfg) (k : Nat) (hok : ProgOK p k) (d : V2)
    (J : Nat -> Bool) (N : Nat) (Acc : V2 -> Bool) :
    Acc (v2 p b c k N) = true <->
      Exists fun H : Nat -> List (Prod Nat Nat) => Exists fun g : Nat -> V2 =>
        H 0 = skT p b c k 0 /\
        (forall j, j < N + 1 -> J j = true ->
          g j = F2 p b c k H j (look (uJ d (prH b k H) (F2 p b c k H) J g) (prH b k H j))) /\
        (forall j, j < N -> H (j + 1) = (uJ d (prH b k H) (F2 p b c k H) J g j).2) /\
        Acc (uJ d (prH b k H) (F2 p b c k H) J g N) = true := by
  refine Iff.intro (fun h => ?_) (fun h => ?_)
  · have fc := full_complete p b hb c k hok d J
    refine ⟨skT p b c k, v2 p b c k, rfl, fun j _ hj => fc.1 j hj, fun j _ => fc.2 j, ?_⟩
    have e : uJ d (prH b k (skT p b c k)) (F2 p b c k (skT p b c k)) J (v2 p b c k) N = v2 p b c k N :=
      compJ_true p b hb c k hok d J (N + 1) N (Nat.lt_succ_self N)
    rw [e]
    exact h
  · obtain ⟨H, g, h0, hJ, hS, hA⟩ := h
    rw [<- full_sound_b p b hb c k hok d N H J g hJ hS h0]
    exact hA

end Found.Pnp770

#print axioms Found.Pnp770.skel_sound_b
#print axioms Found.Pnp770.check_sound_b
#print axioms Found.Pnp770.segr_sound_b
#print axioms Found.Pnp770.full_sound_b
#print axioms Found.Pnp770.ppst_iff
