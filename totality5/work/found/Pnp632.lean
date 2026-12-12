/-
  T330 piece 632. found/Pnp632 -- the branching search runs on the register machine in time
  linear in its number of leaves (route W, algorithmic side: closing (s1b) for the bottom count).

  From the computed flagged step (Pnp629.cf_gW) take its stage list Fs and polynomial cf, the block
  I = CompN Fs cf and its clock Q = QOf Fs cf (Owf188). One clocked run of I on a state of the
  search of length at most N is the step (Owf216.step_eq), so the rounds of the while stage
  Pnp613.IterW follow the flagged loop on the whole run (hF_eq). With the state bounds of Pnp630
  and Pnp631 (st_len), the flags of Pnp629 (stop_run) and Pnp613.it_resW:

    the program IterW Q I, on enc (1^N) (enc [] (code of the start state with flag 1)), returns
    the code of a state whose accumulator is count F nv t rho in binary, within
    itTW N K |z0| W (ecost Q N) (itB N (pe Q N) W (maxR I + 17)) steps, K + 1 <= 2 lv F t rho,

  for every CNF F of width at most w over variables below nv, with N the state bound
  (w t + nv + 1, the stack code bound of Pnp630 and the CNF code length) and W = N + pe Q N; the
  same program for all F (search_rm). The cost is K times a polynomial in N plus a polynomial.
    * Nb, z0;
    * flg_one, stS_len, st_len, dl_traj, hF_eq, flags, search_rm.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp631
import found.Owf216

namespace Found.Pnp632

open Found.RootComp (Lit Clause CNF)
open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf4 (resRM)
open Found.Owf127 (maxR)
open Found.Owf140 (enc_len)
open Found.Owf215 (iterL stepI)
open Found.Owf132 (CompN)
open Found.Owf188 (QOf)
open Found.Owf216 (step_eq)
open Found.Pnp327 (lv)
open Found.Pnp335 (count)
open Found.Pnp607 (Asg)
open Found.Pnp611 (val)
open Found.Pnp613 (IterW hF dl lb dl_snoc lb_snoc it_resW itTW)
open Found.Pnp614 (cList cF)
open Found.Pnp620 (AllF)
open Found.Pnp622 (cE)
open Found.Pnp623 (iterC)
open Found.Pnp628 (stS SS)
open Found.Pnp629 (flg gW hW cf_gW iterW_val flg_nil flg_cons stop_run NE)
open Found.Pnp630 (WdF stack_code)
open Found.Pnp631 (acc_len)

/-- The flag is one bit. -/
theorem flg_one (n : Nat) : forall S : List (Nat × Asg), Exists fun b => flg (cList (cE n) S) = [b]
  | [] => ⟨false, flg_nil n⟩
  | p :: S => ⟨true, flg_cons n p S⟩

/-- The state bound: accumulator, stack code and CNF code lengths. -/
def Nb (A C f : Nat) : Nat := A + A + 2 + (C + C + 2 + (f + f + 2 + 0))

theorem stS_len (n : Nat) (a : List Bool) (S : List (Nat × Asg)) (F : CNF) :
    (stS n a S F).length = Nb a.length (cList (cE n) S).length (cF F).length := by
  show (enc a (enc (cList (cE n) S) (enc (cF F) []))).length = _
  rw [enc_len, enc_len, enc_len]
  try rfl

theorem nb_mono {A A' C C' f : Nat} (hA : A <= A') (hC : C <= C') : Nb A C f <= Nb A' C' f :=
  Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hA hA) 2)
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add hC hC) 2) _)

/-- Every state of the run is within the bound. -/
theorem st_len (F : CNF) (nv w t : Nat) (hw : 1 <= w) (hW : WdF w F) (rho : Asg) (m : Nat) :
    (stS nv (iterC F nv m ([], [(t, rho)])).1 (iterC F nv m ([], [(t, rho)])).2 F).length <=
      Nb (w * t + nv + 1) ((t + 1) * w * (2 * (t + t + 2 + (nv + nv)) + 2)) (cF F).length := by
  rw [stS_len]
  exact nb_mono (acc_len F nv w t hW rho m) (stack_code F nv w t hw hW [] rho m)

/-- The start state with flag 1. -/
def z0 (F : CNF) (nv t : Nat) (rho : Asg) : List Bool := stS nv [] [(t, rho)] F ++ [true]

/-- The rest of every round state is a state of the binary loop. -/
theorem dl_traj (F : CNF) (nv t : Nat) (rho : Asg) (hF : AllF nv F) : forall i : Nat,
    dl (iterL hW i (z0 F nv t rho)) = stS nv (iterC F nv i ([], [(t, rho)])).1 (iterC F nv i ([], [(t, rho)])).2 F
  | 0 => dl_snoc true _
  | i + 1 => by
    show dl (iterL hW (i + 1) (stS nv [] [(t, rho)] F ++ [true])) = _
    rw [iterW_val nv F hF i [] [(t, rho)] true]
    have ⟨b, hb⟩ := flg_one nv (iterC F nv (i + 1) ([], [(t, rho)])).2
    rw [hb]
    exact dl_snoc b _

theorem hF_eq (Fs : List (List Found.Pnp20.Ins)) (cf : PE)
    (hc : forall z y, (SS z /\ y = gW z) -> Found.Owf125.frun Fs (pe cf z.length) z = some y) (N : Nat) :
    forall (j : Nat) (x : List Bool), (forall i, i < j -> SS (dl (iterL hW i x)) /\ (dl (iterL hW i x)).length <= N) ->
      iterL (hF (QOf Fs cf) (CompN Fs cf) N) j x = iterL hW j x
  | 0, x, _ => by
    show x = x
    exact rfl
  | j + 1, x, H => by
    have e1 : iterL (hF (QOf Fs cf) (CompN Fs cf) N) (j + 1) x =
        iterL (hF (QOf Fs cf) (CompN Fs cf) N) j (stepI (QOf Fs cf) (CompN Fs cf) N (dl x)) := rfl
    have e2 : iterL hW (j + 1) x = iterL hW j (gW (dl x)) := rfl
    rw [e1, e2, step_eq gW SS Fs cf hc N (dl x) (H 0 (Nat.zero_lt_succ j)).1 (H 0 (Nat.zero_lt_succ j)).2]
    exact hF_eq Fs cf hc N j (gW (dl x)) (fun i hi => by
      have q : iterL hW (i + 1) x = iterL hW i (gW (dl x)) := rfl
      rw [<- q]
      exact H (i + 1) (Nat.succ_lt_succ hi))

/-- The flags along the run: 1 before K, 0 at K. -/
theorem flags (F : CNF) (nv t : Nat) (rho : Asg) (hF : AllF nv F) (K : Nat)
    (hE : (iterC F nv K ([], [(t, rho)])).2 = []) (hN : forall i, i < K -> NE (iterC F nv i ([], [(t, rho)])).2) :
    (forall j, j < K -> lb (iterL hW j (z0 F nv t rho)) = true) /\ lb (iterL hW K (z0 F nv t rho)) = false := by
  cases K with
  | zero =>
    have h' : [(t, rho)] = ([] : List (Nat × Asg)) := hE
    cases h'
  | succ k =>
    refine ⟨fun j hj => ?_, ?_⟩
    · cases j with
      | zero => exact lb_snoc true _
      | succ i =>
        show lb (iterL hW (i + 1) (stS nv [] [(t, rho)] F ++ [true])) = true
        rw [iterW_val nv F hF i [] [(t, rho)] true]
        have ⟨p, S', e⟩ := hN (i + 1) hj
        rw [e, flg_cons]
        exact lb_snoc true _
    · show lb (iterL hW (k + 1) (stS nv [] [(t, rho)] F ++ [true])) = false
      rw [iterW_val nv F hF k [] [(t, rho)] true, hE, flg_nil]
      exact lb_snoc false _

/-- The search on the register machine: one program for all F, the count in binary, time linear in the leaves. -/
theorem search_rm : Exists fun Q : PE => Exists fun I : List Found.Pnp20.Ins =>
    forall (F : CNF) (nv w t : Nat) (rho : Asg), AllF nv F -> 1 <= w -> WdF w F ->
      let N := Nb (w * t + nv + 1) ((t + 1) * w * (2 * (t + t + 2 + (nv + nv)) + 2)) (cF F).length
      let W := N + pe Q N
      Exists fun K => Exists fun a => K + 1 <= 2 * lv F t rho /\ val a = count F nv t rho /\
        forall T, itTW N K (z0 F nv t rho).length W (Found.Pnp36.ecost Q N) (Found.Owf215.itB N (pe Q N) W (maxR I + 17)) <= T ->
          resRM (IterW Q I) T (enc (tr N) (enc (tr 0) (z0 F nv t rho))) = some (stS nv a [] F) := by
  have ⟨Fs, cf, hc⟩ := cf_gW
  refine ⟨QOf Fs cf, CompN Fs cf, ?_⟩
  intro F nv w t rho hAF hw hWd N W
  have ⟨K, hK, hE, hV, hN⟩ := stop_run F nv t rho
  refine ⟨K, (iterC F nv K ([], [(t, rho)])).1, hK, hV, ?_⟩
  intro T hT
  have traj : forall i, i < K + 1 -> SS (dl (iterL hW i (z0 F nv t rho))) /\ (dl (iterL hW i (z0 F nv t rho))).length <= N :=
    fun i _ => by
      rw [dl_traj F nv t rho hAF i]
      exact ⟨⟨nv, _, _, F, hAF, rfl⟩, st_len F nv w t hw hWd rho i⟩
  have eqK := hF_eq Fs cf hc N K (z0 F nv t rho) (fun i hi => traj i (Nat.lt_succ_of_lt hi))
  have eqj : forall j, j < K -> iterL (hF (QOf Fs cf) (CompN Fs cf) N) j (z0 F nv t rho) = iterL hW j (z0 F nv t rho) :=
    fun j hj => hF_eq Fs cf hc N j (z0 F nv t rho) (fun i hi => traj i (Nat.lt_succ_of_lt (Nat.lt_trans hi hj)))
  have ⟨f1, f2⟩ := flags F nv t rho hAF K hE hN
  have hz : (z0 F nv t rho).length <= W + 1 := by
    have e : (z0 F nv t rho).length = (stS nv [] [(t, rho)] F).length + 1 := Found.Owf140.lenB_app _ [true]
    rw [e]
    exact Nat.succ_le_succ (Nat.le_trans (st_len F nv w t hw hWd rho 0) (Nat.le_add_right N _))
  have r := it_resW (QOf Fs cf) (CompN Fs cf) N K W (z0 F nv t rho) hz (Nat.le_add_left _ N)
    (fun j hj => by rw [eqj j hj]; exact f1 j hj) (by rw [eqK]; exact f2) T hT
  rw [r, eqK, dl_traj F nv t rho hAF K, hE]

end Found.Pnp632

#print axioms Found.Pnp632.flg_one
#print axioms Found.Pnp632.stS_len
#print axioms Found.Pnp632.nb_mono
#print axioms Found.Pnp632.st_len
#print axioms Found.Pnp632.dl_traj
#print axioms Found.Pnp632.hF_eq
#print axioms Found.Pnp632.flags
#print axioms Found.Pnp632.search_rm
