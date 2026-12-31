/-
  T330 generated piece Sn3547 (gen_seedless.py from found/Nc3547, seedless count of Pnp3613/Pnp3614). found/Sn3547 -- H67 route (i), step 8f-5b-1: one more phase after the rounds, with a new step.
  The output of the decider needs the table (the fill point and its table value), which the round state does not hold
  (PNP_MAP 8f-5b, path P1). The phase loop (Pnp3444.loop_boundB) works for any step h and update h2, and its invariant
  QL at round N of one loop is QL at round 0 of a loop with any other step pair started from the round-N state
  (ql_switch, by itG at 0). So the loop program loopProgO (Pnp3482) with a new step program F (for h) and update program
  F2 (for h2), placed at any base o with the counter register 10 holding one mark, runs one phase: it ends at ex with
  register 1 = h2 (false :: foldS h v src), v the state before, and the invariant QL at round 1 (one_phase).
    * ql_switch, one_phase.
  CIC dependence: none.
-/
import found.Sn3482
import found.Sl3585
import found.Sn3444
import found.Sn3459
import found.Pnp3614
namespace Found.Sn3547
set_option autoImplicit false
open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins nthI)
open Found.Pnp21 (Runs)
open Found.Owf129 (Sub)
open Found.Pnp3352 (CompRMD)
open Found.Sn3424 (QL cB)
open Found.Sn3415 (itG)
open Found.Pnp3366 (foldS GoodF)

/-- **the invariant after N rounds of one loop is the start of a loop with another step pair.** -/
theorem ql_switch (s S T C Tc U Tb Tsrc T1 T2 K : Nat) (h h2 h' h2' : List Bool -> List Bool) (src v0 : List Bool)
    (x0 : Nat -> List Bool) (N : Nat) (x : Nat -> List Bool)
    (hq : QL s S T C Tc U Tb Tsrc T1 T2 K h h2 src v0 x0 N x) :
    QL s S T C Tc U Tb Tsrc T1 T2 K h' h2' src (itG h h2 src N v0) x0 0 x := hq

/-- **one phase of a new step pair, with the decider's registers, at base o.** -/
theorem one_phase (P : List Bool -> Prop) (F : List Ins) (e : PE) (h : List Bool -> List Bool) (hF : CompRMD P F e h)
    (P2 : List Bool -> Prop) (F2 : List Ins) (e2 : PE) (h2 : List Bool -> List Bool) (hF2 : CompRMD P2 F2 e2 h2)
    (prog : List Ins) (o m m2 ex L La Lb : Nat)
    (hL : Sub prog o (Found.Sn3482.loopProgO o 7 8 9 11 1 2 3 4 5 6 m m2 10 ex F F2))
    (src v : List Bool) (x0 x : Nat -> List Bool)
    (hq : QL 11 1 2 3 4 5 6 7 8 9 10 h h2 src v x0 0 x) (hxK : x 10 = [false])
    (hG : GoodF P e h m L v src) (hP2 : P2 (false :: foldS h v src)) (hm2 : pe e2 (false :: foldS h v src).length <= m2)
    (hLa : (foldS h v src).length <= La) (hLb : (h2 (false :: foldS h v src)).length <= Lb) :
    Exists fun nn => Exists fun y => nn <= 1 * (cB src.length La Lb F F2 m L m2 + 2) + 1 /\
      Runs prog nn o x ex y /\ y 1 = h2 (false :: foldS h v src) /\
      QL 11 1 2 3 4 5 6 7 8 9 10 h h2 src v x0 1 y :=
  match Found.Sn3482.lpo_layout prog o 7 8 9 11 1 2 3 4 5 6 m m2 10 ex F F2 hL with
  | ⟨hs1, hs2, hp, hj⟩ => by
    have z0 : forall j, j < 1 -> j = 0 := fun j hj => Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)
    have r := Found.Sn3444.loop_boundB P F e h hF P2 F2 e2 h2 hF2 prog o 7 8 9 11 1 2 3 4 5 6 m L m2 10 ex hs1 hs2
      (Nat.le_add_left 2 9 : 1 < 11) (Nat.le_add_left 3 8 : 2 < 11) (Nat.le_add_left 4 7 : 3 < 11)
      (Nat.le_add_left 5 6 : 4 < 11) (Nat.le_add_left 6 5 : 5 < 11) (Nat.le_add_left 7 4 : 6 < 11)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl Found.Sn3459.msR rfl rfl rfl rfl rfl
      (Nat.le_add_left 8 3 : 7 < 11) (Nat.le_add_left 9 2 : 8 < 11) (Nat.le_add_left 10 1 : 9 < 11)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hp hj Found.Sn3459.oK src v x0 1
      (fun j hj => by rw [z0 j hj]; exact ⟨hG, hP2, hm2⟩) La Lb
      (fun j hj => by rw [z0 j hj]; exact hLa) (fun j hj => by rw [z0 j hj]; exact hLb)
      1 0 (Nat.le_refl 1) x hq hxK
    have ⟨nn, y, hn, R, hy⟩ := r
    exact ⟨nn, y, hn, R, hy.1, hy⟩

end Found.Sn3547

#print axioms Found.Sn3547.ql_switch
#print axioms Found.Sn3547.one_phase
