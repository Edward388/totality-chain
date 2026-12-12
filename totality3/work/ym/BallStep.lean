/-
  ym/BallStep — T45, G17b: how the ball grows. With N = #P:
    len_ball     (ball σ P r).length = N
    ball_seed    σ (P_i) ⇒ i ∈ ball 1
    ball_step    j ∈ ball r, P_i touches P_j ⇒ i ∈ ball (r + 1)
    ball_mono    i ∈ ball r ⇒ i ∈ ball (r + 1)
  Lean 4 core only, no axioms.
-/
import ym.Reach
import ym.Count

namespace BallStep

open YMChain Closure Factor Seeds Reach AreaUpper Count

theorem len_vAux (r : List Nat → Bool) : ∀ (P : List (List Nat)) (A : List Bool), A.length = P.length →
    (vAux r P A).length = P.length
  | [], _, _ => rfl
  | _ :: _, [], h => absurd h Nat.noConfusion
  | _ :: P, _ :: A, h => congrArg Nat.succ (len_vAux r P A (Nat.succ.inj h))

theorem len_ball (σ : List Nat → Bool) (P : List (List Nat)) : ∀ r, (ball σ P r).length = P.length
  | 0 => len_fz P.length
  | r + 1 => by
    show (andB (tr P.length) (Vs σ P (ball σ P r))).length = P.length
    rw [len_andB _ _ (by rw [len_tr]; exact (len_vAux _ P _ (len_ball σ P r)).symm), len_tr]

theorem nth_ball_succ (σ : List Nat → Bool) (P : List (List Nat)) (r i : Nat) (hi : i < P.length) :
    nthB (ball σ P (r + 1)) i = (nthB (ball σ P r) i || (σ (nthL P i) || anyT P (ball σ P r) (nthL P i))) := by
  show nthB (andB (tr P.length) (Vs σ P (ball σ P r))) i = _
  rw [nth_andB, nth_tr P.length i hi, Bool.true_and]
  exact nth_vAux _ P _ i (len_ball σ P r) hi

theorem ball_mono (σ : List Nat → Bool) (P : List (List Nat)) (r i : Nat) (hi : i < P.length)
    (h : nthB (ball σ P r) i = true) : nthB (ball σ P (r + 1)) i = true := by
  rw [nth_ball_succ σ P r i hi, h]; rfl

theorem ball_seed (σ : List Nat → Bool) (P : List (List Nat)) (i : Nat) (hi : i < P.length)
    (h : σ (nthL P i) = true) : nthB (ball σ P 1) i = true := by
  rw [nth_ball_succ σ P 0 i hi, h]; cases nthB (ball σ P 0) i <;> rfl

theorem ball_step (σ : List Nat → Bool) (P : List (List Nat)) (r i j : Nat) (hi : i < P.length) (hj : j < P.length)
    (hjr : nthB (ball σ P r) j = true) (ht : touch (nthL P i) (nthL P j) = true) : nthB (ball σ P (r + 1)) i = true := by
  rw [nth_ball_succ σ P r i hi, anyT_of P (ball σ P r) (nthL P i) j hjr ht hj]
  cases nthB (ball σ P r) i <;> cases σ (nthL P i) <;> rfl

theorem band_l {a b : Bool} (h : (a && b) = true) : a = true := by cases a <;> cases b <;> first | rfl | exact Bool.noConfusion h
theorem band_r {a b : Bool} (h : (a && b) = true) : b = true := by cases a <;> cases b <;> first | rfl | exact Bool.noConfusion h

/-- a touching path from index j: each next index is in range and touches the previous one -/
def pathOK (P : List (List Nat)) : Nat → List Nat → Bool
  | _, [] => true
  | j, k :: ks => (Nat.blt k P.length && touch (nthL P k) (nthL P j)) && pathOK P k ks

def lastI : Nat → List Nat → Nat
  | j, [] => j
  | _, k :: ks => lastI k ks

/-- **Path lemma:** j ∈ ball r and a touching path of length m from j ⇒ its end ∈ ball (r + m). -/
theorem ball_path (σ : List Nat → Bool) (P : List (List Nat)) :
    ∀ (ks : List Nat) (j r : Nat), nthB (ball σ P r) j = true → j < P.length → pathOK P j ks = true →
      nthB (ball σ P (r + ks.length)) (lastI j ks) = true
  | [], _, _, h, _, _ => h
  | k :: ks, j, r, h, hj, hp => by
    have c := band_l hp
    have hk : k < P.length := Nat.le_of_ble_eq_true (band_l c)
    have st := ball_step σ P r k j hk hj h (band_r c)
    have ih := ball_path σ P ks k (r + 1) st hk (band_r hp)
    show nthB (ball σ P (r + (ks.length + 1))) (lastI k ks) = true
    rw [show r + (ks.length + 1) = r + 1 + ks.length from (Nat.succ_add r ks.length).symm]
    exact ih

end BallStep

#print axioms BallStep.len_ball
#print axioms BallStep.ball_seed
#print axioms BallStep.ball_step
#print axioms BallStep.ball_mono
#print axioms BallStep.ball_path
