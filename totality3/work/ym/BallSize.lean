/-
  ym/BallSize — T45, cycle 85 (Lad5 step 4): closure balls grow at most geometrically.

  For seeds σ (s = number of seed plaquettes) and a plaquette list P of degree ≤ Dg:
    cnt_vAux        |A ∪ {r}| ≤ |A| + |{r}|
    cnt_andB_le     |S ∧ X| ≤ |X|
    iter_step_cnt   |iter (k+1)| ≤ s + (Dg + 1) |iter k|
    ball_size       |ball k| ≤ s (Dg + 2)^k
  So the number of plaquettes reached in k closure steps is at most s (Dg+2)^k: summing the volume steps of Lad5 over
  shells gives a geometric series with ratio (Dg + 2) u, convergent at strong coupling.

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.Lad5
import FTAChain

namespace BallSize

open YMChain Closure Factor Seeds Count PolyBound Reach AreaUpper

theorem cnt_vAux (r : List Nat → Bool) : ∀ (P : List (List Nat)) (A : List Bool),
    cnt (vAux r P A) ≤ cnt A + cnt (P.map r)
  | [], _ => Nat.zero_le _
  | _ :: _, [] => Nat.zero_le _
  | q :: P, a :: A => by
    have ih := cnt_vAux r P A
    show cnt ((a || r q) :: vAux r P A) ≤ cnt (a :: A) + cnt (r q :: P.map r)
    cases a <;> cases e : r q
    · exact ih
    · show cnt _ + 1 ≤ cnt A + (cnt (P.map r) + 1); exact Nat.succ_le_succ ih
    · show cnt _ + 1 ≤ cnt A + 1 + cnt (P.map r); rw [Nat.succ_add]; exact Nat.succ_le_succ ih
    · show cnt _ + 1 ≤ cnt A + 1 + (cnt (P.map r) + 1); rw [Nat.succ_add]; exact Nat.succ_le_succ (Nat.le_succ_of_le ih)

theorem cnt_andB_le : ∀ S X : List Bool, cnt (andB S X) ≤ cnt X
  | [], _ => Nat.zero_le _
  | _ :: _, [] => Nat.le_refl _
  | s :: S, x :: X => by
    have ih := cnt_andB_le S X
    cases s <;> cases x
    · exact ih
    · exact Nat.le_succ_of_le ih
    · exact ih
    · exact Nat.succ_le_succ ih

theorem iter_step_cnt (σ : List Nat → Bool) (P : List (List Nat)) (Dg : Nat)
    (hdeg : ∀ p, memL p P → cnt (P.map (fun q => touch q p)) ≤ Dg) (S : List Bool) (k : Nat) :
    cnt (iter (Vs σ P) P.length S (k + 1)) ≤ cnt (P.map σ) + (Dg + 1) * cnt (iter (Vs σ P) P.length S k) := by
  let A := iter (Vs σ P) P.length S k
  show cnt (andB S (vAux (fun q => σ q || anyT P A q) P A)) ≤ _
  refine Nat.le_trans (cnt_andB_le _ _) (Nat.le_trans (cnt_vAux _ P A) ?_)
  have h2 := Nat.le_trans (cnt_map_or σ (fun q => anyT P A q) P) (Nat.add_le_add_left (cnt_anyT P Dg P A hdeg) _)
  -- cnt A + (s + Dg cnt A) ≤ s + (Dg+1) cnt A
  refine Nat.le_trans (Nat.add_le_add_left h2 _) (Nat.le_of_eq ?_)
  rw [Nat.succ_mul, Nat.add_comm (cnt A) (cnt (P.map σ) + Dg * cnt A), Nat.add_assoc]

theorem pow_ge_one (b : Nat) (hb : 1 ≤ b) : ∀ k, 1 ≤ b ^ k
  | 0 => Nat.le_refl 1
  | k + 1 => by
    show 1 ≤ b ^ k * b
    exact Nat.le_trans (pow_ge_one b hb k) (Nat.le_mul_of_pos_right _ hb)

/-- **Ball size.** -/
theorem ball_size (σ : List Nat → Bool) (P : List (List Nat)) (Dg : Nat)
    (hdeg : ∀ p, memL p P → cnt (P.map (fun q => touch q p)) ≤ Dg) :
    ∀ k, cnt (ball σ P k) ≤ cnt (P.map σ) * (Dg + 2) ^ k
  | 0 => by
    show cnt (fz P.length) ≤ _
    rw [cnt_fz]; exact Nat.zero_le _
  | k + 1 => by
    have ih := ball_size σ P Dg hdeg k
    refine Nat.le_trans (iter_step_cnt σ P Dg hdeg (tr P.length) k) ?_
    let s := cnt (P.map σ)
    let b := (Dg + 2) ^ k
    have hb : 1 ≤ b := pow_ge_one _ (Nat.succ_le_succ (Nat.zero_le _)) k
    -- s + (Dg+1) * c ≤ s + (Dg+1) * (s b) ≤ s b + (Dg+1) s b = s b (Dg+2)
    have t1 : s + (Dg + 1) * cnt (ball σ P k) ≤ s * b + (Dg + 1) * (s * b) :=
      Nat.add_le_add (Nat.le_mul_of_pos_right s hb) (Nat.mul_le_mul_left _ ih)
    refine Nat.le_trans t1 (Nat.le_of_eq ?_)
    show s * b + (Dg + 1) * (s * b) = s * (b * (Dg + 2))
    rw [Nat.mul_comm (Dg + 1) (s * b), Nat.add_comm, ← Nat.mul_succ, FTAChain.nmul_assoc]

end BallSize

#print axioms BallSize.iter_step_cnt
#print axioms BallSize.ball_size
