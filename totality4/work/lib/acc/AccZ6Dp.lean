/-
  lib/acc/AccZ6Dp.lean — T46 shared library, P vs NP cell 5' (round 1280, linear jzs ladder L2).
  The subset-sum coefficients a_j = prod_{i<j} (1 + i X^{v_i}) over Z_6^k as integer pairs A k v j u (real, imaginary).
  nrm_step: 4 |a_{j+1}|^2 <= 15 |a_j|^2, from |a'|^2 = 2|a|^2 + 2X (translation invariance) and orbit_bound.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccZ6Sos
namespace LibAccZ6Dp
open LibAccZ6Sum (sumV sub Agree Resp sumV_congr sum_shift)
open LibAccZ6Sos (sumV_add sumV_sub sumV_cmul cv NN nn_add resp_T resp_mul orbit_bound)

/-- 1 at the zero vector (first k digits zero). -/
def isZ : Nat → (Nat → Nat) → Bool
  | 0, _ => true
  | k + 1, u => Nat.beq (u k) 0 && isZ k u

def a0 (k : Nat) (u : Nat → Nat) : Int := cond (isZ k u) 1 0

theorem isZ_resp : ∀ (k : Nat) (u u' : Nat → Nat), Agree k u u' → isZ k u = isZ k u'
  | 0, _, _, _ => rfl
  | k + 1, u, u', h => by
    show (Nat.beq (u k) 0 && isZ k u) = (Nat.beq (u' k) 0 && isZ k u')
    rw [h k (Nat.lt_succ_self k), isZ_resp k u u' (fun t ht => h t (Nat.lt_succ_of_lt ht))]

/-- Coefficients of prod_j (1 + i X^{v_j}) over Z_6^k as pairs (real, imaginary): step j adds i times the shift by v j. -/
def A (k : Nat) (v : Nat → Nat → Nat) : Nat → (Nat → Nat) → Int × Int
  | 0, u => (a0 k u, 0)
  | j + 1, u => ((A k v j u).1 - (A k v j (sub u (cv 1 (v j)))).2, (A k v j u).2 + (A k v j (sub u (cv 1 (v j)))).1)

theorem A_resp (k : Nat) (v : Nat → Nat → Nat) : ∀ j, Resp k (fun u => (A k v j u).1) ∧ Resp k (fun u => (A k v j u).2)
  | 0 => ⟨fun u u' h => by show a0 k u = a0 k u'; unfold a0; rw [isZ_resp k u u' h], fun _ _ _ => rfl⟩
  | j + 1 => by
    have ih := A_resp k v j
    have h1 := resp_T k _ ih.1 (cv 1 (v j))
    have h2 := resp_T k _ ih.2 (cv 1 (v j))
    refine ⟨fun u u' h => ?_, fun u u' h => ?_⟩
    · show (A k v j u).1 - (A k v j (sub u (cv 1 (v j)))).2 = (A k v j u').1 - (A k v j (sub u' (cv 1 (v j)))).2
      have e1 : (A k v j u).1 = (A k v j u').1 := ih.1 u u' h
      have e2 : (A k v j (sub u (cv 1 (v j)))).2 = (A k v j (sub u' (cv 1 (v j)))).2 := h2 u u' h
      rw [e1, e2]
    · show (A k v j u).2 + (A k v j (sub u (cv 1 (v j)))).1 = (A k v j u').2 + (A k v j (sub u' (cv 1 (v j)))).1
      have e1 : (A k v j u).2 = (A k v j u').2 := ih.2 u u' h
      have e2 : (A k v j (sub u (cv 1 (v j)))).1 = (A k v j (sub u' (cv 1 (v j)))).1 := h1 u u' h
      rw [e1, e2]

def nrm (k : Nat) (v : Nat → Nat → Nat) (j : Nat) : Int :=
  sumV k (fun u => (A k v j u).1 * (A k v j u).1 + (A k v j u).2 * (A k v j u).2)

theorem pt (R S R' S' : Int) : (R - S') * (R - S') + (S + R') * (S + R') =
    (R * R + S * S) + (R' * R' + S' * S') + 2 * (S * R' - R * S') := by lib_int

theorem l3 (N N' X : Int) : 15 * N - 4 * (N + N' + 2 * X) = 7 * N - 8 * X + 4 * (N - N') := by lib_int

/-- **nrm_step.** 4 |a_{j+1}|^2 <= 15 |a_j|^2. -/
theorem nrm_step (k : Nat) (v : Nat → Nat → Nat) (j : Nat) : NN (15 * nrm k v j - 4 * nrm k v (j + 1)) := by
  have hr := (A_resp k v j).1
  have hs := (A_resp k v j).2
  have e : nrm k v (j + 1) = nrm k v j +
      sumV k (fun u => (A k v j (sub u (cv 1 (v j)))).1 * (A k v j (sub u (cv 1 (v j)))).1 +
        (A k v j (sub u (cv 1 (v j)))).2 * (A k v j (sub u (cv 1 (v j)))).2) +
      2 * sumV k (fun u => (A k v j u).2 * (A k v j (sub u (cv 1 (v j)))).1 - (A k v j u).1 * (A k v j (sub u (cv 1 (v j)))).2) := by
    unfold nrm
    show sumV k (fun u => ((A k v j u).1 - (A k v j (sub u (cv 1 (v j)))).2) * ((A k v j u).1 - (A k v j (sub u (cv 1 (v j)))).2) +
      ((A k v j u).2 + (A k v j (sub u (cv 1 (v j)))).1) * ((A k v j u).2 + (A k v j (sub u (cv 1 (v j)))).1)) = _
    rw [sumV_congr k _ _ (fun u => pt _ _ _ _), sumV_add, sumV_add, sumV_cmul]
  have hsh : sumV k (fun u => (A k v j (sub u (cv 1 (v j)))).1 * (A k v j (sub u (cv 1 (v j)))).1 +
        (A k v j (sub u (cv 1 (v j)))).2 * (A k v j (sub u (cv 1 (v j)))).2) = nrm k v j :=
    sum_shift k (fun u => (A k v j u).1 * (A k v j u).1 + (A k v j u).2 * (A k v j u).2)
      (cv 1 (v j)) (fun u u' h => by
        show (A k v j u).1 * (A k v j u).1 + (A k v j u).2 * (A k v j u).2 =
          (A k v j u').1 * (A k v j u').1 + (A k v j u').2 * (A k v j u').2
        have e1 : (A k v j u).1 = (A k v j u').1 := hr u u' h
        have e2 : (A k v j u).2 = (A k v j u').2 := hs u u' h
        rw [e1, e2])
  rw [e, hsh, l3]
  have ob := orbit_bound k (v j) (fun u => (A k v j u).1) (fun u => (A k v j u).2) hr hs
  rw [sumV_add] at ob
  show NN (7 * nrm k v j - 8 * _ + 4 * (nrm k v j - nrm k v j))
  rw [show nrm k v j - nrm k v j = 0 by lib_int, show (4 : Int) * 0 = 0 by rfl, Int.add_zero]
  unfold nrm; rw [sumV_add]; exact ob

end LibAccZ6Dp

#print axioms LibAccZ6Dp.isZ_resp
#print axioms LibAccZ6Dp.A_resp
#print axioms LibAccZ6Dp.pt
#print axioms LibAccZ6Dp.l3
#print axioms LibAccZ6Dp.nrm_step
