/-
  lib/acc/AccW66Quad.lean — T46 shared library, P vs NP cell 5' (round 1329, choosing the threshold in the W66 bound).
  half_bound: if m (t+1) <= S + 11 (t D + 2)(t + 1) and 22 (t D + 2) <= m then m (t + 1) <= 2 S.
  w66_quad: for a depth-2 MOD_6 circuit (k large gates, small gates of fan-in at most D) computing the second count
  bit on n inputs there are M with n <= (k+1)(k+2) M and inputs ps (distinct, below n) such that every t with
  22 (t D + 2) <= floor(M/(2k+1)) gives floor(M/(2k+1)) (t + 1) <= 2 sumDeg G ps. With t about m/(22 D) this is
  sumDeg >= m^2/(44 D) up to lower-order terms, m >= n/((k+1)(k+2)(2k+1)) - 1. Lean 4 core only, no axioms.
-/
import lib.acc.AccW66Iter
namespace LibAccW66Quad
open LibMod (md dv)
open LibAccXm6W (cntGW)
open LibAccB2Walsh (cntB)
open LibAccFull1Chk (b2t)
open LibAccUnitW (Nodup LtL)
open LibAccIndepGreedy (FanL sumDeg)
open LibAccF2Shrink (cntX)

theorem le_cancel (a b : Nat) : ∀ c : Nat, a + c ≤ b + c → a ≤ b
  | 0, h => h
  | c + 1, h => le_cancel a b c (Nat.le_of_succ_le_succ h)

theorem half_bound (m t S D : Nat) (h : m * (t + 1) ≤ S + 11 * (t * D + 2) * (t + 1)) (hm : 22 * (t * D + 2) ≤ m) :
    m * (t + 1) ≤ 2 * S := by
  generalize hA : m * (t + 1) = A at h
  generalize hB : 11 * (t * D + 2) * (t + 1) = B at h
  have h2B : 2 * B ≤ A := by
    rw [← hA, ← hB]
    have e : 2 * (11 * (t * D + 2) * (t + 1)) = 22 * (t * D + 2) * (t + 1) := by
      generalize t * D + 2 = X; lib_nat
    rw [e]; exact Nat.mul_le_mul_right _ hm
  have h2 : 2 * A ≤ 2 * S + 2 * B := by
    have e : 2 * (S + B) = 2 * S + 2 * B := by lib_nat
    rw [← e]; exact Nat.mul_le_mul_left 2 h
  have h3 : A + A ≤ 2 * S + A := by
    have e : 2 * A = A + A := by lib_nat
    rw [← e]; exact Nat.le_trans h2 (Nat.add_le_add_left h2B _)
  exact le_cancel A (2 * S) A (by rw [Nat.add_comm (2 * S) A] at h3; exact Nat.le_trans (Nat.le_of_eq (Nat.add_comm A A)) (Nat.le_trans h3 (Nat.le_of_eq (Nat.add_comm A (2 * S)))))

theorem cnt_ups (n : Nat) : cntX (fun _ => true) n = n := LibAccW66Forced.cnt_all n

/-- **w66_quad.** -/
theorem w66_quad (n : Nat) (L G : List (List Nat × Nat)) (psi : Nat → Bool)
    (hc : ∀ x : List Bool, x.length = n → psi (md 6 (cntGW L x + cntGW G x)) = b2t (cntB x))
    (x : List Bool) (hx : x.length = n) (D : Nat) (hfan : ∀ l : List Nat, Nodup l → FanL D l G) :
    ∃ M, n ≤ (L.length + 1) * (L.length + 2) * M ∧ ∃ ps : List Nat, Nodup ps ∧ LtL n ps ∧
      ∀ t : Nat, 22 * (t * D + 2) ≤ dv (2 * L.length + 1) M →
        dv (2 * L.length + 1) M * (t + 1) ≤ 2 * sumDeg G ps := by
  obtain ⟨M, hM, ps, hnd, hlt, hb⟩ := LibAccW66Iter.w66_iter n L G psi hc x hx D hfan (fun _ => true)
  rw [cnt_ups] at hM
  exact ⟨M, hM, ps, hnd, hlt, fun t ht => half_bound _ t _ D (hb t) ht⟩

end LibAccW66Quad

#print axioms LibAccW66Quad.le_cancel
#print axioms LibAccW66Quad.half_bound
#print axioms LibAccW66Quad.cnt_ups
#print axioms LibAccW66Quad.w66_quad
