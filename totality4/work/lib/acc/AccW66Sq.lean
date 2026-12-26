/-
  lib/acc/AccW66Sq.lean — T46 shared library, P vs NP cell 5' (round 1338, the W66 bound with the threshold chosen).
  sq_of: if m (t + 1) <= 2 S for every t with 22 (t D + 2) <= m, and D >= 2, then m^2 <= 44 D S + 22 D m.
  w66_sq: for a depth-2 MOD_6 circuit (k large gates, small gates of fan-in at most D >= 2, top reading the number of
  gates on mod 6) computing the second count bit on n inputs there are M and distinct inputs ps with
  n <= (k+1)(k+2) M and m^2 <= 44 D sumDeg G ps + 22 D m, m = floor(M/(2k+1)). Lean 4 core only, no axioms.
-/
import lib.acc.AccW66Quad
namespace LibAccW66Sq
open LibMod (md dv)
open LibAccXm6W (cntGW)
open LibAccB2Walsh (cntB)
open LibAccFull1Chk (b2t)
open LibAccUnitW (Nodup LtL)
open LibAccIndepGreedy (FanL sumDeg)

theorem sq_of (m S D : Nat) (hD : 2 ≤ D) (h : ∀ t : Nat, 22 * (t * D + 2) ≤ m → m * (t + 1) ≤ 2 * S) :
    m * m ≤ 44 * D * S + 22 * D * m := by
  have hE : 0 < 22 * D := Nat.mul_pos (by decide) (Nat.lt_of_lt_of_le (by decide) hD)
  have hs := LibMod.spec (22 * D) m
  have hr := LibMod.md_lt hE m
  generalize dv (22 * D) m = q at hs
  generalize md (22 * D) m = r at hs hr
  cases q with
  | zero =>
    have hm : m < 22 * D := by rw [hs, Nat.mul_zero, Nat.zero_add]; exact hr
    exact Nat.le_trans (Nat.mul_le_mul_right m (Nat.le_of_lt hm)) (Nat.le_add_left _ _)
  | succ q =>
    have h44 : 44 ≤ 22 * D := Nat.mul_le_mul_left 22 hD
    have ht : 22 * (q * D + 2) ≤ m := by
      have e1 : 22 * (q * D + 2) = 22 * D * q + 44 := by lib_nat
      have e2 : 22 * D * (q + 1) = 22 * D * q + 22 * D := by generalize 22 * D = E; lib_nat
      rw [e1]
      exact Nat.le_trans (Nat.add_le_add_left h44 _) (Nat.le_trans (Nat.le_of_eq e2.symm) (by rw [hs]; exact Nat.le_add_right _ _))
    have hq := h q ht
    have hm : m ≤ 22 * D * (q + 1) + 22 * D := by
      rw [hs]; exact Nat.add_le_add_left (Nat.le_of_lt hr) _
    have a : m * m ≤ m * (22 * D * (q + 1) + 22 * D) := Nat.mul_le_mul_left m hm
    have e : m * (22 * D * (q + 1) + 22 * D) = 22 * D * (m * (q + 1)) + 22 * D * m := by
      generalize 22 * D = E; generalize q + 1 = Q; lib_nat
    rw [e] at a
    have b : 22 * D * (m * (q + 1)) ≤ 22 * D * (2 * S) := Nat.mul_le_mul_left _ hq
    have e3 : 22 * D * (2 * S) = 44 * D * S := by generalize D = X; lib_nat
    rw [e3] at b
    exact Nat.le_trans a (Nat.add_le_add_right b _)

/-- **w66_sq.** -/
theorem w66_sq (n : Nat) (L G : List (List Nat × Nat)) (psi : Nat → Bool)
    (hc : ∀ x : List Bool, x.length = n → psi (md 6 (cntGW L x + cntGW G x)) = b2t (cntB x))
    (x : List Bool) (hx : x.length = n) (D : Nat) (hD : 2 ≤ D) (hfan : ∀ l : List Nat, Nodup l → FanL D l G) :
    ∃ M, n ≤ (L.length + 1) * (L.length + 2) * M ∧ ∃ ps : List Nat, Nodup ps ∧ LtL n ps ∧
      dv (2 * L.length + 1) M * dv (2 * L.length + 1) M ≤ 44 * D * sumDeg G ps + 22 * D * dv (2 * L.length + 1) M := by
  obtain ⟨M, hM, ps, hnd, hlt, hb⟩ := LibAccW66Quad.w66_quad n L G psi hc x hx D hfan
  exact ⟨M, hM, ps, hnd, hlt, sq_of _ _ D hD hb⟩

end LibAccW66Sq

#print axioms LibAccW66Sq.sq_of
#print axioms LibAccW66Sq.w66_sq
