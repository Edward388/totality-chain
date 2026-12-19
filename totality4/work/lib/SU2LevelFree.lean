/-
  lib/SU2LevelFree.lean — T46 shared library: level-k walk counts W_k(m, n) (lib/SU2Walks) and their total over the
  end point, for every length m, in free walk counts Fr (lib/SU2PathRefl) summed over translates by K = 2k + 4.
    F k J m x      Σ_(j<J) Fr(m, x + jK)
    A_F            A k J m x + F k J m (x+2) = F k J m x
    F_step         F k J (m+1) (x+1) = F k J m x + F k J m (x+2)
    level_free     n + r = 2k + 2, n ≤ k + 1, J = m + 1  ->  W_k(m, n) + F(r) + F(n+2) = F(n) + F(r+2)
    tel            Σ_(i<N) A(a+i) + (F(a+N) + F(a+N+1)) = F(a) + F(a+1)
    sN_rel         w n + g i = h n whenever n + i + 1 = N  ->  Σ w + Σ g = Σ h  (sum against a reversed sum)
    level_tot_A    Σ_(n≤k) W_k(m, n) + Σ_(i≤k) A(k+2+i) = Σ_(n≤k) A(n)
    level_tot      Σ_(n≤k) W_k(m, n) + (F(k+1) + 2 F(k+2) + F(k+3)) = F(0) + F(1) + F(2k+3) + F(2k+4)
    lfree_check    spot checks
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SU2LevelImg

namespace LibSU2LevelFree
open LibSatoTateExp (Bf)
open LibSU2Walks LibSU2WalkImages LibSU2BfConv LibSU2PathCK LibSU2PathSym LibSU2PathRefl LibSU2LevelRefl LibSU2LevelImg

/-- Σ_(j<J) Fr(m, x + j (2k + 4)). -/
def F (k J m x : Nat) : Nat := sN (fun j => Fr m (x + j * (k + k + 4))) J

/-- **Ballot form of the image sums.** -/
theorem A_F (k J m x : Nat) : A k J m x + F k J m (x + 2) = F k J m x := by
  unfold A F
  rw [← sN_add]
  exact sN_congr _ _ (fun j => by
    rw [show x + 2 + j * (k + k + 4) = x + j * (k + k + 4) + 2 by lib_nat, Pw_Bf, ballot]) J

theorem F_step (k J m x : Nat) : F k J (m + 1) (x + 1) = F k J m x + F k J m (x + 2) := by
  unfold F
  rw [← sN_add]
  exact sN_congr _ _ (fun j => by
    rw [show x + 1 + j * (k + k + 4) = (x + j * (k + k + 4)) + 1 by lib_nat, Fr_succ,
      show x + j * (k + k + 4) + 2 = x + 2 + j * (k + k + 4) by lib_nat]) J

/-- **W_k(m, n) in free walk counts, every m.** -/
theorem level_free (k m n r : Nat) (hs : n + r = k + k + 2) (hn : n ≤ k + 1) :
    W k m n + F k (m + 1) m r + F k (m + 1) m (n + 2) = F k (m + 1) m n + F k (m + 1) m (r + 2) := by
  rw [← A_F k (m + 1) m n, ← A_F k (m + 1) m r, ← level_exact k m n r hs hn]
  generalize W k m n = a; generalize A k (m + 1) m r = b
  generalize F k (m + 1) m (r + 2) = c; generalize F k (m + 1) m (n + 2) = d
  lib_nat

/-- **Telescoping in steps of two.** -/
theorem tel (k J m a : Nat) : ∀ N,
    sN (fun i => A k J m (a + i)) N + (F k J m (a + N) + F k J m (a + N + 1)) = F k J m a + F k J m (a + 1)
  | 0 => Nat.zero_add _
  | N + 1 => by
    have ih := tel k J m a N
    have h := A_F k J m (a + N)
    show sN (fun i => A k J m (a + i)) N + A k J m (a + N) + (F k J m (a + N + 1) + F k J m (a + N + 2)) = _
    rw [← ih, ← h]
    generalize sN (fun i => A k J m (a + i)) N = s; generalize A k J m (a + N) = p
    generalize F k J m (a + N + 1) = q; generalize F k J m (a + N + 2) = t
    lib_nat

/-- **A sum against a reversed sum.** -/
theorem sN_rel (g : Nat → Nat) : ∀ N (w h : Nat → Nat), (∀ n i, n + i + 1 = N → w n + g i = h n) →
    sN w N + sN g N = sN h N
  | 0, _, _, _ => rfl
  | N + 1, w, h, H => by
    have h0 := H 0 N (by rw [Nat.zero_add])
    have ih := sN_rel g N (fun n => w (n + 1)) (fun n => h (n + 1)) (fun n i e => H (n + 1) i (by
      rw [← e]; lib_nat))
    rw [sN_front w N, sN_front h N, ← h0, ← ih]
    show w 0 + sN (fun n => w (n + 1)) N + (sN g N + g N) = _
    generalize w 0 = a; generalize sN (fun n => w (n + 1)) N = b; generalize sN g N = c; generalize g N = d
    lib_nat

/-- **Total over the end point, image sums.** -/
theorem level_tot_A (k m : Nat) :
    sN (fun n => W k m n) (k + 1) + sN (fun i => A k (m + 1) m (k + 2 + i)) (k + 1)
      = sN (fun n => A k (m + 1) m (0 + n)) (k + 1) :=
  sN_rel (fun i => A k (m + 1) m (k + 2 + i)) (k + 1) _ _ (fun n i e => by
    show W k m n + A k (m + 1) m (k + 2 + i) = A k (m + 1) m (0 + n)
    rw [Nat.zero_add]
    have e' : n + i = k := Nat.succ.inj e
    exact level_exact k m n (k + 2 + i) (by
      rw [show n + (k + 2 + i) = n + i + (k + 2) by lib_nat, e']; lib_nat)
      (Nat.le_succ_of_le (Nat.le.intro e')))

/-- **Total number of level-k walks of length m from 0, every m, in free walk counts.** -/
theorem level_tot (k m : Nat) :
    sN (fun n => W k m n) (k + 1)
        + (F k (m + 1) m (k + 1) + 2 * F k (m + 1) m (k + 2) + F k (m + 1) m (k + 3))
      = F k (m + 1) m 0 + F k (m + 1) m 1 + F k (m + 1) m (k + k + 3) + F k (m + 1) m (k + k + 4) := by
  have h := level_tot_A k m
  have h1 := tel k (m + 1) m 0 (k + 1)
  have h2 := tel k (m + 1) m (k + 2) (k + 1)
  rw [← h, show 0 + (k + 1) = k + 1 by lib_nat] at h1
  rw [show k + 2 + (k + 1) = k + k + 3 by lib_nat] at h2
  show _ = F k (m + 1) m 0 + F k (m + 1) m (0 + 1) + _ + _
  rw [← h1]
  show sN (fun n => W k m n) (k + 1)
      + (F k (m + 1) m (k + 1) + 2 * F k (m + 1) m (k + 2) + F k (m + 1) m (k + 2 + 1)) = _
  have e : sN (fun i => A k (m + 1) m (k + 2 + i)) (k + 1) + F k (m + 1) m (k + k + 3) + F k (m + 1) m (k + k + 4)
      = F k (m + 1) m (k + 2) + F k (m + 1) m (k + 2 + 1) := (Nat.add_assoc _ _ _).trans h2
  show _ = sN (fun n => W k m n) (k + 1) + sN (fun i => A k (m + 1) m (k + 2 + i)) (k + 1)
      + (F k (m + 1) m (k + 1) + F k (m + 1) m (k + 2)) + F k (m + 1) m (k + k + 3) + F k (m + 1) m (k + k + 4)
  generalize sN (fun n => W k m n) (k + 1) = w
  generalize sN (fun i => A k (m + 1) m (k + 2 + i)) (k + 1) = s at e ⊢
  generalize F k (m + 1) m (k + 1) = a
  generalize F k (m + 1) m (k + 2) = b at e ⊢
  generalize F k (m + 1) m (k + 2 + 1) = c at e ⊢
  generalize F k (m + 1) m (k + k + 3) = p at e ⊢
  generalize F k (m + 1) m (k + k + 4) = q at e ⊢
  rw [show w + (a + 2 * b + c) = w + a + b + (b + c) by lib_nat, ← e]
  lib_nat

/-- **Spot checks (level 2, length 6: 8 walks; level 1, length 8: 1 walk).** -/
theorem lfree_check : sN (fun n => W 2 6 n) 3 = 8 ∧ F 2 7 6 3 + 2 * F 2 7 6 4 + F 2 7 6 5 = 12 ∧
    F 2 7 6 0 + F 2 7 6 1 + F 2 7 6 7 + F 2 7 6 8 = 20 ∧ sN (fun n => W 1 8 n) 2 = 1 := by decide

end LibSU2LevelFree

#print axioms LibSU2LevelFree.A_F
#print axioms LibSU2LevelFree.F_step
#print axioms LibSU2LevelFree.level_free
#print axioms LibSU2LevelFree.tel
#print axioms LibSU2LevelFree.sN_rel
#print axioms LibSU2LevelFree.level_tot_A
#print axioms LibSU2LevelFree.level_tot
#print axioms LibSU2LevelFree.lfree_check
