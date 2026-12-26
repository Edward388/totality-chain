/-
  lib/acc/AccTB6M.lean — T46 shared library, P vs NP cell 5' (round 1015, W66mix step 3).
  **Mixed MOD_6 circuits: Tardos-Barrington with large gates of even weight** (tb6M). Small gates g i of fan-in <= s
  among the first (s+1) m inputs, plus B large MOD_6 gates with even weights w b z and arbitrary output functions h b.
  If the mod-6 count of the gates that are on separates the origin from every nonzero input among the first (s+1) m,
  then m <= (2^(s+1) + B) (2s). Large gates are constant on the ladder points (big_zero): their weighted count is
  even, and 0 mod 3 because each chosen block subset is a zero of the gate's F_3 linear form (wsum_ptB, linEv_val);
  then AccTB6B.tb6B applies. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccTB6B
import lib.acc.AccTBFan
import lib.acc.AccFormTab
namespace LibAccTB6M
set_option autoImplicit false
open DetChain
open LibMod (ZN znR md)
open LibAccSqZero (Sq sqR)
open LibAccCube1 (sq1R ev)
open LibAccTopDeg (degLe)

open LibAccInterp (cntS)
open LibAccTBStep (K3)
open LibAccTBLadder (inBlk ptB inBlk_lo inBlk_of ptB_out)
open LibAccTB6 (cnt cnt_congr ptB_at)
open LibAccALMTop (lin)
open LibAccALMSol (linEv ev_lin)

/-- Weighted count of the inputs z < n that are on. -/
def wsum (w : Nat → Nat) (x : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => wsum w x n + cond (x n) (w n) 0

theorem wsum_split (w : Nat → Nat) (x : Nat → Bool) (a : Nat) : ∀ b,
    wsum w x (a + b) = wsum w x a + wsum (fun l => w (a + l)) (fun l => x (a + l)) b
  | 0 => rfl
  | b + 1 => by
    show wsum w x (a + b) + cond (x (a + b)) (w (a + b)) 0
      = wsum w x a + (wsum (fun l => w (a + l)) (fun l => x (a + l)) b + cond (x (a + b)) (w (a + b)) 0)
    rw [wsum_split w x a b, Nat.add_assoc]

theorem wsum_congr (w : Nat → Nat) (x y : Nat → Bool) : ∀ n, (∀ z, z < n → x z = y z) → wsum w x n = wsum w y n
  | 0, _ => rfl
  | n + 1, h => by
    show wsum w x n + cond (x n) (w n) 0 = wsum w y n + cond (y n) (w n) 0
    rw [wsum_congr w x y n (fun z hz => h z (Nat.lt_succ_of_lt hz)), h n (Nat.lt_succ_self n)]

theorem wsum_false (w : Nat → Nat) : ∀ n, wsum w (fun _ => false) n = 0
  | 0 => rfl
  | n + 1 => by show wsum w (fun _ => false) n + 0 = 0; rw [wsum_false w n]

theorem wsum_out (w : Nat → Nat) (x : Nat → Bool) : ∀ n, (∀ z, z < n → x z = false) → wsum w x n = 0
  | n, h => by rw [wsum_congr w x (fun _ => false) n h, wsum_false]

/-- Even weights give an even weighted count. -/
theorem wsum_even (w : Nat → Nat) (x : Nat → Bool) : ∀ n, (∀ z, z < n → md 2 (w z) = 0) → md 2 (wsum w x n) = 0
  | 0, _ => rfl
  | n + 1, h => by
    show md 2 (wsum w x n + cond (x n) (w n) 0) = 0
    rw [LibMod.md_add (by decide : 0 < 2), wsum_even w x n (fun z hz => h z (Nat.lt_succ_of_lt hz))]
    cases x n
    · rfl
    · show md 2 (0 + md 2 (w n)) = 0; rw [h n (Nat.lt_succ_self n)]; rfl

/-- The F_3 linear form computes the weighted count mod 3. -/
theorem linEv_val (w : Nat → Nat) (q : Nat → Bool) : ∀ n,
    (linEv K3 (fun l => LibMod.mk 2 (w l)) q n).val = md 3 (wsum w q n)
  | 0 => rfl
  | n + 1 => by
    show md 3 ((linEv K3 (fun l => LibMod.mk 2 (w l)) q n).val + (cond (q n) (LibMod.mk 2 (w n)) (LibMod.mk 2 0)).val)
      = md 3 (wsum w q n + cond (q n) (w n) 0)
    rw [linEv_val w q n, LibMod.md_add (by decide : 0 < 3) (wsum w q n)]
    cases q n
    · rfl
    · rfl

theorem wsum_and (w : Nat → Nat) (q : Nat → Bool) (e : Bool) : ∀ n,
    wsum w (fun l => e && q l) n = cond e (wsum w q n) 0
  | 0 => by cases e <;> rfl
  | n + 1 => by
    show wsum w (fun l => e && q l) n + cond (e && q n) (w n) 0 = cond e (wsum w q n + cond (q n) (w n) 0) 0
    rw [wsum_and w q e n]; cases e <;> rfl

/-- On a ladder point, the weighted count over the k blocks is a sum of the block counts of the chosen subsets. -/
theorem wsum_ptB (m : Nat) (qs : Nat → Nat → Bool) (ε : Nat → Bool) (w : Nat → Nat) (c : Nat) :
    ∀ k, (∀ j, j < k → md 3 (wsum (fun l => w (j * m + l)) (qs j) m) = 0) →
      md 3 (wsum w (ptB m qs ε c) (k * m)) = 0 ∨ c < k
  | 0, _ => .inl (by rw [Nat.zero_mul]; rfl)
  | k + 1, h => by
    match Nat.lt_or_ge c (k + 1) with
    | .inl hc => exact .inr hc
    | .inr hc =>
      left
      rw [Nat.succ_mul, wsum_split]
      have e2 : wsum (fun l => w (k * m + l)) (fun l => ptB m qs ε c (k * m + l)) m
          = wsum (fun l => w (k * m + l)) (fun l => ε k && qs k l) m :=
        wsum_congr _ _ _ m (fun l hl => ptB_at m qs ε c k l (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hc) hl)
      rw [e2, wsum_and, LibMod.md_add (by decide : 0 < 3)]
      match wsum_ptB m qs ε w c k (fun j hj => h j (Nat.lt_succ_of_lt hj)) with
      | .inr hk => exact absurd (Nat.lt_of_lt_of_le hk (Nat.le_of_succ_le hc)) (Nat.lt_irrefl c)
      | .inl h0 =>
        rw [h0]
        cases ε k
        · rfl
        · show md 3 (0 + md 3 (wsum (fun l => w (k * m + l)) (qs k) m)) = 0
          rw [h k (Nat.lt_succ_self k)]; rfl

/-- **Large MOD_6 gates with even weights are constant on the ladder points.** Let gate b have weights w b z on
    the positions z < k m (even), and let every chosen subset qs j be a zero of the F_3 linear form of gate b on
    block j. Then at every ladder point the weighted count of gate b is 0 mod 6. -/
theorem big_zero (m k : Nat) (qs : Nat → Nat → Bool) (ε : Nat → Bool) (w : Nat → Nat)
    (hev : ∀ z, z < k * m → md 2 (w z) = 0)
    (hL : ∀ j, j < k → ev K3 m (lin K3 (fun l => LibMod.mk 2 (w (j * m + l))) m) (qs j) = K3.zero) :
    md 6 (wsum w (ptB m qs ε k) (k * m)) = 0 := by
  have h3 : md 3 (wsum w (ptB m qs ε k) (k * m)) = 0 := by
    match wsum_ptB m qs ε w k k (fun j hj => by
      rw [← linEv_val (fun l => w (j * m + l)) (qs j) m, ← ev_lin, hL j hj]; rfl) with
    | .inl h => exact h
    | .inr h => exact absurd h (Nat.lt_irrefl k)
  exact LibAccFormTab.md6_of _ (wsum_even w _ _ hev) h3

open LibAccTB6B (tb6B)
open LibAccTBFan (blk_le touch_le)

theorem cnt_congrB (c c' : Nat → Bool) : ∀ r, (∀ i, i < r → c i = c' i) → cnt c r = cnt c' r
  | 0, _ => rfl
  | r + 1, h => by
    show cnt c r + cond (c r) 1 0 = cnt c' r + cond (c' r) 1 0
    rw [cnt_congrB c c' r (fun i hi => h i (Nat.lt_succ_of_lt hi)), h r (Nat.lt_succ_self r)]

theorem linEv_false (c : Nat → Nat) (n : Nat) : linEv K3 (fun l => LibMod.mk 2 (c l)) (fun _ => false) n = K3.zero :=
  LibMod.ext 2 (by rw [linEv_val, wsum_false]; rfl)

/-- **Mixed MOD_6 circuits (Tardos-Barrington with B large gates).** Small gates g i (fan-in <= s among the first
    (s+1) m inputs) and B large MOD_6 gates with even weights w b z on those inputs and output functions h b. If the
    mod-6 count of all gates that are on separates the origin from every nonzero input among the first (s+1) m, then
    m <= (2^(s+1) + B) (2s). -/
theorem tb6M (r m s B : Nat) (hs : 1 ≤ s) (g : Nat → (Nat → Bool) → Bool) (S : Nat → Nat → Bool)
    (hg : ∀ i x y, (∀ z, S i z = true → x z = y z) → g i x = g i y)
    (hfan : ∀ i, cntS (S i) ((s + 1) * m) ≤ s)
    (h : Nat → Nat → Bool) (w : Nat → Nat → Nat) (hev : ∀ b z, z < (s + 1) * m → md 2 (w b z) = 0)
    (hSep : ∀ x, (∃ z, z < (s + 1) * m ∧ x z = true) →
      md 6 (cnt (fun i => g i x) r + cnt (fun b => h b (md 6 (wsum (w b) x ((s + 1) * m)))) B)
        ≠ md 6 (cnt (fun i => g i (fun _ => false)) r
          + cnt (fun b => h b (md 6 (wsum (w b) (fun _ => false) ((s + 1) * m)))) B)) :
    m ≤ (2 ^ (s + 1) + B) * (s + s) :=
  tb6B r m s g S hg
    (fun i j hj => Nat.le_trans (blk_le (S i) m j ((s + 1) * m) (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right m hj)) (hfan i))
    (fun i => Nat.le_trans (touch_le (S i) m (s + 1)) (hfan i))
    B (fun b j => lin K3 (fun l => LibMod.mk 2 (w b (j * m + l))) m)
    (fun b j => LibAccTopDeg.degLe_mono K3 m _ 1 s (LibAccALMTop.degLe_lin K3 _ m) hs)
    (fun b j => by rw [ev_lin]; exact linEv_false _ m)
    (fun x => cnt (fun b => h b (md 6 (wsum (w b) x ((s + 1) * m)))) B)
    (fun qs hLz ε => cnt_congrB _ _ B (fun b hb => by
      show h b (md 6 (wsum (w b) (ptB m qs ε (s + 1)) ((s + 1) * m))) = h b (md 6 (wsum (w b) (fun _ => false) ((s + 1) * m)))
      rw [big_zero m (s + 1) qs ε (w b) (hev b) (fun j hj => hLz j hj b hb), wsum_false]; rfl))
    hSep

end LibAccTB6M

#print axioms LibAccTB6M.wsum
#print axioms LibAccTB6M.wsum_split
#print axioms LibAccTB6M.wsum_congr
#print axioms LibAccTB6M.wsum_false
#print axioms LibAccTB6M.wsum_out
#print axioms LibAccTB6M.wsum_even
#print axioms LibAccTB6M.linEv_val
#print axioms LibAccTB6M.wsum_and
#print axioms LibAccTB6M.wsum_ptB
#print axioms LibAccTB6M.big_zero
#print axioms LibAccTB6M.cnt_congrB
#print axioms LibAccTB6M.linEv_false
#print axioms LibAccTB6M.tb6M
