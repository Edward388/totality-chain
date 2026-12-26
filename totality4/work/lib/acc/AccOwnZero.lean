/-
  lib/acc/AccOwnZero.lean — T46 shared library, P vs NP cell 5' (round 993, W66blk for t gates).
  **t gates owning 6^t inputs cannot tell a zero run from the all-ones input.** Let pos 0, ..., pos (M-1) be distinct
  inputs below n, and suppose every gate i < r is either one of gl 0, ..., gl (t-1) or has weight 0 on all of them.
  If 6^t <= M, some assignment with a zero keeps every gate's weighted sum mod 6 equal to its all-ones value
  (own_zero), so every MOD_6 gate and any top function give the all-ones output. Proof: base-6 codes of the prefix
  sums of the owner weights (AccDavBound.code, code_lt, code_inj) collide by AccPhpEq.php_eq; the run between the
  two prefixes is set to 0 (yb, sw_yb via sw_set) and its weights vanish mod 6 in every owner gate (AccFanin1.zsum,
  AccDavBound.md_cancel), while non-owner gates do not see the run. Consequence: any depth-2 circuit of MOD_6 gates
  computing AND, with any top, has fewer than 6^t inputs read only by any fixed t gates. Lean 4 core only, proofs by
  hand, no axioms.
-/
import lib.acc.AccBlkSep
import lib.acc.AccDavBound
namespace LibAccOwnZero
set_option autoImplicit false
open LibMod (md)
open LibAccDep2Sep (gsum gsum_congr)
open LibAccMod2Affine (sw sw_congr)

open LibAccBlkSep (yb)
open LibAccFanin1 (inZ zsum blt_t blt_f)

theorem yb_other (pos : Nat → Nat) (b : Nat → Bool) (x : Nat) : ∀ M, (∀ k, k < M → x ≠ pos k) → yb pos b M x = true
  | 0, _ => rfl
  | M + 1, h => by
    show cond (Nat.beq x (pos M)) (b M) (yb pos b M x) = true
    rw [LibAccSig3NLogN.beq_false_of_ne _ _ (h M (Nat.lt_succ_self M))]
    exact yb_other pos b x M (fun k hk => h k (Nat.lt_succ_of_lt hk))

theorem yb_atM (pos : Nat → Nat) (b : Nat → Bool) (M0 : Nat) (hinj : ∀ k k', k < M0 → k' < M0 → pos k = pos k' → k = k') :
    ∀ m, m ≤ M0 → ∀ k, k < m → yb pos b m (pos k) = b k
  | 0, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | m + 1, hm, k, hk => by
    show cond (Nat.beq (pos k) (pos m)) (b m) (yb pos b m (pos k)) = b k
    cases e : Nat.beq (pos k) (pos m)
    · have hkm : k ≠ m := fun q => by rw [q, LibMod.beq_self] at e; exact Bool.noConfusion e
      exact yb_atM pos b M0 hinj m (Nat.le_of_succ_le hm) k (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hkm)
    · have q := hinj k m (Nat.lt_of_lt_of_le hk hm) (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm) (Nat.eq_of_beq_eq_true e)
      rw [q]; rfl

/-- Setting one input that was 1 to c lowers the weighted sum by its weight when c is false. -/
theorem sw_set (a : Nat → Nat) (y : Nat → Bool) (x0 : Nat) (c : Bool) (hy : y x0 = true) : ∀ n, x0 < n →
    sw a (fun x => cond (Nat.beq x x0) c (y x)) n + cond c 0 (a x0) = sw a y n
  | 0, h => absurd h (Nat.not_lt_zero x0)
  | n + 1, h => by
    show sw a (fun x => cond (Nat.beq x x0) c (y x)) n + cond (cond (Nat.beq n x0) c (y n)) (a n) 0 + cond c 0 (a x0)
      = sw a y n + cond (y n) (a n) 0
    match Nat.lt_or_ge x0 n with
    | .inl hl =>
      rw [LibAccSig3NLogN.beq_false_of_ne _ _ (fun q => by rw [q] at hl; exact Nat.lt_irrefl x0 hl)]
      show sw a (fun x => cond (Nat.beq x x0) c (y x)) n + cond (y n) (a n) 0 + cond c 0 (a x0) = sw a y n + cond (y n) (a n) 0
      rw [Nat.add_right_comm, sw_set a y x0 c hy n hl]
    | .inr hg =>
      have e : x0 = n := Nat.le_antisymm (Nat.le_of_lt_succ h) hg
      rw [← e, LibMod.beq_self, hy,
        sw_congr a _ y x0 (fun k hk => by
          rw [LibAccSig3NLogN.beq_false_of_ne _ _ (fun q => by rw [q] at hk; exact Nat.lt_irrefl x0 hk)]; rfl)]
      show sw a y x0 + cond c (a x0) 0 + cond c 0 (a x0) = sw a y x0 + a x0
      cases c
      · show sw a y x0 + 0 + a x0 = sw a y x0 + a x0
        rw [Nat.add_zero]
      · rfl

/-- The weighted sum after zeroing the inputs pos k with b k = false (k < M) plus their weights is the all-ones sum. -/
theorem sw_yb (a : Nat → Nat) (pos : Nat → Nat) (b : Nat → Bool) (n M0 : Nat) (hpos : ∀ k, k < M0 → pos k < n)
    (hinj : ∀ k k', k < M0 → k' < M0 → pos k = pos k' → k = k') : ∀ M, M ≤ M0 →
    sw a (yb pos b M) n + gsum (fun k => cond (b k) 0 (a (pos k))) M = sw a (fun _ => true) n
  | 0, _ => by
    show sw a (yb pos b 0) n + 0 = sw a (fun _ => true) n
    rw [Nat.add_zero]; exact sw_congr a _ _ n (fun _ _ => rfl)
  | M + 1, hM => by
    have hlt : M < M0 := Nat.lt_of_succ_le hM
    have hy : yb pos b M (pos M) = true := yb_other pos b (pos M) M (fun k hk q =>
      absurd (hinj k M (Nat.lt_trans hk hlt) hlt q.symm) (Nat.ne_of_lt hk))
    have s1 := sw_set a (yb pos b M) (pos M) (b M) hy n (hpos M hlt)
    show sw a (yb pos b (M + 1)) n + (gsum (fun k => cond (b k) 0 (a (pos k))) M + cond (b M) 0 (a (pos M)))
      = sw a (fun _ => true) n
    have e : sw a (yb pos b (M + 1)) n = sw a (fun x => cond (Nat.beq x (pos M)) (b M) (yb pos b M x)) n := rfl
    rw [e, ← Nat.add_assoc, Nat.add_right_comm, s1]
    exact sw_yb a pos b n M0 hpos hinj M (Nat.le_of_lt hlt)

theorem gs_zero_of (f : Nat → Nat) : ∀ M, (∀ k, k < M → f k = 0) → gsum f M = 0
  | 0, _ => rfl
  | M + 1, h => by
    show gsum f M + f M = 0
    rw [gs_zero_of f M (fun k hk => h k (Nat.lt_succ_of_lt hk)), h M (Nat.lt_succ_self M)]

/-- **t gates owning 6^t inputs.** Let pos 0, ..., pos (M-1) be distinct inputs and suppose every gate i < r either
    is one of gl 0, ..., gl (t-1) or has weight 0 on all of them. If 6^t <= M, some input with a zero leaves every
    gate's weighted sum unchanged mod 6 (so every gate, and any top, gives the all-ones value): pigeonhole on the
    base-6 codes of the prefix sums (AccDavBound.code, AccPhpEq.php_eq) gives a run whose weights vanish mod 6 in all t
    owner gates. -/
theorem own_zero (a : Nat → Nat → Nat) (r n M t : Nat) (pos gl : Nat → Nat)
    (hpos : ∀ k, k < M → pos k < n) (hinj : ∀ k k', k < M → k' < M → pos k = pos k' → k = k')
    (hG : ∀ i, i < r → (∃ j, j < t ∧ gl j = i) ∨ (∀ k, k < M → a i (pos k) = 0)) (hM : 6 ^ t ≤ M) :
    ∃ y : Nat → Bool, (∃ x, x < n ∧ y x = false) ∧
      ∀ i, i < r → md 6 (sw (a i) y n) = md 6 (sw (a i) (fun _ => true) n) := by
  let P : Nat → Nat → Nat := fun m j => gsum (fun k => a (gl j) (pos k)) m
  have hcl : ∀ m, m ≤ 6 ^ t → LibAccDavBound.code 6 (P m) t < 6 ^ t := fun m _ =>
    LibAccDavBound.code_lt 6 (by decide) (P m) t
  obtain ⟨m1, m2, h12, h2, he⟩ := LibAccPhpEq.php_eq (6 ^ t) (fun m => LibAccDavBound.code 6 (P m) t) hcl
  have hm2 : m2 ≤ M := Nat.le_trans h2 hM
  have hres := LibAccDavBound.code_inj 6 (by decide) (P m1) (P m2) t he
  let b : Nat → Bool := fun k => !inZ m1 m2 k
  refine ⟨yb pos b M, ⟨pos m1, hpos m1 (Nat.lt_of_lt_of_le h12 hm2), ?_⟩, fun i hi => ?_⟩
  · rw [yb_atM pos b M hinj M (Nat.le_refl M) m1 (Nat.lt_of_lt_of_le h12 hm2)]
    show (!(Nat.blt m1 m2 && !Nat.blt m1 m1)) = false
    rw [blt_t h12, blt_f (Nat.le_refl m1)]; rfl
  · have base := sw_yb (a i) pos b n M hpos hinj M (Nat.le_refl M)
    have hR : gsum (fun k => cond (b k) 0 (a i (pos k))) M = gsum (fun k => cond (inZ m1 m2 k) (a i (pos k)) 0) M :=
      LibAccW66Cube.gs_eq _ _ M (fun k _ => by
        show cond (!inZ m1 m2 k) 0 (a i (pos k)) = cond (inZ m1 m2 k) (a i (pos k)) 0
        cases inZ m1 m2 k <;> rfl)
    rw [hR] at base
    rw [← base]
    match hG i hi with
    | .inr hz =>
      rw [gs_zero_of _ M (fun k _ => by rw [hz k (by assumption)]; cases inZ m1 m2 k <;> rfl), Nat.add_zero]
    | .inl ⟨j, hj, hgj⟩ =>
      subst hgj
      have zs := (zsum (fun k => a (gl j) (pos k)) m1 m2 (Nat.le_of_lt h12) M).2.2 hm2
      have hP : md 6 (gsum (fun k => a (gl j) (pos k)) m1) = md 6 (gsum (fun k => a (gl j) (pos k)) m2) := hres j hj
      have hdv : 6 ∣ gsum (fun k => cond (inZ m1 m2 k) (a (gl j) (pos k)) 0) M := by
        apply LibAccDavBound.md_cancel 6 (by decide) (gsum (fun k => a (gl j) (pos k)) m1)
        rw [Nat.add_comm, zs]; exact hP.symm
      obtain ⟨q, hq⟩ := hdv
      rw [hq, LibMod.md_add_mul (by decide)]

end LibAccOwnZero

#print axioms LibAccOwnZero.yb_other
#print axioms LibAccOwnZero.yb_atM
#print axioms LibAccOwnZero.sw_set
#print axioms LibAccOwnZero.sw_yb
#print axioms LibAccOwnZero.gs_zero_of
#print axioms LibAccOwnZero.own_zero
