/-
  lib/acc/AccCDCover.lean — T46 shared library, P vs NP cell 5' (round 457, wall W60: size control of zero-sum blocks).
  Subset sums modulo a prime q = k + 1 (Cauchy-Davenport for subset sums): if f 0, ..., f (k-1) are all nonzero mod q,
  every residue c is a subset sum, md q (sw f e k) = md q c for some selection e (cd_cover). Proof: ss k f N c says
  that c is a subset sum of the first N terms (ss_spec); its set of residues contains 0 and grows by one at each new
  term unless it is closed under adding f N (cnt_grow), and a closed set containing 0 is everything because f N has an
  inverse mod q (LibCRT.inv_mod, closed_full). With q - 1 disjoint zero-sum blocks of sizes nonzero mod q this gives a
  zero-sum union of size = 1 mod q (the size condition of the block substitution AccDepBlk).
    ss, beq_true', or_true_cases, cond_le, ft, ss_spec, ss_mono, ss_md, ss_zero, cntB, cntB_le, cntB_mono, cntB_lt, cntB_full, chk, chk_true, chk_false,
    closed_mul, closed_full, cntB_true, cntB_false, cnt_grow, cd_cover
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CRT
import lib.acc.AccDepModP
namespace LibAccCDCover
set_option autoImplicit false
open LibMod
open LibAccMod2Affine (sw sw_congr)

/-- c is a subset sum (mod k + 1) of f 0, ..., f (N - 1); k * b stands for - b. -/
def ss (k : Nat) (f : Nat → Nat) : Nat → Nat → Bool
  | 0 => fun c => Nat.beq (md (k + 1) c) 0
  | N + 1 => fun c => ss k f N c || ss k f N (c + k * f N)

theorem beq_true' {x y : Nat} (h : Nat.beq x y = true) : x = y := LibMod.beq_true h

theorem or_true_cases {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a
  · exact Or.inr h
  · exact Or.inl rfl

theorem ss_spec (k : Nat) (f : Nat → Nat) : ∀ N c, ss k f N c = true → ∃ e : Nat → Bool, md (k + 1) (sw f e N) = md (k + 1) c
  | 0, c, h => ⟨fun _ => false, by
      show md (k + 1) 0 = md (k + 1) c
      rw [beq_true' h, md_of_lt (pos k) (pos k)]⟩
  | N + 1, c, h => by
    rcases or_true_cases h with h1 | h2
    · obtain ⟨e, he⟩ := ss_spec k f N c h1
      refine ⟨fun t => cond (Nat.beq t N) false (e t), ?_⟩
      show md (k + 1) (sw f (fun t => cond (Nat.beq t N) false (e t)) N + cond (cond (Nat.beq N N) false (e N)) (f N) 0) = _
      rw [beq_self N, sw_congr f _ e N (fun t ht => by rw [LibAccMod2Affine.beq_ne (Nat.ne_of_lt ht)]; rfl)]
      exact (congrArg (md (k + 1)) (Nat.add_zero (sw f e N))).trans he
    · obtain ⟨e, he⟩ := ss_spec k f N _ h2
      refine ⟨fun t => cond (Nat.beq t N) true (e t), ?_⟩
      show md (k + 1) (sw f (fun t => cond (Nat.beq t N) true (e t)) N + cond (cond (Nat.beq N N) true (e N)) (f N) 0) = _
      rw [beq_self N, sw_congr f _ e N (fun t ht => by rw [LibAccMod2Affine.beq_ne (Nat.ne_of_lt ht)]; rfl)]
      show md (k + 1) (sw f e N + f N) = _
      rw [← md_add_l (pos k), he, md_add_l (pos k)]
      have e2 : c + k * f N + f N = c + (k + 1) * f N := by
        rw [Nat.add_assoc, Nat.succ_mul]
      rw [e2, md_add_mul (pos k)]

theorem ss_mono (k : Nat) (f : Nat → Nat) (N c : Nat) (h : ss k f N c = true) : ss k f (N + 1) c = true := by
  show (ss k f N c || _) = true
  rw [h]; rfl

theorem ss_md (k : Nat) (f : Nat → Nat) : ∀ N c, ss k f N (md (k + 1) c) = ss k f N c
  | 0, c => by show Nat.beq (md (k + 1) (md (k + 1) c)) 0 = Nat.beq (md (k + 1) c) 0; rw [md_md (pos k)]
  | N + 1, c => by
    show (ss k f N (md (k + 1) c) || ss k f N (md (k + 1) c + k * f N)) = (ss k f N c || ss k f N (c + k * f N))
    rw [ss_md k f N c, ← ss_md k f N (md (k + 1) c + k * f N), md_add_l (pos k), ss_md k f N (c + k * f N)]

theorem ss_zero (k : Nat) (f : Nat → Nat) : ∀ N, ss k f N 0 = true
  | 0 => by show Nat.beq (md (k + 1) 0) 0 = true; rw [md_of_lt (pos k) (pos k)]; rfl
  | N + 1 => ss_mono k f N 0 (ss_zero k f N)

/-- number of c < m with A c. -/
def cntB (A : Nat → Bool) : Nat → Nat
  | 0 => 0
  | m + 1 => cntB A m + cond (A m) 1 0

theorem cond_le (b : Bool) : cond b 1 0 ≤ 1 := by cases b <;> decide

theorem cntB_le (A : Nat → Bool) : ∀ m, cntB A m ≤ m
  | 0 => Nat.le_refl 0
  | m + 1 => Nat.add_le_add (cntB_le A m) (cond_le (A m))

theorem cntB_mono (A B : Nat → Bool) : ∀ m, (∀ c, c < m → A c = true → B c = true) → cntB A m ≤ cntB B m
  | 0, _ => Nat.le_refl 0
  | m + 1, h => by
    refine Nat.add_le_add (cntB_mono A B m (fun c hc => h c (Nat.lt_succ_of_lt hc))) ?_
    cases hA : A m
    · exact Nat.zero_le _
    · rw [h m (Nat.lt_succ_self m) hA]; exact Nat.le_refl 1

theorem cntB_lt (A B : Nat → Bool) : ∀ m, (∀ c, c < m → A c = true → B c = true) →
    ∀ c0, c0 < m → B c0 = true → A c0 = false → cntB A m + 1 ≤ cntB B m
  | 0, _, c0, h0, _, _ => absurd h0 (Nat.not_lt_zero c0)
  | m + 1, h, c0, h0, hB, hA => by
    have hm := fun c (hc : c < m) => h c (Nat.lt_succ_of_lt hc)
    match Nat.lt_or_ge c0 m with
    | .inl l =>
      have ih := cntB_lt A B m hm c0 l hB hA
      show cntB A m + cond (A m) 1 0 + 1 ≤ cntB B m + cond (B m) 1 0
      have t : cond (A m) 1 0 ≤ cond (B m) 1 0 := by
        cases hAm : A m
        · exact Nat.zero_le _
        · rw [h m (Nat.lt_succ_self m) hAm]; exact Nat.le_refl 1
      rw [Nat.add_right_comm]
      exact Nat.add_le_add ih t
    | .inr g =>
      have e : c0 = m := Nat.le_antisymm (Nat.le_of_lt_succ h0) g
      rw [e] at hB hA
      show cntB A m + cond (A m) 1 0 + 1 ≤ cntB B m + cond (B m) 1 0
      rw [hA, hB]
      exact Nat.add_le_add_right (cntB_mono A B m hm) 1

theorem cntB_full (A : Nat → Bool) (m : Nat) (h : m ≤ cntB A m) : ∀ c, c < m → A c = true := by
  intro c hc
  cases hA : A c
  · have t := cntB_lt A (fun _ => true) m (fun _ _ _ => rfl) c hc rfl hA
    have u : cntB (fun _ => true) m ≤ m := cntB_le _ m
    exact absurd (Nat.le_trans (Nat.succ_le_succ h) (Nat.le_trans t u)) (Nat.not_succ_le_self m)
  · rfl

theorem ft (h : false = true) : False := Bool.noConfusion h

/-- is there c < m with B c and not A c ? -/
def chk (A B : Nat → Bool) : Nat → Bool
  | 0 => false
  | m + 1 => chk A B m || (B m && !A m)

theorem chk_true (A B : Nat → Bool) : ∀ m, chk A B m = true → ∃ c, c < m ∧ B c = true ∧ A c = false
  | 0, h => (ft h).elim
  | m + 1, h => by
    rcases or_true_cases h with h1 | h2
    · obtain ⟨c, hc, hb, ha⟩ := chk_true A B m h1
      exact ⟨c, Nat.lt_succ_of_lt hc, hb, ha⟩
    · refine ⟨m, Nat.lt_succ_self m, ?_, ?_⟩
      · cases hb : B m
        · rw [hb] at h2; exact (ft h2).elim
        · rfl
      · cases ha : A m
        · rfl
        · rw [ha, Bool.not_true, Bool.and_false] at h2; exact (ft h2).elim

theorem chk_false (A B : Nat → Bool) : ∀ m, chk A B m = false → ∀ c, c < m → B c = true → A c = true
  | 0, _, c, hc, _ => absurd hc (Nat.not_lt_zero c)
  | m + 1, h, c, hc, hb => by
    have h1 : chk A B m = false := by
      cases q : chk A B m
      · rfl
      · show true = false; rw [← h]; show true = (chk A B m || _); rw [q]; rfl
    match Nat.lt_or_ge c m with
    | .inl l => exact chk_false A B m h1 c l hb
    | .inr g =>
      have e : c = m := Nat.le_antisymm (Nat.le_of_lt_succ hc) g
      rw [e] at hb ⊢
      cases ha : A m
      · have : (chk A B m || (B m && !A m)) = true := by rw [hb, ha, h1]; rfl
        exact absurd (this.symm.trans h) (by decide)
      · rfl

/-- a set of residues closed under + b contains all multiples of b. -/
theorem closed_mul (k : Nat) (A : Nat → Bool) (b : Nat) (h0 : A 0 = true)
    (hcl : ∀ d, A d = true → A (d + b) = true) : ∀ t, A (t * b) = true
  | 0 => by rw [Nat.zero_mul]; exact h0
  | t + 1 => by rw [Nat.succ_mul]; exact hcl _ (closed_mul k A b h0 hcl t)

theorem closed_full (k : Nat) (hp : LibZp.Prime1 k) (f : Nat → Nat) (N : Nat) (b : Nat) (hb : md (k + 1) b ≠ 0)
    (hcl : ∀ d, ss k f N d = true → ss k f N (d + b) = true) : ∀ c, ss k f N c = true := by
  obtain ⟨u, hu⟩ := LibCRT.inv_mod (pos k) (m := b) (fun d hdb hdq => by
    rcases hp d hdq with h1 | h2
    · exact h1
    · rw [h2] at hdb; exact absurd (md_zero_of_dvd (pos k) hdb) hb)
  intro c
  have hm := closed_mul k (ss k f N) b (ss_zero k f N) hcl (c * u)
  have e : md (k + 1) (c * u * b) = md (k + 1) c := by
    rw [show c * u * b = c * (b * u) by lib_nat, ← md_mul_r (pos k) c (b * u), hu, md_mul_r (pos k), Nat.mul_one]
  rw [← ss_md k f N c, ← e, ss_md k f N]; exact hm

theorem cntB_true : ∀ m, cntB (fun _ => true) m = m
  | 0 => rfl
  | m + 1 => by show cntB (fun _ => true) m + 1 = m + 1; rw [cntB_true m]

theorem cntB_false : ∀ m, cntB (fun _ => false) m = 0
  | 0 => rfl
  | m + 1 => by show cntB (fun _ => false) m + 0 = 0; rw [cntB_false m]

/-- the subset sums of N terms nonzero mod q take at least N + 1 residues. -/
theorem cnt_grow (k : Nat) (hp : LibZp.Prime1 k) (f : Nat → Nat) (hf : ∀ t, t < k → md (k + 1) (f t) ≠ 0) :
    ∀ N, N ≤ k → N + 1 ≤ cntB (ss k f N) (k + 1)
  | 0, _ => by
    have t := cntB_lt (fun _ => false) (ss k f 0) (k + 1) (fun _ _ h => absurd h (by decide)) 0 (pos k) (ss_zero k f 0) rfl
    rw [cntB_false] at t; exact t
  | N + 1, hN => by
    have ih := cnt_grow k hp f hf N (Nat.le_of_succ_le hN)
    have hAB : ∀ c, c < k + 1 → ss k f N c = true → ss k f (N + 1) c = true := fun c _ h => ss_mono k f N c h
    cases hc : chk (ss k f N) (ss k f (N + 1)) (k + 1)
    · have nogrow := chk_false _ _ (k + 1) hc
      have hcl : ∀ d, ss k f N d = true → ss k f N (d + f N) = true := by
        intro d hd
        have hBc : ss k f (N + 1) (md (k + 1) (d + f N)) = true := by
          show (ss k f N (md (k + 1) (d + f N)) || ss k f N (md (k + 1) (d + f N) + k * f N)) = true
          have e : ss k f N (md (k + 1) (d + f N) + k * f N) = true := by
            rw [← ss_md, md_add_l (pos k), Nat.add_assoc, Nat.add_comm (f N) (k * f N), ← Nat.succ_mul,
              md_add_mul (pos k), ss_md]
            exact hd
          rw [e, Bool.or_true]
        have h2 := nogrow _ (md_lt (pos k) _) hBc
        rw [ss_md] at h2; exact h2
      have full := closed_full k hp f N (f N) (hf N (Nat.lt_of_succ_le hN)) hcl
      have m1 := cntB_mono (fun _ => true) (ss k f N) (k + 1) (fun c _ _ => full c)
      rw [cntB_true] at m1
      exact Nat.le_trans (Nat.succ_le_succ hN) (Nat.le_trans m1 (cntB_mono _ _ (k + 1) hAB))
    · obtain ⟨c0, h0, hb, ha⟩ := chk_true _ _ (k + 1) hc
      exact Nat.le_trans (Nat.succ_le_succ ih) (cntB_lt _ _ (k + 1) hAB c0 h0 hb ha)

/-- **Subset sums mod a prime: k terms nonzero mod k + 1 reach every residue.** -/
theorem cd_cover (k : Nat) (hp : LibZp.Prime1 k) (f : Nat → Nat) (hf : ∀ t, t < k → md (k + 1) (f t) ≠ 0) (c : Nat) :
    ∃ e : Nat → Bool, md (k + 1) (sw f e k) = md (k + 1) c := by
  have full := cntB_full (ss k f k) (k + 1) (cnt_grow k hp f hf k (Nat.le_refl k))
  apply ss_spec k f k c
  rw [← ss_md]; exact full _ (md_lt (pos k) c)

end LibAccCDCover

#print axioms LibAccCDCover.beq_true'
#print axioms LibAccCDCover.or_true_cases
#print axioms LibAccCDCover.cond_le
#print axioms LibAccCDCover.ft
#print axioms LibAccCDCover.ss_spec
#print axioms LibAccCDCover.ss_mono
#print axioms LibAccCDCover.ss_md
#print axioms LibAccCDCover.ss_zero
#print axioms LibAccCDCover.cntB_le
#print axioms LibAccCDCover.cntB_mono
#print axioms LibAccCDCover.cntB_lt
#print axioms LibAccCDCover.cntB_full
#print axioms LibAccCDCover.chk_true
#print axioms LibAccCDCover.chk_false
#print axioms LibAccCDCover.closed_mul
#print axioms LibAccCDCover.closed_full
#print axioms LibAccCDCover.cntB_true
#print axioms LibAccCDCover.cntB_false
#print axioms LibAccCDCover.cnt_grow
#print axioms LibAccCDCover.cd_cover
