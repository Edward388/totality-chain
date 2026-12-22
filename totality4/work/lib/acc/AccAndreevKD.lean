/-
  lib/acc/AccAndreevKD.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 176 (Shrink, Sh3 amplification):
  probability that one block dies. ff x b is the falling factorial x(x−1)…(x−b+1). For a repeat-free S with m = |S|
  and a block with b live variables, the sequences of k restriction steps that kill the block satisfy
  KD·(m)_b ≤ NC·(k)_b (kd_bound): the chance is at most (k)_b/(m)_b ≤ (k/m)^b. Proof by induction on k, splitting the
  first chosen variable into the block (b of them) and outside (d = m − b of them), with (b+d)_{b+1} = d·(b+d)_b and
  (k+1)_{b+1} = (k)_{b+1} + (b+1)(k)_b.
    ff_succ, ff_add, ff_split, cnt_in, cnt_split, out_zero, len_in, len_out, sumL_zero_mem, sum_le_mul, kd_bound
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccAndreevCount

namespace LibAccAndreevKD
open LibAccBitSearch LibAccSubbot LibAccSubbotNf LibAccSubbotPar LibAccSubbotAvg LibAccAndreevFam LibAccAndreevTT
open LibAccAndreevCount

def ffb : Nat → Nat → Nat
  | 0, _ => 1
  | b + 1, x => match x with
    | 0 => 0
    | y + 1 => (y + 1) * ffb b y

def ff (x b : Nat) : Nat := ffb b x

def ind (blk : Nat → Nat) (j i : Nat) : Nat := match Nat.beq (blk i) j with | true => 1 | false => 0
def outd (blk : Nat → Nat) (j i : Nat) : Nat := match Nat.beq (blk i) j with | true => 0 | false => 1

/-- (k)_{b+1} + b·(k)_b = k·(k)_b. -/
theorem ff_succ : ∀ (k b : Nat), ff k (b + 1) + b * ff k b = k * ff k b
  | 0, 0 => rfl
  | 0, _ + 1 => by show 0 + _ * 0 = 0 * 0; rfl
  | k + 1, 0 => by
    show ff (k + 1) (0 + 1) + 0 * ff (k + 1) 0 = (k + 1) * ff (k + 1) 0
    rw [Nat.zero_mul, Nat.add_zero]
    rfl
  | k + 1, b + 1 => by
    show (k + 1) * ff k (b + 1) + (b + 1) * ((k + 1) * ff k b) = (k + 1) * ((k + 1) * ff k b)
    have ih := ff_succ k b
    have e : (k + 1) * ff k (b + 1) + (b + 1) * ((k + 1) * ff k b) =
        (k + 1) * (ff k (b + 1) + b * ff k b) + (k + 1) * ff k b := by
      generalize ff k (b + 1) = p
      generalize ff k b = q
      lib_nat
    rw [e, ih]
    generalize ff k b = q
    lib_nat

/-- (k+1)_{b+1} = (k)_{b+1} + (b+1)(k)_b. -/
theorem ff_add (k b : Nat) : ff (k + 1) (b + 1) = ff k (b + 1) + (b + 1) * ff k b := by
  show (k + 1) * ff k b = ff k (b + 1) + (b + 1) * ff k b
  have h := ff_succ k b
  have e : ff k (b + 1) + (b + 1) * ff k b = (ff k (b + 1) + b * ff k b) + ff k b := by
    generalize ff k (b + 1) = p
    generalize ff k b = q
    lib_nat
  rw [e, h]
  generalize ff k b = q
  lib_nat

/-- (b+d)_{b+1} = d·(b+d)_b. -/
theorem ff_split : ∀ (b d : Nat), ff (b + d) (b + 1) = d * ff (b + d) b
  | 0, d => by
    rw [Nat.zero_add]
    match d with
    | 0 => rfl
    | d + 1 => rfl
  | b + 1, d => by
    have e : b + 1 + d = (b + d) + 1 := by lib_nat
    rw [e]
    show (b + d + 1) * ff (b + d) (b + 1) = d * ((b + d + 1) * ff (b + d) b)
    rw [ff_split b d]
    generalize ff (b + d) b = q
    lib_nat

theorem cnt_in (blk : Nat → Nat) (j : Nat) : ∀ S : List Nat, sumL (ind blk j) S = (blkL blk j S).length
  | [] => rfl
  | v :: T => by
    show (match Nat.beq (blk v) j with | true => 1 | false => 0) + sumL (ind blk j) T =
      (match Nat.beq (blk v) j with | true => v :: blkL blk j T | false => blkL blk j T).length
    match Nat.beq (blk v) j with
    | true =>
      show 1 + sumL (ind blk j) T = (blkL blk j T).length + 1
      rw [cnt_in blk j T, Nat.add_comm]
    | false =>
      show 0 + sumL (ind blk j) T = (blkL blk j T).length
      rw [cnt_in blk j T, Nat.zero_add]

theorem cnt_split (blk : Nat → Nat) (j : Nat) (S : List Nat) : sumL (ind blk j) S + sumL (outd blk j) S = S.length := by
  rw [← sumL_add, sumL_congrM _ (fun _ => 1) S (fun i _ => by
    show (match Nat.beq (blk i) j with | true => 1 | false => 0) + (match Nat.beq (blk i) j with | true => 0 | false => 1) = 1
    match Nat.beq (blk i) j with
    | true => rfl
    | false => rfl), sumL_const, Nat.mul_one]

theorem out_zero (blk : Nat → Nat) (j : Nat) : ∀ S : List Nat, sumL (outd blk j) S = 0 →
    ∀ i, memB i S = true → Nat.beq (blk i) j = true
  | [], _, _, hi => Bool.noConfusion hi
  | v :: T, h, i, hi => by
    have h1 : outd blk j v = 0 := Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq h))
    have h2 : sumL (outd blk j) T = 0 := Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq h))
    match hiv : Nat.beq i v with
    | true =>
      rw [LibMod.beq_true hiv]
      revert h1
      show (match Nat.beq (blk v) j with | true => 0 | false => 1) = 0 → _
      match Nat.beq (blk v) j with
      | true => exact fun _ => rfl
      | false => exact fun h => Nat.noConfusion h
    | false =>
      apply out_zero blk j T h2 i
      revert hi
      show (Nat.beq i v || memB i T) = true → memB i T = true
      rw [hiv]
      exact fun h => h

theorem len_in (blk : Nat → Nat) (i j : Nat) (S : List Nat) (hi : memB i S = true) (hb : Nat.beq (blk i) j = true) :
    (blkL blk j (er i S)).length + 1 = (blkL blk j S).length := by
  rw [blkL_er_same blk i j hb S]
  exact len_er i _ (mem_blkL_of blk j i hb S hi)

theorem len_out (blk : Nat → Nat) (i j : Nat) (S : List Nat) (hb : Nat.beq (blk i) j = false) :
    (blkL blk j (er i S)).length = (blkL blk j S).length := by
  rw [blkL_er_other blk i j hb S]

theorem sumL_zero_mem (f : Nat → Nat) : ∀ S : List Nat, (∀ i, memB i S = true → f i = 0) → sumL f S = 0
  | [], _ => rfl
  | k :: T, h => by
    show f k + sumL f T = 0
    rw [h k (mem_head k T), sumL_zero_mem f T (fun i hi => h i (mem_tail i k T hi))]

theorem sum_le_mul (f : Nat → Nat) (w C : Nat → Nat) (S : List Nat) (h : ∀ i, memB i S = true → f i ≤ w i * C 0) :
    sumL f S ≤ sumL w S * C 0 := by
  rw [← sumL_mulR]
  exact sumL_le _ _ S h

/-- **One block dies rarely.** -/
theorem kd_bound (blk : Nat → Nat) (j : Nat) : ∀ (k : Nat) (S : List Nat), nd S →
    KD blk j k S * ff S.length (blkL blk j S).length ≤ NC k S * ff k (blkL blk j S).length
  | 0, S, _ => by
    show (match blkL blk j S with | [] => 1 | _ :: _ => 0) * ff S.length (blkL blk j S).length ≤
      1 * ff 0 (blkL blk j S).length
    match blkL blk j S with
    | [] =>
      show 1 * ff S.length 0 ≤ 1 * ff 0 0
      exact Nat.le_refl _
    | _ :: _ =>
      show 0 * _ ≤ _
      rw [Nat.zero_mul]
      exact Nat.zero_le _
  | _ + 1, [], _ => by
    show 0 * _ ≤ _
    rw [Nat.zero_mul]
    exact Nat.zero_le _
  | k + 1, v :: T, hS => by
    have hN : NC (k + 1) (v :: T) = 2 * (T.length + 1) * nc k T.length := nc_len (k + 1) (v :: T) hS
    rw [hN]
    show sumL (fun i => KD blk j k (er i (v :: T)) + KD blk j k (er i (v :: T))) (v :: T) *
        ff (T.length + 1) (blkL blk j (v :: T)).length ≤ 2 * (T.length + 1) * nc k T.length * ff (k + 1) (blkL blk j (v :: T)).length
    generalize hSS : v :: T = S at hS ⊢
    have hlen : S.length = T.length + 1 := by rw [← hSS]; rfl
    generalize hm : T.length = m at hlen ⊢
    have hsp := cnt_split blk j S
    rw [cnt_in blk j S, hlen] at hsp
    generalize hb : (blkL blk j S).length = b at hsp ⊢
    have hcin : sumL (ind blk j) S = b := (cnt_in blk j S).trans hb
    generalize hd : sumL (outd blk j) S = d at hsp
    have hIH : ∀ i, memB i S = true → KD blk j k (er i S) * ff m (blkL blk j (er i S)).length ≤
        nc k m * ff k (blkL blk j (er i S)).length := fun i hi => by
      have h := kd_bound blk j k (er i S) (nd_er i S hS)
      have hl : (er i S).length = m := Nat.succ.inj ((len_er i S hi).trans hlen)
      rw [hl, nc_len k (er i S) (nd_er i S hS), hl] at h
      exact h
    rw [← sumL_mulR]
    have hsplit : sumL (fun i => (KD blk j k (er i S) + KD blk j k (er i S)) * ff (m + 1) b) S =
        sumL (fun i => ind blk j i * ((KD blk j k (er i S) + KD blk j k (er i S)) * ff (m + 1) b)) S +
        sumL (fun i => outd blk j i * ((KD blk j k (er i S) + KD blk j k (er i S)) * ff (m + 1) b)) S := by
      rw [← sumL_add]
      refine sumL_congrM _ _ S (fun i _ => ?_)
      show _ = (match Nat.beq (blk i) j with | true => 1 | false => 0) * _ +
        (match Nat.beq (blk i) j with | true => 0 | false => 1) * _
      match Nat.beq (blk i) j with
      | true =>
        show _ = 1 * _ + 0 * _
        rw [Nat.one_mul, Nat.zero_mul]
        exact (Nat.add_zero _).symm
      | false =>
        show _ = 0 * _ + 1 * _
        rw [Nat.one_mul, Nat.zero_mul]
        exact (Nat.zero_add _).symm
    rw [hsplit]
    -- out part: d * Σ outP ≤ d * C2
    have hout : ∀ i, memB i S = true → outd blk j i * ((KD blk j k (er i S) + KD blk j k (er i S)) * ff (m + 1) b) * d ≤
        outd blk j i * (2 * (m + 1) * (nc k m * ff k b)) := fun i hi => by
      show (match Nat.beq (blk i) j with | true => 0 | false => 1) * _ * d ≤
        (match Nat.beq (blk i) j with | true => 0 | false => 1) * _
      match hbi : Nat.beq (blk i) j with
      | true =>
        show 0 * _ * d ≤ 0 * _
        rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_mul]
        exact Nat.le_refl 0
      | false =>
        show 1 * _ * d ≤ 1 * _
        rw [Nat.one_mul, Nat.one_mul]
        have h := hIH i hi
        rw [len_out blk i j S hbi, hb] at h
        have e1 : ff (m + 1) b * d = (m + 1) * ff m b := by
          rw [← hsp, Nat.mul_comm, ← ff_split b d, hsp]
          rfl
        have e2 : (KD blk j k (er i S) + KD blk j k (er i S)) * ff (m + 1) b * d =
            2 * (m + 1) * (KD blk j k (er i S) * ff m b) := by
          have e3 : (KD blk j k (er i S) + KD blk j k (er i S)) * ff (m + 1) b * d =
              (KD blk j k (er i S) + KD blk j k (er i S)) * (ff (m + 1) b * d) := by
            generalize KD blk j k (er i S) = a
            generalize ff (m + 1) b = q
            lib_nat
          rw [e3, e1]
          generalize KD blk j k (er i S) = a
          generalize ff m b = q
          lib_nat
        rw [e2]
        exact Nat.mul_le_mul_left _ h
    have hO : sumL (fun i => outd blk j i * ((KD blk j k (er i S) + KD blk j k (er i S)) * ff (m + 1) b)) S ≤
        2 * (m + 1) * (nc k m * ff k b) := by
      match d, hd, hsp, hout with
      | 0, hd, _, _ =>
        rw [sumL_zero_mem _ S (fun i hi => by
          show (match Nat.beq (blk i) j with | true => 0 | false => 1) * _ = 0
          rw [out_zero blk j S hd i hi]
          exact Nat.zero_mul _)]
        exact Nat.zero_le _
      | d + 1, hd, _, hout =>
        have h1 := sumL_le _ _ S hout
        rw [sumL_mulR, sumL_mulR, hd] at h1
        exact Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.le_of_eq (Nat.mul_comm _ _)) h1)
          (Nat.succ_pos d)
    match b, hb, hcin, hsp, hO with
    | 0, hb0, hcin, _, hO =>
      have hI : sumL (fun i => ind blk j i * ((KD blk j k (er i S) + KD blk j k (er i S)) * ff (m + 1) 0)) S = 0 :=
        sumL_zero_mem _ S (fun i hi => by
          show (match Nat.beq (blk i) j with | true => 1 | false => 0) * _ = 0
          match hbi : Nat.beq (blk i) j with
          | false =>
            show 0 * _ = 0
            rw [Nat.zero_mul]
          | true =>
            have h := mem_blkL_of blk j i hbi S hi
            have hl : 1 ≤ (blkL blk j S).length := by
              revert h
              match blkL blk j S with
              | [] => exact fun h => Bool.noConfusion h
              | _ :: _ => exact fun _ => Nat.succ_le_succ (Nat.zero_le _)
            rw [hb0] at hl
            exact absurd hl (Nat.not_succ_le_zero 0))
      rw [hI, Nat.zero_add]
      refine Nat.le_trans hO (Nat.le_of_eq ?_)
      show 2 * (m + 1) * (nc k m * ff k 0) = 2 * (m + 1) * nc k m * ff (k + 1) 0
      have e0 : ff k 0 = 1 := rfl
      have e1 : ff (k + 1) 0 = 1 := rfl
      rw [e0, e1]
      generalize nc k m = c
      lib_nat
    | b' + 1, hb, hcin, _, hO =>
      have hin : ∀ i, memB i S = true → ind blk j i * ((KD blk j k (er i S) + KD blk j k (er i S)) * ff (m + 1) (b' + 1)) ≤
          ind blk j i * (2 * (m + 1) * (nc k m * ff k b')) := fun i hi => by
        show (match Nat.beq (blk i) j with | true => 1 | false => 0) * _ ≤
          (match Nat.beq (blk i) j with | true => 1 | false => 0) * _
        match hbi : Nat.beq (blk i) j with
        | false =>
          show 0 * _ ≤ 0 * _
          rw [Nat.zero_mul, Nat.zero_mul]
          exact Nat.le_refl 0
        | true =>
          show 1 * _ ≤ 1 * _
          rw [Nat.one_mul, Nat.one_mul]
          have h := hIH i hi
          have hl : (blkL blk j (er i S)).length = b' := Nat.succ.inj ((len_in blk i j S hi hbi).trans hb)
          rw [hl] at h
          have e2 : (KD blk j k (er i S) + KD blk j k (er i S)) * ff (m + 1) (b' + 1) =
              2 * (m + 1) * (KD blk j k (er i S) * ff m b') := by
            show (KD blk j k (er i S) + KD blk j k (er i S)) * ((m + 1) * ff m b') = _
            generalize KD blk j k (er i S) = a
            generalize ff m b' = q
            lib_nat
          rw [e2]
          exact Nat.mul_le_mul_left _ h
      have hI := sumL_le _ _ S hin
      rw [sumL_mulR, hcin] at hI
      refine Nat.le_trans (Nat.add_le_add hI hO) (Nat.le_of_eq ?_)
      rw [ff_add]
      generalize nc k m = c
      generalize ff k b' = p
      generalize ff k (b' + 1) = q
      lib_nat

end LibAccAndreevKD

#print axioms LibAccAndreevKD.ff_succ
#print axioms LibAccAndreevKD.ff_add
#print axioms LibAccAndreevKD.ff_split
#print axioms LibAccAndreevKD.cnt_in
#print axioms LibAccAndreevKD.cnt_split
#print axioms LibAccAndreevKD.out_zero
#print axioms LibAccAndreevKD.len_in
#print axioms LibAccAndreevKD.len_out
#print axioms LibAccAndreevKD.sumL_zero_mem
#print axioms LibAccAndreevKD.sum_le_mul
#print axioms LibAccAndreevKD.kd_bound
