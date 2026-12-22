/-
  lib/acc/AccAndreevTT.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 174 (Shrink, Sh3 amplification):
  lower half of Andreev's argument. GC k S counts the sequences of k (variable, value) choices with distinct variables
  from S after which every block of J still has a live variable. If X lower-bounds every formula (or constant) computing
  a member of Andreev's family with one live variable per block, and F computes a member on S, then the k-step size sum
  satisfies GC k S · X ≤ TT k S F (tt_ge). With tt_bound (TT ≤ A·L + B) this gives GC·X ≤ A·L(F) + B.
    aliveB_len, blkL_er_nil, aliveB_er, gc_dead, ev_RN, sumL_mulR, tt_ge
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccAndreevFam

namespace LibAccAndreevTT
open LibAccBitSearch LibAccSubbot LibAccSubbotNf LibAccSubbotPar LibAccSubbotAvg LibAccSubbotNorm LibAccSubbotStep
open LibAccSubbotIter LibAccAndreevFam

def aliveB (blk : Nat → Nat) (S : List Nat) : List Nat → Bool
  | [] => true
  | j :: J => (match blkL blk j S with | [] => false | _ :: _ => true) && aliveB blk S J

def GC (blk : Nat → Nat) (J : List Nat) : Nat → List Nat → Nat
  | 0, S => match aliveB blk S J with
    | true => 1
    | false => 0
  | k + 1, S => sumL (fun i => GC blk J k (er i S) + GC blk J k (er i S)) S

theorem aliveB_len (blk : Nat → Nat) (S : List Nat) : ∀ J : List Nat, aliveB blk S J = true →
    ∀ j, memB j J = true → 1 ≤ (blkL blk j S).length
  | [], _, _, hj => Bool.noConfusion hj
  | k :: J, h, j, hj => by
    have hh := LibAccSubbotNf.andT h
    match hjk : Nat.beq j k with
    | true =>
      rw [LibMod.beq_true hjk]
      revert hh
      match blkL blk k S with
      | [] => exact fun hh => Bool.noConfusion hh.1
      | _ :: _ => exact fun _ => Nat.succ_le_succ (Nat.zero_le _)
    | false =>
      apply aliveB_len blk S J hh.2 j
      revert hj
      show (Nat.beq j k || memB j J) = true → memB j J = true
      rw [hjk]
      exact fun h => h

theorem blkL_er_nil (blk : Nat → Nat) (i j : Nat) (S : List Nat) (h : blkL blk j S = []) : blkL blk j (er i S) = [] := by
  match hb : Nat.beq (blk i) j with
  | true => rw [blkL_er_same blk i j hb S, h]; rfl
  | false => rw [blkL_er_other blk i j hb S, h]

theorem aliveB_er (blk : Nat → Nat) (i : Nat) (S : List Nat) : ∀ J : List Nat, aliveB blk S J = false →
    aliveB blk (er i S) J = false
  | [], h => Bool.noConfusion h
  | j :: J, h => by
    show ((match blkL blk j (er i S) with | [] => false | _ :: _ => true) && aliveB blk (er i S) J) = false
    match LibAccSubbotNf.andF h with
    | .inr h2 => rw [aliveB_er blk i S J h2]; exact Bool.and_false _
    | .inl h1 =>
      have e : blkL blk j S = [] := by
        revert h1
        match blkL blk j S with
        | [] => exact fun _ => rfl
        | _ :: _ => exact fun h1 => Bool.noConfusion h1
      rw [blkL_er_nil blk i j S e]
      rfl

theorem gc_dead (blk : Nat → Nat) (J : List Nat) : ∀ (k : Nat) (S : List Nat), aliveB blk S J = false → GC blk J k S = 0
  | 0, S, h => by
    show (match aliveB blk S J with | true => 1 | false => 0) = 0
    rw [h]
  | k + 1, S, h => by
    show sumL (fun i => GC blk J k (er i S) + GC blk J k (er i S)) S = 0
    exact sumL_zero _ (fun i => by rw [gc_dead blk J k (er i S) (aliveB_er blk i S J h)]) S

theorem ev_RN (S : List Nat) (i : Nat) (c : Bool) (F : BF) (x : Nat → Bool) : evR x (RN S i c F) = ev (st x i c) F := by
  show evR x (match nfAll S (lv F) F with | .inl v => .inl v | .inr G => rs i c G) = ev (st x i c) F
  have e := ev_nfAll S (st x i c) (lv F) F
  revert e
  match nfAll S (lv F) F with
  | .inl _ => exact fun e => e
  | .inr G => exact fun e => (ev_rs i c x G).trans e

theorem sumL_mulR (X : Nat) (g : Nat → Nat) : ∀ S : List Nat, sumL (fun i => g i * X) S = sumL g S * X
  | [] => (Nat.zero_mul X).symm
  | k :: T => by
    show g k * X + sumL (fun i => g i * X) T = (g k + sumL g T) * X
    rw [sumL_mulR X g T]
    generalize g k = a
    generalize sumL g T = b
    lib_nat

/-- **Good sequences force size.** -/
theorem tt_ge (f : List Bool → Bool) (blk : Nat → Nat) (J : List Nat) (X : Nat)
    (H : ∀ (R : List Nat) (p : Nat → Bool) (r : Sum Bool BF), nd R → (∀ j, memB j J = true → (blkL blk j R).length = 1) →
      (∀ x, evR x r = gf f blk J R p x) → X ≤ lvR r) :
    ∀ (k : Nat) (S : List Nat) (p : Nat → Bool) (r : Sum Bool BF), nd S → (∀ x, evR x r = gf f blk J S p x) →
      GC blk J k S * X ≤ TT k S r
  | 0, S, p, r, hS, hr => by
    show (match aliveB blk S J with | true => 1 | false => 0) * X ≤ lvR r
    match ha : aliveB blk S J with
    | true =>
      rw [Nat.one_mul]
      exact lb_alive f blk J X H S.length S p r (Nat.le_refl _) hS (aliveB_len blk S J ha) hr
    | false => rw [Nat.zero_mul]; exact Nat.zero_le _
  | k + 1, S, p, .inl v, hS, hr => by
    show GC blk J (k + 1) S * X ≤ 0
    match ha : aliveB blk S J with
    | true =>
      have hX := lb_alive f blk J X H S.length S p (.inl v) (Nat.le_refl _) hS (aliveB_len blk S J ha) hr
      rw [Nat.eq_zero_of_le_zero hX, Nat.mul_zero]
      exact Nat.le_refl 0
    | false =>
      rw [gc_dead blk J (k + 1) S ha, Nat.zero_mul]
      exact Nat.le_refl 0
  | k + 1, S, p, .inr F, hS, hr => by
    show sumL (fun i => GC blk J k (er i S) + GC blk J k (er i S)) S * X ≤
      sumL (fun i => TT k (er i S) (RN S i false F) + TT k (er i S) (RN S i true F)) S
    rw [← sumL_mulR]
    refine sumL_le _ _ S (fun i hi => ?_)
    have hc : ∀ c, ∀ x, evR x (RN S i c F) = gf f blk J (er i S) (pst blk p i c) x := fun c x => by
      rw [ev_RN]
      exact (hr (st x i c)).trans (gf_st f blk J S p x i c hS hi)
    have h0 := tt_ge f blk J X H k (er i S) (pst blk p i false) (RN S i false F) (nd_er i S hS) (hc false)
    have h1 := tt_ge f blk J X H k (er i S) (pst blk p i true) (RN S i true F) (nd_er i S hS) (hc true)
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.add_le_add h0 h1)
    generalize GC blk J k (er i S) = a
    lib_nat

end LibAccAndreevTT

#print axioms LibAccAndreevTT.aliveB_len
#print axioms LibAccAndreevTT.blkL_er_nil
#print axioms LibAccAndreevTT.aliveB_er
#print axioms LibAccAndreevTT.gc_dead
#print axioms LibAccAndreevTT.ev_RN
#print axioms LibAccAndreevTT.sumL_mulR
#print axioms LibAccAndreevTT.tt_ge
