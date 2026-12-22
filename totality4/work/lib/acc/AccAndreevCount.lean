/-
  lib/acc/AccAndreevCount.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 175 (Shrink, Sh3 amplification):
  counting restriction sequences. NC k S counts all sequences of k (variable, value) choices with distinct variables from
  S; KD j k S counts those after which block j has no live variable. Every sequence keeps all blocks of J alive or kills
  some block: NC k S ≤ GC k S + Σ_{j∈J} KD j k S (gc_kd, union bound in exact form). NC depends only on |S|
  (nc_len: NC k S = nc k |S| with nc (k+1) (m+1) = 2(m+1)·nc k m).
    sumL_comm, dead_sum, gc_kd, sumL_congrM, nc_len
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccAndreevTT

namespace LibAccAndreevCount
open LibAccBitSearch LibAccSubbot LibAccSubbotNf LibAccSubbotPar LibAccSubbotAvg LibAccAndreevFam LibAccAndreevTT

def NC : Nat → List Nat → Nat
  | 0, _ => 1
  | k + 1, S => sumL (fun i => NC k (er i S) + NC k (er i S)) S

def KD (blk : Nat → Nat) (j : Nat) : Nat → List Nat → Nat
  | 0, S => match blkL blk j S with
    | [] => 1
    | _ :: _ => 0
  | k + 1, S => sumL (fun i => KD blk j k (er i S) + KD blk j k (er i S)) S

def nc : Nat → Nat → Nat
  | 0, _ => 1
  | k + 1, m => match m with
    | 0 => 0
    | m + 1 => 2 * (m + 1) * nc k m

theorem sumL_comm (h : Nat → Nat → Nat) (S : List Nat) : ∀ J : List Nat,
    sumL (fun j => sumL (fun i => h j i) S) J = sumL (fun i => sumL (fun j => h j i) J) S
  | [] => (sumL_zero _ (fun _ => rfl) S).symm
  | j :: J => by
    show sumL (fun i => h j i) S + sumL (fun j => sumL (fun i => h j i) S) J =
      sumL (fun i => h j i + sumL (fun j => h j i) J) S
    rw [sumL_comm h S J, sumL_add]

theorem dead_sum (blk : Nat → Nat) (S : List Nat) : ∀ J : List Nat, aliveB blk S J = false →
    1 ≤ sumL (fun j => KD blk j 0 S) J
  | [], h => Bool.noConfusion h
  | j :: J, h => by
    show 1 ≤ (match blkL blk j S with | [] => 1 | _ :: _ => 0) + sumL (fun j => KD blk j 0 S) J
    revert h
    show ((match blkL blk j S with | [] => false | _ :: _ => true) && aliveB blk S J) = false → _
    match blkL blk j S with
    | [] => exact fun _ => Nat.le_add_right 1 _
    | _ :: _ => exact fun h => Nat.le_trans (dead_sum blk S J h) (Nat.le_of_eq (Nat.zero_add _).symm)

/-- **Union bound, exact form.** -/
theorem gc_kd (blk : Nat → Nat) (J : List Nat) : ∀ (k : Nat) (S : List Nat),
    NC k S ≤ GC blk J k S + sumL (fun j => KD blk j k S) J
  | 0, S => by
    show 1 ≤ (match aliveB blk S J with | true => 1 | false => 0) + sumL (fun j => KD blk j 0 S) J
    match ha : aliveB blk S J with
    | true => exact Nat.le_add_right 1 _
    | false => exact Nat.le_trans (dead_sum blk S J ha) (Nat.le_of_eq (Nat.zero_add _).symm)
  | k + 1, S => by
    show sumL (fun i => NC k (er i S) + NC k (er i S)) S ≤
      sumL (fun i => GC blk J k (er i S) + GC blk J k (er i S)) S +
        sumL (fun j => sumL (fun i => KD blk j k (er i S) + KD blk j k (er i S)) S) J
    rw [sumL_comm (fun j i => KD blk j k (er i S) + KD blk j k (er i S)) S J, ← sumL_add]
    refine sumL_le _ _ S (fun i _ => ?_)
    have h := gc_kd blk J k (er i S)
    refine Nat.le_trans (Nat.add_le_add h h) (Nat.le_of_eq ?_)
    show _ = GC blk J k (er i S) + GC blk J k (er i S) +
      sumL (fun j => KD blk j k (er i S) + KD blk j k (er i S)) J
    rw [sumL_add (fun j => KD blk j k (er i S)) (fun j => KD blk j k (er i S)) J]
    generalize GC blk J k (er i S) = a
    generalize sumL (fun j => KD blk j k (er i S)) J = b
    lib_nat

theorem sumL_congrM (f g : Nat → Nat) (S : List Nat) (h : ∀ i, memB i S = true → f i = g i) : sumL f S = sumL g S :=
  Nat.le_antisymm (sumL_le f g S (fun i hi => Nat.le_of_eq (h i hi))) (sumL_le g f S (fun i hi => Nat.le_of_eq (h i hi).symm))

theorem nc_len : ∀ (k : Nat) (S : List Nat), nd S → NC k S = nc k S.length
  | 0, _, _ => rfl
  | _ + 1, [], _ => rfl
  | k + 1, v :: T, hS => by
    show sumL (fun i => NC k (er i (v :: T)) + NC k (er i (v :: T))) (v :: T) = 2 * (T.length + 1) * nc k T.length
    have e : ∀ i, memB i (v :: T) = true → NC k (er i (v :: T)) + NC k (er i (v :: T)) = 2 * nc k T.length :=
      fun i hi => by
        rw [nc_len k (er i (v :: T)) (nd_er i _ hS)]
        have hl : (er i (v :: T)).length = T.length := Nat.succ.inj (len_er i (v :: T) hi)
        rw [hl]
        generalize nc k T.length = c
        lib_nat
    rw [sumL_congrM _ _ (v :: T) e, sumL_const]
    show (T.length + 1) * (2 * nc k T.length) = 2 * (T.length + 1) * nc k T.length
    generalize nc k T.length = c
    generalize T.length = n
    lib_nat

end LibAccAndreevCount

#print axioms LibAccAndreevCount.sumL_comm
#print axioms LibAccAndreevCount.dead_sum
#print axioms LibAccAndreevCount.gc_kd
#print axioms LibAccAndreevCount.sumL_congrM
#print axioms LibAccAndreevCount.nc_len
