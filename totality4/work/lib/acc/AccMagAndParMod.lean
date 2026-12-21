/-
  lib/acc/AccMagAndParMod.lean — T46 shared library, P vs NP cell 5' (work/PNP_MAG.md, andpar_k): the modulus-4 SYM∘AND
  circuit for AND of parities on k ≤ 3 blocks — the block-symmetric optimum found by sym_andpar_k for (k, a) = (3, 2),
  (3, 3). Each block B contributes its single-variable terms and twice its pairs, c + 2·C(c, 2) = c² true terms
  (c = |x ∩ B|); c² = 4q + [c odd], so the total is 4Q + (number of odd blocks), and with at most 3 blocks the top
  function [v ≡ 0 mod 4] reads AND of the block parities. Size Σ_i |B_i|² (k·a² for equal blocks), against (a+1)^k − 1 for
  the product circuit of AccMagAndPar. (The general case, modulus 2^r > k, Newton coefficients (−2)^(j−1), size
  (ka)^O(log k), is the next goal andpar_mod.)
    pairs, cnt_pairs, ch2          true pairs of a block: C(c, 2)
    blkT, cnt_blk, sq_eq           c + 2·C(c, 2) = c·c true terms
    sq_split                       c·c = 4q + [c odd]
    allT_blocks, cnt_all, sum_split, andpar4
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMagAndPar
import lib.ModN

namespace LibAccMagAndParMod
open LibMod LibAccMagSymWt LibAccMagLinSize LibAccMagAndPar

def ch2 : Nat → Nat
  | 0 => 0
  | c + 1 => ch2 c + c

/-- the pairs [j, i] of a block, j before i. -/
def pairs : List Nat → List (List Nat)
  | [] => []
  | j :: B => appL (consAll j (sing B)) (pairs B)

theorem cnt_pairs (x : Nat → Bool) : ∀ B, andCnt x (pairs B) = ch2 (tcount x B)
  | [] => rfl
  | j :: B => by
    show andCnt x (appL (consAll j (sing B)) (pairs B)) = ch2 (tcount x B + (if x j = true then 1 else 0))
    rw [cnt_app, cnt_cons, andCnt_singles, cnt_pairs x B]
    cases x j with
    | true => show tcount x B + ch2 (tcount x B) = ch2 (tcount x B) + tcount x B; exact Nat.add_comm _ _
    | false => exact Nat.zero_add _

def blkT (B : List Nat) : List (List Nat) := appL (sing B) (appL (pairs B) (pairs B))

theorem sq_eq : ∀ c, c + 2 * ch2 c = c * c
  | 0 => rfl
  | c + 1 => by
    show c + 1 + 2 * (ch2 c + c) = (c + 1) * (c + 1)
    have h := sq_eq c
    have e : c + 1 + 2 * (ch2 c + c) = (c + 2 * ch2 c) + 2 * c + 1 := by generalize ch2 c = t; lib_nat
    rw [e, h]; lib_nat

theorem cnt_blk (x : Nat → Bool) (B : List Nat) : andCnt x (blkT B) = tcount x B * tcount x B := by
  show andCnt x (appL (sing B) (appL (pairs B) (pairs B))) = _
  rw [cnt_app, cnt_app, andCnt_singles, cnt_pairs, ← sq_eq]
  generalize ch2 (tcount x B) = t; lib_nat

def oddN (c : Nat) : Nat := if evN c = true then 0 else 1

theorem sq_split : ∀ c, ∃ q, c * c = 4 * q + oddN c
  | 0 => ⟨0, rfl⟩
  | 1 => ⟨0, rfl⟩
  | c + 2 => match sq_split c with
    | ⟨q, hq⟩ => ⟨q + c + 1, by
        show (c + 2) * (c + 2) = 4 * (q + c + 1) + oddN c
        have e : (c + 2) * (c + 2) = c * c + 4 * c + 4 := by lib_nat
        rw [e, hq]; generalize oddN c = o; lib_nat⟩

/-- all terms of all blocks. -/
def blocksT : List (List Nat) → List (List Nat)
  | [] => []
  | B :: Bs => appL (blkT B) (blocksT Bs)

def sqSum (x : Nat → Bool) : List (List Nat) → Nat
  | [] => 0
  | B :: Bs => tcount x B * tcount x B + sqSum x Bs

def oddCnt (x : Nat → Bool) : List (List Nat) → Nat
  | [] => 0
  | B :: Bs => oddN (tcount x B) + oddCnt x Bs

theorem cnt_all (x : Nat → Bool) : ∀ Bs, andCnt x (blocksT Bs) = sqSum x Bs
  | [] => rfl
  | B :: Bs => by
    show andCnt x (appL (blkT B) (blocksT Bs)) = _
    rw [cnt_app, cnt_blk, cnt_all x Bs]; rfl

theorem sum_split (x : Nat → Bool) : ∀ Bs, ∃ Q, sqSum x Bs = 4 * Q + oddCnt x Bs
  | [] => ⟨0, rfl⟩
  | B :: Bs => match sq_split (tcount x B), sum_split x Bs with
    | ⟨q, hq⟩, ⟨Q, hQ⟩ => ⟨q + Q, by
        show tcount x B * tcount x B + sqSum x Bs = 4 * (q + Q) + (oddN (tcount x B) + oddCnt x Bs)
        rw [hq, hQ]; generalize oddN (tcount x B) = o; generalize oddCnt x Bs = o2; lib_nat⟩

def lenB : List (List Nat) → Nat
  | [] => 0
  | _ :: Bs => lenB Bs + 1

theorem oddCnt_le (x : Nat → Bool) : ∀ Bs, oddCnt x Bs ≤ lenB Bs
  | [] => Nat.le_refl 0
  | B :: Bs => by
    show oddN (tcount x B) + oddCnt x Bs ≤ lenB Bs + 1
    have h1 : oddN (tcount x B) ≤ 1 := by unfold oddN; cases evN (tcount x B) <;> decide
    exact Nat.le_trans (Nat.add_le_add_right h1 _) (Nat.le_trans (Nat.le_of_eq (Nat.add_comm 1 _)) (Nat.succ_le_succ (oddCnt_le x Bs)))

theorem odd_zero (x : Nat → Bool) : ∀ Bs, oddCnt x Bs = 0 → allEv (cnts x Bs) = true
  | [], _ => rfl
  | B :: Bs, h => by
    show (evN (tcount x B) && allEv (cnts x Bs)) = true
    have h' : oddN (tcount x B) + oddCnt x Bs = 0 := h
    cases he : evN (tcount x B) with
    | false =>
      have : oddN (tcount x B) = 1 := by unfold oddN; rw [he]; rfl
      rw [this] at h'
      have h3 : oddCnt x Bs + 1 = 0 := (Nat.add_comm _ _).trans h'
      exact Nat.noConfusion h3
    | true =>
      have h0 : oddN (tcount x B) = 0 := by unfold oddN; rw [he]; rfl
      rw [h0, Nat.zero_add] at h'
      exact odd_zero x Bs h'

theorem zero_odd (x : Nat → Bool) : ∀ Bs, allEv (cnts x Bs) = true → oddCnt x Bs = 0
  | [], _ => rfl
  | B :: Bs, h => by
    have h' : (evN (tcount x B) && allEv (cnts x Bs)) = true := h
    cases he : evN (tcount x B) with
    | false => rw [he] at h'; exact nomatch h'
    | true =>
      rw [he] at h'
      show oddN (tcount x B) + oddCnt x Bs = 0
      have h0 : oddN (tcount x B) = 0 := by unfold oddN; rw [he]; rfl
      rw [h0, zero_odd x Bs h']

/-- **AND of block parities (at most 3 blocks) from the number of true terms mod 4.** -/
theorem andpar4 (x : Nat → Bool) (Bs : List (List Nat)) (hk : lenB Bs ≤ 3) :
    allEv (cnts x Bs) = Nat.beq (md 4 (andCnt x (blocksT Bs))) 0 := by
  rw [cnt_all]
  match sum_split x Bs with
  | ⟨Q, hQ⟩ =>
    have hlt : oddCnt x Bs < 4 := Nat.lt_of_le_of_lt (oddCnt_le x Bs) (Nat.lt_succ_of_le hk)
    have hm : md 4 (sqSum x Bs) = oddCnt x Bs := (md_unique hlt hQ).1
    rw [hm]
    cases h : allEv (cnts x Bs) with
    | true => rw [zero_odd x Bs h]; rfl
    | false =>
      cases h2 : oddCnt x Bs with
      | zero => rw [odd_zero x Bs h2] at h; exact nomatch h
      | succ o => rfl

end LibAccMagAndParMod

#print axioms LibAccMagAndParMod.cnt_pairs
#print axioms LibAccMagAndParMod.sq_eq
#print axioms LibAccMagAndParMod.cnt_blk
#print axioms LibAccMagAndParMod.sq_split
#print axioms LibAccMagAndParMod.cnt_all
#print axioms LibAccMagAndParMod.sum_split
#print axioms LibAccMagAndParMod.oddCnt_le
#print axioms LibAccMagAndParMod.odd_zero
#print axioms LibAccMagAndParMod.zero_odd
#print axioms LibAccMagAndParMod.andpar4
