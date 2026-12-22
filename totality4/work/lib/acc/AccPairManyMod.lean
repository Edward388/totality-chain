/-
  lib/acc/AccPairManyMod.lean — T46 shared library, P vs NP cell 5' (round 515). Depth-2 MOD_m circuits (C2m) on
  blocks of B bits: a bottom gate reads the first of two embedded blocks through its block-b part mod m (sw_split,
  y_part, z_part), so by AccPairAbsQ.pair_absQ (q = m) each block pair b < c < k of fkM B has j gates touching both
  blocks with 2^B <= m * m^j (pair_manyM); with m * m^j < 2^B for j < D, k*(k*D) <= k*D + sum_g R_g^2
  (dep2_many) — about B / log2 m gates per pair.
    tB, sw_split, bne_blk, y_part, z_part, ign_c, ign_b, pair_manyM, dep2_many
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccPairAbsQ
import lib.acc.AccPairManyCount
namespace LibAccPairManyMod
set_option autoImplicit false
open LibMod
open LibAccMod2Affine (sw)
open LibAccDep2Sep (gsum gsum_congr)
open LibAccHashCnt (ind)
open LibAccPairTouch (anyT anyT_false ipB)
open LibAccPairModM (embM blkM fkM fk_embM C2m md0)
open LibAccPairModM3 (nzM sw_agree emb_diffA emb_diffB nz_false)
open LibAccPairAbsC (jR)
open LibAccPairAbsQ (pair_absQ)
open LibAccPairManyCount (pair_countD jR_ind and_comm_ind)

def tB (m B n : Nat) (a : Nat → Nat) (c : Nat) : Bool := anyT (fun j => blkM B c j && nzM m (a j)) n

theorem sw_split (P : Nat → Bool) (a : Nat → Nat) (x : Nat → Bool) :
    ∀ n, sw a x n = sw (fun j => cond (P j) (a j) 0) x n + sw (fun j => cond (P j) 0 (a j)) x n
  | 0 => rfl
  | n + 1 => by
    show sw a x n + cond (x n) (a n) 0
      = (sw (fun j => cond (P j) (a j) 0) x n + cond (x n) (cond (P n) (a n) 0) 0)
        + (sw (fun j => cond (P j) 0 (a j)) x n + cond (x n) (cond (P n) 0 (a n)) 0)
    rw [sw_split P a x n, Nat.add_add_add_comm]
    cases x n <;> cases P n
    · rfl
    · rfl
    · show _ + a n = _ + (0 + a n); rw [Nat.zero_add]
    · show _ + a n = _ + (a n + 0); rfl

theorem bne_blk (B b c j : Nat) (hbc : b ≠ c) (h : blkM B c j = true) : blkM B b j = false := by
  cases e : blkM B b j
  · rfl
  · exact absurd ((LibMod.beq_true e).symm.trans (LibMod.beq_true h)) hbc

theorem y_part (m : Nat) (hpos : 0 < m) (B n b c : Nat) (hbc : b ≠ c) (a : Nat → Nat) (y z : Nat → Bool) :
    md m (sw (fun j => cond (blkM B b j) (a j) 0) (embM B b c y z) n)
      = md m (sw (fun j => cond (blkM B b j) (a j) 0) (embM B b c y (fun _ => false)) n) :=
  sw_agree m hpos _ _ _ n (fun j _ hne => by
    show md m (cond (blkM B b j) (a j) 0) = 0
    rw [bne_blk B b c j hbc (emb_diffA B b c y z _ j hne)]
    exact md0 m hpos)

theorem z_part (m : Nat) (hpos : 0 < m) (B n b c : Nat) (a : Nat → Nat) (y z : Nat → Bool) :
    md m (sw (fun j => cond (blkM B b j) 0 (a j)) (embM B b c y z) n)
      = md m (sw (fun j => cond (blkM B b j) 0 (a j)) (embM B b c (fun _ => false) z) n) :=
  sw_agree m hpos _ _ _ n (fun j _ hne => by
    show md m (cond (blkM B b j) 0 (a j)) = 0
    rw [emb_diffB B b c y _ z j hne]
    exact md0 m hpos)

theorem ign_c (m : Nat) (hpos : 0 < m) (B n b c : Nat) (a : Nat → Nat) (ht : tB m B n a c = false) (w z z' : Nat → Bool) :
    md m (sw a (embM B b c w z) n) = md m (sw a (embM B b c w z') n) :=
  sw_agree m hpos _ _ _ n (fun j hj hne => by
    have p := anyT_false _ n ht j hj
    rw [emb_diffA B b c w z z' j hne, Bool.true_and] at p
    exact nz_false m p)

theorem ign_b (m : Nat) (hpos : 0 < m) (B n b c : Nat) (a : Nat → Nat) (ht : tB m B n a b = false) (w w' z : Nat → Bool) :
    md m (sw a (embM B b c w z) n) = md m (sw a (embM B b c w' z) n) :=
  sw_agree m hpos _ _ _ n (fun j hj hne => by
    have p := anyT_false _ n ht j hj
    rw [emb_diffB B b c w w' z j hne, Bool.true_and] at p
    exact nz_false m p)

/-- **Depth-2 MOD_m on B-bit blocks: 2^B <= m * m^j for each block pair.** -/
theorem pair_manyM (m B : Nat) (hpos : 0 < m) (n r k : Nat) (a h : Nat → Nat → Nat) (T : Nat → Bool)
    (hC : ∀ x, C2m m n r a h T x = fkM B x k) (b c : Nat) (hbc : b < c) (hck : c < k) :
    Nat.pow 2 B ≤ m * Nat.pow m (jR (fun g => !tB m B n (a g) c || !tB m B n (a g) b) r) := by
  match Nat.lt_or_ge (m * Nat.pow m (jR (fun g => !tB m B n (a g) c || !tB m B n (a g) b) r)) (Nat.pow 2 B) with
  | .inr g => exact g
  | .inl hL =>
    exfalso
    exact pair_absQ m m B hpos (embM B b c) r (fun g x => sw (a g) x n) h T
      (fun g => !tB m B n (a g) c) (fun g => !tB m B n (a g) b)
      (fun g y => md m (sw (fun j => cond (blkM B b j) (a g j) 0) (embM B b c y (fun _ => false)) n))
      (fun g v z => md m (v + md m (sw (fun j => cond (blkM B b j) 0 (a g j)) (embM B b c (fun _ => false) z) n)))
      (fun g y => md_lt hpos _)
      (fun g _ ha w z z' => by
        cases e : tB m B n (a g) c
        · exact ign_c m hpos B n b c (a g) e w z z'
        · rw [e] at ha; exact Bool.noConfusion ha)
      (fun g _ hb w w' z => by
        cases e : tB m B n (a g) b
        · exact ign_b m hpos B n b c (a g) e w w' z
        · rw [e] at hb; exact Bool.noConfusion hb)
      (fun g _ _ _ w z => by
        show md m (sw (a g) (embM B b c w z) n) = _
        rw [sw_split (fun j => blkM B b j) (a g) _ n, md_add hpos,
          y_part m hpos B n b c (Nat.ne_of_lt hbc) (a g) w z, z_part m hpos B n b c (a g) w z])
      (fun y z => (hC _).trans (fk_embM B k b c hbc hck y z))
      hL

/-- **Depth-2 MOD_m for fkM B: about B / log2 m gates per block pair.** -/
theorem dep2_many (m B : Nat) (hpos : 0 < m) (n r k D : Nat) (a h : Nat → Nat → Nat) (T : Nat → Bool)
    (hC : ∀ x, C2m m n r a h T x = fkM B x k) (hD : ∀ j, j < D → m * Nat.pow m j < Nat.pow 2 B) :
    k * (k * D) ≤ k * D + gsum (fun g => gsum (fun b => ind (tB m B n (a g) b)) k
      * gsum (fun b => ind (tB m B n (a g) b)) k) r := by
  have many : ∀ b c, b < c → c < k → D ≤ gsum (fun g => ind (tB m B n (a g) b && tB m B n (a g) c)) r := by
    intro b c hbc hck
    have p := pair_manyM m B hpos n r k a h T hC b c hbc hck
    rw [jR_ind] at p
    match Nat.lt_or_ge (gsum (fun g => ind (tB m B n (a g) b && tB m B n (a g) c)) r) D with
    | .inr g => exact g
    | .inl l => exact absurd p (Nat.not_le_of_gt (hD _ l))
  apply pair_countD k r D (fun g b => tB m B n (a g) b)
  intro b c hbk hck hne
  match Nat.lt_or_ge b c with
  | .inl l => exact many b c l hck
  | .inr g =>
    have l : c < b := Nat.lt_of_le_of_ne g (fun e => hne e.symm)
    have w := many c b l hbk
    have e : gsum (fun g => ind (tB m B n (a g) c && tB m B n (a g) b)) r
        = gsum (fun g => ind (tB m B n (a g) b && tB m B n (a g) c)) r :=
      gsum_congr _ _ r (fun g _ => and_comm_ind _ _)
    rw [e] at w; exact w

end LibAccPairManyMod

#print axioms LibAccPairManyMod.sw_split
#print axioms LibAccPairManyMod.bne_blk
#print axioms LibAccPairManyMod.y_part
#print axioms LibAccPairManyMod.z_part
#print axioms LibAccPairManyMod.ign_c
#print axioms LibAccPairManyMod.ign_b
#print axioms LibAccPairManyMod.pair_manyM
#print axioms LibAccPairManyMod.dep2_many
