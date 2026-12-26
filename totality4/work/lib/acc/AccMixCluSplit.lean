/-
  lib/acc/AccMixCluSplit.lean — T46 shared library, P vs NP cell 5' (round 816). **The cluster pair property from a
  zero-sum split of the far elements.** Elements carry type indicators val e (4 i + t) for gate i and type t < 4; the
  point of a list L is ptL val L i = (type counts of L in gate i), and the weight wt val e i = 2 v0 + 4 v1 + 8 v2 + 7 v3
  makes lsum (wt val) i L = Off + 2 Nof of that point (lsum_wt, zq_pt). clu_split: every list l splits (AccZsSplit2)
  into blocks of at most 3^k elements whose points satisfy the zero-mod-3 block condition in every gate, plus a
  remainder of fewer than 3^k elements, with all sums adding up; and if the cluster value vanishes at the base point
  plus all block points and at the base plus all but one block point, it vanishes at the base (AccMixCluVanish).
  pt_sum gives the type counts of the summed block points. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccZsSplit2
namespace LibAccMixCluSplit
set_option autoImplicit false
open LibMod (md)
open LibAccMixWin (Nof)
open LibAccMixWindow (Off)
open LibAccMixDiff (Per6)
open LibAccAffineBlocks (sumL)
open LibAccAffVanish (drop1)
open LibAccMixCluVanish (C4 cadd padd pzero xk zq nq clu_vanish)
open LibAccZsList (len lsum)
open LibAccZsSplit (ssum good)
open LibAccZsSplit2 (zs_split2)

variable {β : Type}

def wt (val : β → Nat → Nat) (e : β) (i : Nat) : Nat :=
  2 * val e (4 * i) + 4 * val e (4 * i + 1) + 8 * val e (4 * i + 2) + 7 * val e (4 * i + 3)

def ptL (val : β → Nat → Nat) (L : List β) (i : Nat) : C4 :=
  ⟨lsum val (4 * i) L, lsum val (4 * i + 1) L, lsum val (4 * i + 2) L, lsum val (4 * i + 3) L⟩

def mapL (f : List β → Nat → C4) : List (List β) → List (Nat → C4)
  | [] => []
  | B :: bs => f B :: mapL f bs

theorem lsum_wt (val : β → Nat → Nat) (i : Nat) : ∀ L : List β, lsum (wt val) i L =
    2 * lsum val (4 * i) L + 4 * lsum val (4 * i + 1) L + 8 * lsum val (4 * i + 2) L + 7 * lsum val (4 * i + 3) L
  | [] => rfl
  | e :: L => by
    show wt val e i + lsum (wt val) i L = 2 * (val e (4 * i) + lsum val (4 * i) L) +
      4 * (val e (4 * i + 1) + lsum val (4 * i + 1) L) + 8 * (val e (4 * i + 2) + lsum val (4 * i + 2) L) +
      7 * (val e (4 * i + 3) + lsum val (4 * i + 3) L)
    rw [lsum_wt val i L]
    unfold wt
    generalize val e (4 * i) = a0
    generalize val e (4 * i + 1) = a1
    generalize val e (4 * i + 2) = a2
    generalize val e (4 * i + 3) = a3
    generalize lsum val (4 * i) L = b0
    generalize lsum val (4 * i + 1) L = b1
    generalize lsum val (4 * i + 2) L = b2
    generalize lsum val (4 * i + 3) L = b3
    lib_nat

theorem zq_pt (val : β → Nat → Nat) (i : Nat) (B : List β) (h : 3 ∣ lsum (wt val) i B) : zq (ptL val B i) := by
  show md 3 (Off (lsum val (4 * i + 2) B) (lsum val (4 * i + 3) B) +
    2 * Nof (lsum val (4 * i) B) (lsum val (4 * i + 1) B) (lsum val (4 * i + 2) B) (lsum val (4 * i + 3) B)) = 0
  have e : Off (lsum val (4 * i + 2) B) (lsum val (4 * i + 3) B) +
      2 * Nof (lsum val (4 * i) B) (lsum val (4 * i + 1) B) (lsum val (4 * i + 2) B) (lsum val (4 * i + 3) B) =
      lsum (wt val) i B := by
    rw [lsum_wt]
    unfold Off Nof
    generalize lsum val (4 * i) B = b0
    generalize lsum val (4 * i + 1) B = b1
    generalize lsum val (4 * i + 2) B = b2
    generalize lsum val (4 * i + 3) B = b3
    lib_nat
  rw [e]
  exact LibMod.md_zero_of_dvd (Nat.succ_pos 2) h

theorem pts_zq (val : β → Nat → Nat) (k : Nat) : ∀ bs : List (List β), (∀ B, B ∈ bs → good 3 k (wt val) B) →
    ∀ b, b ∈ mapL (ptL val) bs → ∀ i, i < k → zq (b i)
  | [], _, _, hb => by cases hb
  | B :: bs, h, b, hb => by
    cases hb with
    | head => intro i hi; exact zq_pt val i B ((h B (List.Mem.head bs)).2.2 i hi)
    | tail _ hb' => exact pts_zq val k bs (fun C hC => h C (List.Mem.tail B hC)) b hb'

theorem pt_sum (val : β → Nat → Nat) : ∀ (bs : List (List β)) (i : Nat),
    sumL padd pzero (mapL (ptL val) bs) i =
      ⟨ssum val (4 * i) bs, ssum val (4 * i + 1) bs, ssum val (4 * i + 2) bs, ssum val (4 * i + 3) bs⟩
  | [], _ => rfl
  | B :: bs, i => by
    show cadd (ptL val B i) (sumL padd pzero (mapL (ptL val) bs) i) = _
    rw [pt_sum val bs i]
    rfl

/-- **Cluster pair property from a zero-sum split of the far elements.** -/
theorem clu_split (G : Nat → Nat → Bool) (hG : ∀ i, Per6 (G i)) (k : Nat) (val : β → Nat → Nat) (l : List β)
    (x : Nat → C4) (hx : ∀ i, i < k → 2 ≤ nq (x i)) :
    ∃ (bs : List (List β)) (Q : List β), len Q < 3 ^ k ∧ (∀ B, B ∈ bs → good 3 k (wt val) B) ∧
      (∀ (w : β → Nat → Nat) j, lsum w j l = ssum w j bs + lsum w j Q) ∧
      (xk G k (padd x (sumL padd pzero (mapL (ptL val) bs))) = false →
        (∀ j, xk G k (padd x (sumL padd pzero (drop1 (mapL (ptL val) bs) j))) = false) → xk G k x = false) := by
  obtain ⟨bs, Q, hQ, hg, hs⟩ := zs_split2 3 k (Nat.succ_pos 2) (wt val) (len l) l (Nat.le_refl _)
  exact ⟨bs, Q, hQ, hg, hs, fun h0 h1 => clu_vanish G hG k _ (pts_zq val k bs hg) x hx h0 h1⟩

end LibAccMixCluSplit

#print axioms LibAccMixCluSplit.wt
#print axioms LibAccMixCluSplit.ptL
#print axioms LibAccMixCluSplit.mapL
#print axioms LibAccMixCluSplit.lsum_wt
#print axioms LibAccMixCluSplit.zq_pt
#print axioms LibAccMixCluSplit.pts_zq
#print axioms LibAccMixCluSplit.pt_sum
#print axioms LibAccMixCluSplit.clu_split
