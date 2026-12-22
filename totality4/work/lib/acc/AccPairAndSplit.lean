/-
  lib/acc/AccPairAndSplit.lean — T46 shared library, P vs NP cell 5' (round 512). A literal AND on two embedded blocks
  (others 0) splits as AY(y) and AZ(z) and a constant (and_split), so it reads the first block through one bit; with
  AccPairAbsBC.pair_absBC, a SYM_m o AND circuit computing fkM B (blocks of B bits) has, for each block pair
  b < c < k, j ANDs touching both blocks with 2^B <= m * 2^j (pair_many).
    litOK, AY, AZ, A0, step_split, mix, andL_succ, and_split, pair_many
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccPairAbsBC
import lib.acc.AccPairSymAnd
namespace LibAccPairAndSplit
set_option autoImplicit false
open LibMod
open LibAccDep2Sep (gsum)
open LibAccHashCnt (ind)
open LibAccPairTouch (ipB)
open LibAccPairModM (embM blkM fkM fk_embM)
open LibAccPairModM3 (emb_diffA emb_diffB)
open LibAccPairSymAnd (andL touchL CSA andL_agree touchL_off)
open LibAccPairAbsC (jR)
open LibAccPairAbsBC (pair_absBC)

def litOK (P Q : Nat → Bool) (v : Bool) (j : Nat) : Bool := (!P j || v) && (!Q j || !v)

def AY (P Q : Nat → Bool) (B b : Nat) (y : Nat → Bool) : Nat → Bool
  | 0 => true
  | j + 1 => AY P Q B b y j && (!blkM B b j || litOK P Q (y (md B j)) j)

def AZ (P Q : Nat → Bool) (B b c : Nat) (z : Nat → Bool) : Nat → Bool
  | 0 => true
  | j + 1 => AZ P Q B b c z j && (blkM B b j || !blkM B c j || litOK P Q (z (md B j)) j)

def A0 (P Q : Nat → Bool) (B b c : Nat) : Nat → Bool
  | 0 => true
  | j + 1 => A0 P Q B b c j && (blkM B b j || blkM B c j || litOK P Q false j)

theorem step_split (p q bb bc yv zv : Bool) (h : (bb && bc) = false) :
    ((!p || cond bb yv (bc && zv)) && (!q || !cond bb yv (bc && zv)))
      = (((!bb || ((!p || yv) && (!q || !yv))) && (bb || !bc || ((!p || zv) && (!q || !zv))))
        && (bb || bc || ((!p || false) && (!q || !false)))) := by
  cases bb <;> cases bc <;> cases p <;> cases q <;> cases yv <;> cases zv <;> first | rfl | exact Bool.noConfusion h

theorem mix (a1 a2 a3 l w1 w2 w3 : Bool) (h : l = ((w1 && w2) && w3)) :
    (((a1 && a2) && a3) && l) = (((a1 && w1) && (a2 && w2)) && (a3 && w3)) := by
  rw [h]; cases a1 <;> cases a2 <;> cases a3 <;> cases w1 <;> cases w2 <;> cases w3 <;> rfl

theorem andL_succ (P Q : Nat → Bool) (x : Nat → Bool) (n : Nat) :
    andL P Q x (n + 1) = (andL P Q x n && litOK P Q (x n) n) := by
  show (andL P Q x n && (!P n || x n) && (!Q n || !x n)) = (andL P Q x n && ((!P n || x n) && (!Q n || !x n)))
  cases andL P Q x n <;> cases P n <;> cases Q n <;> cases x n <;> rfl

theorem and_split (P Q : Nat → Bool) (B b c : Nat) (hbc : b ≠ c) (y z : Nat → Bool) :
    ∀ n, andL P Q (embM B b c y z) n = ((AY P Q B b y n && AZ P Q B b c z n) && A0 P Q B b c n)
  | 0 => rfl
  | n + 1 => by
    have hb : (blkM B b n && blkM B c n) = false := by
      cases e1 : blkM B b n
      · rfl
      · cases e2 : blkM B c n
        · rfl
        · exact absurd ((LibMod.beq_true e1).symm.trans (LibMod.beq_true e2)) hbc
    have st : litOK P Q (embM B b c y z n) n = (((!blkM B b n || litOK P Q (y (md B n)) n)
        && (blkM B b n || !blkM B c n || litOK P Q (z (md B n)) n)) && (blkM B b n || blkM B c n || litOK P Q false n)) :=
      step_split (P n) (Q n) (blkM B b n) (blkM B c n) (y (md B n)) (z (md B n)) hb
    rw [andL_succ, and_split P Q B b c hbc y z n]
    exact mix _ _ _ _ _ _ _ st

/-- **Each block pair needs about B - log2 m ANDs touching both blocks: 2^B <= m * 2^j.** -/
theorem pair_many (m B : Nat) (hpos : 0 < m) (n U k : Nat) (P Q : Nat → Nat → Bool) (cf : Nat → Nat)
    (T : Nat → Bool) (hC : ∀ x, CSA m n U P Q cf T x = fkM B x k) (b c : Nat) (hbc : b < c) (hck : c < k) :
    Nat.pow 2 B ≤ m * Nat.pow 2 (jR (fun u => !touchL B n (P u) (Q u) c || !touchL B n (P u) (Q u) b) U) := by
  match Nat.lt_or_ge (m * Nat.pow 2 (jR (fun u => !touchL B n (P u) (Q u) c || !touchL B n (P u) (Q u) b) U)) (Nat.pow 2 B) with
  | .inr g => exact g
  | .inl hL =>
    exfalso
    exact pair_absBC m B hpos (embM B b c) U (fun u x => ind (andL (P u) (Q u) x n)) (fun u v => cf u * v) T
      (fun u => !touchL B n (P u) (Q u) c) (fun u => !touchL B n (P u) (Q u) b)
      (fun u => fun y => AY (P u) (Q u) B b y n)
      (fun u a z => md m (ind ((a && AZ (P u) (Q u) B b c z n) && A0 (P u) (Q u) B b c n)))
      (fun u _ ha w z z' => by
        cases e : touchL B n (P u) (Q u) c
        · rw [andL_agree (P u) (Q u) _ _ n (fun j hj hne => touchL_off B n (P u) (Q u) c e j hj (emb_diffA B b c w z z' j hne))]
        · rw [e] at ha; exact Bool.noConfusion ha)
      (fun u _ hb w w' z => by
        cases e : touchL B n (P u) (Q u) b
        · rw [andL_agree (P u) (Q u) _ _ n (fun j hj hne => touchL_off B n (P u) (Q u) b e j hj (emb_diffB B b c w w' z j hne))]
        · rw [e] at hb; exact Bool.noConfusion hb)
      (fun u _ _ _ w z => by
        show md m (ind (andL (P u) (Q u) (embM B b c w z) n)) = _
        rw [and_split (P u) (Q u) B b c (Nat.ne_of_lt hbc) w z n])
      (fun y z => (hC _).trans (fk_embM B k b c hbc hck y z))
      hL

end LibAccPairAndSplit

#print axioms LibAccPairAndSplit.step_split
#print axioms LibAccPairAndSplit.mix
#print axioms LibAccPairAndSplit.andL_succ
#print axioms LibAccPairAndSplit.and_split
#print axioms LibAccPairAndSplit.pair_many
