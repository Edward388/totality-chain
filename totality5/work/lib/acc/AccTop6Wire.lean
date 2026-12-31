/-
  lib/acc/AccTop6Wire.lean — T46 shared library, P vs NP cell 5' (round 662). **Wire lower bound for depth-2 MOD_6
  circuits with small bottom gates computing the second count bit.** The sum over positions of the sharing degree is
  at most the sum over gates of the squared support size (deg_sum), so for bottom fan-in at most D and W wires,
  (d + 1) n <= 9 (d + 1)^2 + D W for every d (wire_bound); with d + 1 about n / 18 this is W >= n^2 / (36 D) - O(n/D).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccTop6A
namespace LibAccTop6Wire
set_option autoImplicit false
open LibAccB2Forms (bit1)
open LibAccEisRun (cnt)
open LibAccTop6C (topsum Gate)
open LibAccGreedyInd (cntA le_add_l2)
open LibAccTop6W (inS sh ndS nd rng rng_nd rng_lt)
open LibAccTop6A (sumL share_avg)
open LibMod (md)

/-- Number of entries of L that occur in the support S. -/
def cntS (S : List (Nat × Nat)) : List Nat → Nat
  | [] => 0
  | u :: L => cond (inS u S) 1 0 + cntS S L

def sumC (f : Gate → Nat) : List Gate → Nat
  | [] => 0
  | g :: C => f g + sumC f C

theorem sumC_congr (f h : Gate → Nat) (hf : ∀ g, f g = h g) : ∀ C, sumC f C = sumC h C
  | [] => rfl
  | g :: C => by show f g + sumC f C = h g + sumC h C; rw [hf g, sumC_congr f h hf C]

theorem sumC_add (f h : Gate → Nat) : ∀ C, sumC (fun g => f g + h g) C = sumC f C + sumC h C
  | [] => rfl
  | g :: C => by
    show f g + h g + sumC (fun g => f g + h g) C = f g + sumC f C + (h g + sumC h C)
    rw [sumC_add f h C]; lib_nat

theorem sumC_zero : ∀ C : List Gate, 0 = sumC (fun _ => 0) C
  | [] => rfl
  | _ :: C => by show 0 = 0 + sumC (fun _ => 0) C; rw [← sumC_zero C]

theorem sumC_le (f h : Gate → Nat) (hf : ∀ g, f g ≤ h g) : ∀ C, sumC f C ≤ sumC h C
  | [] => Nat.le_refl _
  | g :: C => Nat.add_le_add (hf g) (sumC_le f h hf C)

theorem sumL_le (f h : Nat → Nat) (hf : ∀ v, f v ≤ h v) : ∀ L, sumL f L ≤ sumL h L
  | [] => Nat.le_refl _
  | u :: L => Nat.add_le_add (hf u) (sumL_le f h hf L)

theorem cond_or (a b : Bool) : cond (a || b) 1 0 ≤ cond a 1 0 + cond b 1 0 := by
  cases a <;> cases b <;> decide

theorem sh_le (v u : Nat) : ∀ C : List Gate, cond (sh C v u) 1 0 ≤ sumC (fun g => cond (inS v g.1 && inS u g.1) 1 0) C
  | [] => Nat.le_refl _
  | _ :: C => Nat.le_trans (cond_or _ _) (Nat.add_le_add_left (sh_le v u C) _)

theorem cond_and (a b : Bool) (K : Nat) : cond (a && b) 1 0 + cond a K 0 = cond a (cond b 1 0 + K) 0 := by
  cases a <;> cases b <;> rfl

/-- deg v <= sum over the gates at v of the number of positions of L in that gate. -/
theorem deg_le (C : List Gate) (v : Nat) : ∀ L : List Nat,
    cntA (sh C) v L ≤ sumC (fun g => cond (inS v g.1) (cntS g.1 L) 0) C
  | [] => Nat.zero_le _
  | u :: L => by
    show cond (sh C v u) 1 0 + cntA (sh C) v L ≤ sumC (fun g => cond (inS v g.1) (cond (inS u g.1) 1 0 + cntS g.1 L) 0) C
    have e : sumC (fun g => cond (inS v g.1) (cond (inS u g.1) 1 0 + cntS g.1 L) 0) C
        = sumC (fun g => cond (inS v g.1 && inS u g.1) 1 0) C + sumC (fun g => cond (inS v g.1) (cntS g.1 L) 0) C := by
      rw [← sumC_add]
      exact sumC_congr _ _ (fun g => (cond_and _ _ _).symm) C
    rw [e]
    exact Nat.add_le_add (sh_le v u C) (deg_le C v L)

/-- Swap of the two sums. -/
theorem swap (f : Nat → Gate → Nat) (C : List Gate) : ∀ L : List Nat,
    sumL (fun v => sumC (f v) C) L = sumC (fun g => sumL (fun v => f v g) L) C
  | [] => sumC_zero C
  | u :: L => by
    show sumC (f u) C + sumL (fun v => sumC (f v) C) L = sumC (fun g => f u g + sumL (fun v => f v g) L) C
    rw [swap f C L, sumC_add]

theorem sumL_cond (S : List (Nat × Nat)) (K : Nat) : ∀ L : List Nat,
    sumL (fun v => cond (inS v S) K 0) L = K * cntS S L
  | [] => rfl
  | u :: L => by
    show cond (inS u S) K 0 + sumL (fun v => cond (inS v S) K 0) L = K * (cond (inS u S) 1 0 + cntS S L)
    rw [sumL_cond S K L, Nat.left_distrib]
    cases inS u S
    · show 0 + _ = K * 0 + _; rw [Nat.mul_zero]
    · show K + _ = K * 1 + _; rw [Nat.mul_one]

/-- No entry of L equals p. -/
theorem cnt_none (p : Nat) (q : Nat) : ∀ L : List Nat, (∀ w, w ∈ L → w ≠ p) → cntS [(p, q)] L = 0
  | [] => fun _ => rfl
  | u :: L => fun h => by
    show cond (Nat.beq p u || false) 1 0 + cntS [(p, q)] L = 0
    cases hb : Nat.beq p u with
    | true => exact absurd (LibMod.beq_true hb).symm (h u (List.Mem.head _))
    | false => rw [cnt_none p q L (fun w hw => h w (List.Mem.tail _ hw))]; rfl

theorem cnt_one (e : Nat × Nat) : ∀ L : List Nat, nd L → cntS [e] L ≤ 1
  | [] => fun _ => Nat.zero_le _
  | u :: L => fun h => by
    show cond (Nat.beq e.1 u || false) 1 0 + cntS [e] L ≤ 1
    cases hb : Nat.beq e.1 u with
    | false => show 0 + _ ≤ 1; rw [Nat.zero_add]; exact cnt_one e L h.2
    | true =>
      have ee := LibMod.beq_true hb
      have z : cntS [e] L = 0 := by
        have := cnt_none e.1 e.2 L (fun w hw ew => h.1 w hw (by rw [ew, ee]))
        exact this
      rw [z]; exact Nat.le_refl _

theorem cntS_cons (e : Nat × Nat) (S : List (Nat × Nat)) : ∀ L : List Nat, cntS (e :: S) L ≤ cntS [e] L + cntS S L
  | [] => Nat.le_refl _
  | u :: L => by
    show cond (Nat.beq e.1 u || inS u S) 1 0 + cntS (e :: S) L
      ≤ cond (Nat.beq e.1 u || false) 1 0 + cntS [e] L + (cond (inS u S) 1 0 + cntS S L)
    have h1 := cond_or (Nat.beq e.1 u) (inS u S)
    have h2 := cntS_cons e S L
    have e3 : cond (Nat.beq e.1 u || false) 1 0 = cond (Nat.beq e.1 u) 1 0 := by cases Nat.beq e.1 u <;> rfl
    rw [e3]
    have : cond (Nat.beq e.1 u) 1 0 + cntS [e] L + (cond (inS u S) 1 0 + cntS S L)
        = (cond (Nat.beq e.1 u) 1 0 + cond (inS u S) 1 0) + (cntS [e] L + cntS S L) := by lib_nat
    rw [this]; exact Nat.add_le_add h1 h2

/-- At most |S| distinct positions occur in S. -/
theorem cntS_le : ∀ (S : List (Nat × Nat)) (L : List Nat), nd L → cntS S L ≤ S.length
  | [], L, _ => by
    have : ∀ L : List Nat, cntS [] L = 0 := by
      intro L; induction L with
      | nil => rfl
      | cons u L ih => show 0 + cntS [] L = 0; rw [ih]
    rw [this]; exact Nat.le_refl _
  | e :: S, L, h => by
    show cntS (e :: S) L ≤ S.length + 1
    refine Nat.le_trans (cntS_cons e S L) ?_
    rw [Nat.add_comm S.length 1]
    exact Nat.add_le_add (cnt_one e L h) (cntS_le S L h)

/-- **Sum of sharing degrees <= sum over gates of (support size)^2.** -/
theorem deg_sum (n : Nat) (C : List Gate) :
    sumL (fun v => cntA (sh C) v (rng n)) (rng n) ≤ sumC (fun g => g.1.length * g.1.length) C := by
  refine Nat.le_trans (sumL_le _ _ (fun v => deg_le C v (rng n)) (rng n)) ?_
  rw [swap (fun v g => cond (inS v g.1) (cntS g.1 (rng n)) 0) C (rng n)]
  apply sumC_le; intro g
  show sumL (fun v => cond (inS v g.1) (cntS g.1 (rng n)) 0) (rng n) ≤ g.1.length * g.1.length
  rw [sumL_cond]
  have hc := cntS_le g.1 (rng n) (rng_nd n)
  exact Nat.mul_le_mul hc hc

/-- Wires. -/
def wires (C : List Gate) : Nat := sumC (fun g => g.1.length) C

theorem sq_le (D : Nat) (C : List Gate) (hD : ∀ g, g ∈ C → g.1.length ≤ D) :
    sumC (fun g => g.1.length * g.1.length) C ≤ D * wires C := by
  induction C with
  | nil => exact Nat.zero_le _
  | cons g C ih =>
    show g.1.length * g.1.length + sumC (fun g => g.1.length * g.1.length) C ≤ D * (g.1.length + wires C)
    rw [Nat.left_distrib]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (hD g (List.Mem.head _)))
      (ih (fun g' hg' => hD g' (List.Mem.tail _ hg')))

/-- **Wire bound: (d + 1) n <= 9 (d + 1)^2 + D * wires, for bottom fan-in <= D.** -/
theorem wire_bound (n d D : Nat) (C : List Gate) (h : Nat → Bool)
    (hC : ∀ x : List Bool, x.length = n → h (md 6 (topsum x C)) = bit1 (cnt x))
    (hS : ∀ g, g ∈ C → ndS g.1) (hD : ∀ g, g ∈ C → g.1.length ≤ D) :
    (d + 1) * n ≤ 9 * (d + 1) * (d + 1) + D * wires C :=
  Nat.le_trans (share_avg n d C h hC hS)
    (Nat.add_le_add_left (Nat.le_trans (deg_sum n C) (sq_le D C hD)) _)

end LibAccTop6Wire

#print axioms LibAccTop6Wire.cntS
#print axioms LibAccTop6Wire.sumC
#print axioms LibAccTop6Wire.sumC_congr
#print axioms LibAccTop6Wire.sumC_add
#print axioms LibAccTop6Wire.sumC_zero
#print axioms LibAccTop6Wire.sumC_le
#print axioms LibAccTop6Wire.sumL_le
#print axioms LibAccTop6Wire.cond_or
#print axioms LibAccTop6Wire.sh_le
#print axioms LibAccTop6Wire.cond_and
#print axioms LibAccTop6Wire.deg_le
#print axioms LibAccTop6Wire.swap
#print axioms LibAccTop6Wire.sumL_cond
#print axioms LibAccTop6Wire.cnt_none
#print axioms LibAccTop6Wire.cnt_one
#print axioms LibAccTop6Wire.cntS_cons
#print axioms LibAccTop6Wire.cntS_le
#print axioms LibAccTop6Wire.deg_sum
#print axioms LibAccTop6Wire.wires
#print axioms LibAccTop6Wire.sq_le
#print axioms LibAccTop6Wire.wire_bound
