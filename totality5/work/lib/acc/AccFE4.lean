/-
  lib/acc/AccFE4.lean — T46 shared library, P vs NP cell 5' (round 881, ladder FE). **Fiber counts are counts of
  assignments.** thS k x z adds the columns W i of the inputs i < k with x i = true to the start list z, digitwise mod 6;
  cnt k x counts those inputs. N_nonneg: the counts of AccFE3 are nonnegative. n_witness: if N k v s is not zero (v a
  digit list with the length and digits of a start-zero sum) then some x has thS k x z = v and cnt k x = s mod 4.
  n_total: the counts summed over all v (sumV r) and all s < 4 give 2^k. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFE3
namespace LibAccFE4
set_option autoImplicit false
open LibMod (md)
open LibAccFE1 (s6 sumV shL hd0 tl0 sumV_congr sumV_add sumV_nonneg nn2 six_pos)
open LibAccFE2 (dg6 mulL shK shK_comp shK_six shK_back sumV_shK sumV_congr6 le0_of_nn nn_of_le0)
open LibAccFE3 (isZ pr N sumV_zero)

section
variable (W : Nat → List Nat)

theorem N_nonneg : ∀ (k : Nat) (v : List Nat) (s : Nat), Int.NonNeg (N W k v s)
  | 0, v, s => by
    show Int.NonNeg (cond (isZ v && Nat.beq s 0) 1 0)
    cases isZ v && Nat.beq s 0
    · exact Int.NonNeg.mk 0
    · exact Int.NonNeg.mk 1
  | k + 1, v, s => by
    show Int.NonNeg (N W k v s + N W k (shK 5 (W k) v) (pr s))
    have h1 := N_nonneg k v s
    have h2 := N_nonneg k (shK 5 (W k) v) (pr s)
    generalize N W k v s = p at h1 ⊢
    generalize N W k (shK 5 (W k) v) (pr s) = q at h2 ⊢
    cases h1 with | mk a => cases h2 with | mk b => exact Int.NonNeg.mk (a + b)

/-- Sum of columns of the chosen inputs, starting at z. -/
def thS : Nat → (Nat → Bool) → List Nat → List Nat
  | 0, _, z => z
  | k + 1, x, z => cond (x k) (shK 1 (W k) (thS k x z)) (thS k x z)

end

/-- Number of chosen inputs below k. -/
def cnt : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | k + 1, x => cnt k x + cond (x k) 1 0

/-- Count in the four counters, summed. -/
def tot (W : Nat → List Nat) (k : Nat) (v : List Nat) : Int := N W k v 0 + N W k v 1 + N W k v 2 + N W k v 3

theorem tot_succ (W : Nat → List Nat) (k : Nat) (v : List Nat) :
    tot W (k + 1) v = tot W k v + tot W k (shK 5 (W k) v) := by
  show N W k v 0 + N W k (shK 5 (W k) v) 3 + (N W k v 1 + N W k (shK 5 (W k) v) 0) + (N W k v 2 + N W k (shK 5 (W k) v) 1)
    + (N W k v 3 + N W k (shK 5 (W k) v) 2) = _
  unfold tot; lib_int

theorem tot_zero (W : Nat → List Nat) (v : List Nat) : tot W 0 v = cond (isZ v) 1 0 := by
  show cond (isZ v && true) 1 0 + cond (isZ v && false) 1 0 + cond (isZ v && false) 1 0 + cond (isZ v && false) 1 0 = _
  cases isZ v <;> rfl

/-- **All assignments: the counts sum to 2^k.** -/
theorem n_total (W : Nat → List Nat) (r : Nat) : ∀ k, sumV r (tot W k) = ((2 ^ k : Nat) : Int)
  | 0 => by
    rw [sumV_congr r (tot W 0) (fun v => cond (isZ v) 1 0) (tot_zero W), LibAccFE3.sumV_indZ r]; rfl
  | k + 1 => by
    rw [sumV_congr r (tot W (k + 1)) (fun v => tot W k v + tot W k (shK 5 (W k) v)) (tot_succ W k),
      sumV_add r (tot W k) (fun v => tot W k (shK 5 (W k) v)), sumV_shK r 5 (W k) (tot W k), n_total W r k]
    rw [Nat.pow_succ]
    show ((2 ^ k : Nat) : Int) + ((2 ^ k : Nat) : Int) = ((2 ^ k * 2 : Nat) : Int)
    rw [Nat.mul_two]; rfl

/-- Length. -/
def len : List Nat → Nat
  | [] => 0
  | _ :: v => len v + 1

/-- The zero list of length r. -/
def zr : Nat → List Nat
  | 0 => []
  | r + 1 => 0 :: zr r

theorem len_shL : ∀ (w v : List Nat), len (shL w v) = len v
  | _, [] => rfl
  | w, _ :: v => by show len (shL (tl0 w) v) + 1 = len v + 1; rw [len_shL (tl0 w) v]

theorem dg6_shL : ∀ (w v : List Nat), dg6 (shL w v) = true
  | _, [] => rfl
  | w, u :: v => by
    show (Nat.blt (md 6 (u + hd0 w)) 6 && dg6 (shL (tl0 w) v)) = true
    rw [dg6_shL (tl0 w) v, show Nat.blt (md 6 (u + hd0 w)) 6 = true from Nat.ble_eq_true_of_le (LibMod.md_lt six_pos (u + hd0 w))]; rfl

theorem zr_of : ∀ (r : Nat) (v : List Nat), isZ v = true → len v = r → v = zr r
  | 0, [], _, _ => rfl
  | r + 1, u :: v, h, hl => by
    have hu : Nat.beq u 0 = true := by
      cases e : Nat.beq u 0 with
      | true => rfl
      | false => rw [show isZ (u :: v) = (Nat.beq u 0 && isZ v) from rfl, e] at h; exact Bool.noConfusion h
    have hv : isZ v = true := by rw [show isZ (u :: v) = (Nat.beq u 0 && isZ v) from rfl, hu] at h; exact h
    rw [LibMod.beq_true hu, zr_of r v hv (Nat.succ.inj hl)]; rfl
  | 0, _ :: _, _, hl => Nat.noConfusion hl
  | _ + 1, [], _, hl => Nat.noConfusion hl

theorem beq_lt : ∀ i k : Nat, i < k → Nat.beq i k = false
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | i + 1, k + 1, h => beq_lt i k (Nat.lt_of_succ_lt_succ h)

/-- Change the value at k. -/
def upd (x : Nat → Bool) (k : Nat) (b : Bool) : Nat → Bool := fun i => cond (Nat.beq i k) b (x i)

theorem thS_congr (W : Nat → List Nat) (z : List Nat) (x y : Nat → Bool) :
    ∀ k, (∀ i, i < k → x i = y i) → thS W k x z = thS W k y z
  | 0, _ => rfl
  | k + 1, h => by
    show cond (x k) (shK 1 (W k) (thS W k x z)) (thS W k x z) = cond (y k) (shK 1 (W k) (thS W k y z)) (thS W k y z)
    rw [thS_congr W z x y k (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem cnt_congr (x y : Nat → Bool) : ∀ k, (∀ i, i < k → x i = y i) → cnt k x = cnt k y
  | 0, _ => rfl
  | k + 1, h => by
    show cnt k x + cond (x k) 1 0 = cnt k y + cond (y k) 1 0
    rw [cnt_congr x y k (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem upd_lt (x : Nat → Bool) (k : Nat) (b : Bool) : ∀ i, i < k → upd x k b i = x i := fun i hi => by
  show cond (Nat.beq i k) b (x i) = x i; rw [beq_lt i k hi]; rfl

theorem upd_at (x : Nat → Bool) (k : Nat) (b : Bool) : upd x k b k = b := by
  show cond (Nat.beq k k) b (x k) = b; rw [LibMod.beq_self]; rfl

theorem four_pos : 0 < 4 := Nat.succ_pos 3

theorem md4_succ (c s : Nat) (hs : s < 4) (h : md 4 c = pr s) : md 4 (c + 1) = s := by
  rw [LibMod.md_add four_pos c 1, h]
  match s, hs with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | s + 4, h' => exact absurd h' (fun h'' => Nat.lt_irrefl 4 (Nat.lt_of_le_of_lt (Nat.le_add_left 4 s) h''))

/-- **A nonzero fiber count has a witness.** -/
theorem n_witness (W : Nat → List Nat) (r : Nat) : ∀ (k : Nat) (v : List Nat) (s : Nat), len v = r → dg6 v = true → s < 4 →
    N W k v s ≠ 0 → ∃ x : Nat → Bool, thS W k x (zr r) = v ∧ md 4 (cnt k x) = s
  | 0, v, s, hl, _, hs, hN => by
    have hb : (isZ v && Nat.beq s 0) = true := by
      cases e : (isZ v && Nat.beq s 0) with
      | true => rfl
      | false => exact absurd (show N W 0 v s = 0 by show cond (isZ v && Nat.beq s 0) 1 0 = 0; rw [e]; rfl) hN
    have hz : isZ v = true := by cases e : isZ v with | true => rfl | false => rw [e] at hb; exact Bool.noConfusion hb
    have h0 : Nat.beq s 0 = true := by rw [hz] at hb; exact hb
    refine ⟨fun _ => false, (zr_of r v hz hl).symm, ?_⟩
    rw [LibMod.beq_true h0]; rfl
  | k + 1, v, s, hl, hd, hs, hN => by
    have hN' : N W k v s + N W k (shK 5 (W k) v) (pr s) ≠ 0 := hN
    cases e : decEq (N W k v s) 0 with
    | isTrue h0 =>
      have h1 : N W k (shK 5 (W k) v) (pr s) ≠ 0 := fun h => hN' (by rw [h0, h]; rfl)
      have hps : pr s < 4 := by
        match s, hs with
        | 0, _ => exact Nat.le_of_ble_eq_true rfl
        | 1, _ => exact Nat.le_of_ble_eq_true rfl
        | 2, _ => exact Nat.le_of_ble_eq_true rfl
        | 3, _ => exact Nat.le_of_ble_eq_true rfl
        | s + 4, h' => exact absurd h' (fun h'' => Nat.lt_irrefl 4 (Nat.lt_of_le_of_lt (Nat.le_add_left 4 s) h''))
      obtain ⟨x, hx, hc⟩ := n_witness W r k (shK 5 (W k) v) (pr s)
        (by unfold shK; rw [len_shL]; exact hl) (by unfold shK; exact dg6_shL _ _) hps h1
      refine ⟨upd x k true, ?_, ?_⟩
      · show cond (upd x k true k) (shK 1 (W k) (thS W k (upd x k true) (zr r))) (thS W k (upd x k true) (zr r)) = v
        rw [upd_at, thS_congr W (zr r) (upd x k true) x k (upd_lt x k true), hx]
        exact shK_back 1 5 rfl (W k) v hd
      · show md 4 (cnt k (upd x k true) + cond (upd x k true k) 1 0) = s
        rw [upd_at, cnt_congr (upd x k true) x k (upd_lt x k true)]
        exact md4_succ (cnt k x) s hs hc
    | isFalse h0 =>
      obtain ⟨x, hx, hc⟩ := n_witness W r k v s hl hd hs h0
      refine ⟨upd x k false, ?_, ?_⟩
      · show cond (upd x k false k) (shK 1 (W k) (thS W k (upd x k false) (zr r))) (thS W k (upd x k false) (zr r)) = v
        rw [upd_at, thS_congr W (zr r) (upd x k false) x k (upd_lt x k false), hx]; rfl
      · show md 4 (cnt k (upd x k false) + cond (upd x k false k) 1 0) = s
        rw [upd_at, cnt_congr (upd x k false) x k (upd_lt x k false)]
        exact hc

end LibAccFE4

#print axioms LibAccFE4.N_nonneg
#print axioms LibAccFE4.thS
#print axioms LibAccFE4.cnt
#print axioms LibAccFE4.tot
#print axioms LibAccFE4.tot_succ
#print axioms LibAccFE4.tot_zero
#print axioms LibAccFE4.n_total
#print axioms LibAccFE4.len
#print axioms LibAccFE4.zr
#print axioms LibAccFE4.len_shL
#print axioms LibAccFE4.dg6_shL
#print axioms LibAccFE4.zr_of
#print axioms LibAccFE4.beq_lt
#print axioms LibAccFE4.upd
#print axioms LibAccFE4.thS_congr
#print axioms LibAccFE4.cnt_congr
#print axioms LibAccFE4.upd_lt
#print axioms LibAccFE4.upd_at
#print axioms LibAccFE4.four_pos
#print axioms LibAccFE4.md4_succ
#print axioms LibAccFE4.n_witness
