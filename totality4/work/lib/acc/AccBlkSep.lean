/-
  lib/acc/AccBlkSep.lean — T46 shared library, P vs NP cell 5' (round 992, W66blk).
  **Six inputs that are each read by at most one gate already break separation.** Take a depth-2 circuit of MOD_6
  gates (gate i is on iff h i (count of its weighted inputs mod 6)). Suppose six distinct inputs pos 0..5 are each
  read by at most one gate: gate i has weight 0 on every pos k with k ≠ π i. Then some input with a zero has the same
  count of gates that are on, mod 6, as the all-ones input (blk_notSep). Proof: fix every other input to 1 (yb); then
  each gate depends on at most one of the six inputs (gate, far), so the count splits as a constant plus a sum of
  per-input contributions (Kronecker sums kron_in, kron_out, and a sum swap), and AccFanin1.fanin1_notSep applies.
  Consequence: in a circuit that separates AND by the count mod 6, at most five inputs are read only by single
  gates. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFanin1
import lib.acc.AccW66Final
namespace LibAccBlkSep
set_option autoImplicit false
open LibMod (md)
open LibAccDep2Sep (gsum gsum_congr)
open LibAccHashCnt (ind)
open LibAccMod2Affine (sw sw_congr)

/-- Inputs pos 0 .. pos (m-1) take the values b, every other input is 1. -/
def yb (pos : Nat → Nat) (b : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | m + 1, x => cond (Nat.beq x (pos m)) (b m) (yb pos b m x)

theorem yb_true (pos : Nat → Nat) : ∀ m x, yb pos (fun _ => true) m x = true
  | 0, _ => rfl
  | m + 1, x => by
    show cond (Nat.beq x (pos m)) true (yb pos (fun _ => true) m x) = true
    rw [yb_true pos m x]; cases Nat.beq x (pos m) <;> rfl

theorem yb_congr (pos : Nat → Nat) (b b' : Nat → Bool) : ∀ m, (∀ k, k < m → b k = b' k) → ∀ x, yb pos b m x = yb pos b' m x
  | 0, _, _ => rfl
  | m + 1, h, x => by
    show cond (Nat.beq x (pos m)) (b m) (yb pos b m x) = cond (Nat.beq x (pos m)) (b' m) (yb pos b' m x)
    rw [h m (Nat.lt_succ_self m), yb_congr pos b b' m (fun k hk => h k (Nat.lt_succ_of_lt hk)) x]

theorem yb_diff (pos : Nat → Nat) (b b' : Nat → Bool) : ∀ m x, yb pos b m x ≠ yb pos b' m x →
    ∃ k, k < m ∧ x = pos k ∧ b k ≠ b' k
  | 0, _, h => absurd rfl h
  | m + 1, x, h => by
    cases e : Nat.beq x (pos m)
    · have h' : yb pos b m x ≠ yb pos b' m x := fun q => h (by
        show cond (Nat.beq x (pos m)) (b m) (yb pos b m x) = cond (Nat.beq x (pos m)) (b' m) (yb pos b' m x)
        rw [e]; exact q)
      obtain ⟨k, hk, hx, hb⟩ := yb_diff pos b b' m x h'
      exact ⟨k, Nat.lt_succ_of_lt hk, hx, hb⟩
    · refine ⟨m, Nat.lt_succ_self m, Nat.eq_of_beq_eq_true e, fun q => h ?_⟩
      show cond (Nat.beq x (pos m)) (b m) (yb pos b m x) = cond (Nat.beq x (pos m)) (b' m) (yb pos b' m x)
      rw [e]; exact q

theorem yb_at (pos : Nat → Nat) (b : Nat → Bool) (hinj : ∀ k k', k < 6 → k' < 6 → pos k = pos k' → k = k') :
    ∀ m, m ≤ 6 → ∀ k, k < m → yb pos b m (pos k) = b k
  | 0, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | m + 1, hm, k, hk => by
    show cond (Nat.beq (pos k) (pos m)) (b m) (yb pos b m (pos k)) = b k
    cases e : Nat.beq (pos k) (pos m)
    · have hkm : k ≠ m := fun q => by rw [q, LibMod.beq_self] at e; exact Bool.noConfusion e
      exact yb_at pos b hinj m (Nat.le_of_succ_le hm) k (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hkm)
    · have q := hinj k m (Nat.lt_of_lt_of_le hk hm) (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm) (Nat.eq_of_beq_eq_true e)
      rw [q]; rfl

theorem sw_agree (a : Nat → Nat) (y y' : Nat → Bool) : ∀ n, (∀ x, x < n → y x ≠ y' x → a x = 0) → sw a y n = sw a y' n
  | 0, _ => rfl
  | n + 1, h => by
    show sw a y n + cond (y n) (a n) 0 = sw a y' n + cond (y' n) (a n) 0
    rw [sw_agree a y y' n (fun x hx => h x (Nat.lt_succ_of_lt hx))]
    cases hy : y n <;> cases hy' : y' n
    · rfl
    · rw [h n (Nat.lt_succ_self n) (by rw [hy, hy']; intro q; cases q)]; rfl
    · rw [h n (Nat.lt_succ_self n) (by rw [hy, hy']; intro q; cases q)]; rfl
    · rfl

def upd1 (p : Nat) (c : Bool) : Nat → Bool := fun k => cond (Nat.beq k p) c true

theorem kron_out (g : Nat → Nat) (p : Nat) : ∀ m, m ≤ p → gsum (fun k => cond (Nat.beq k p) (g k) 0) m = 0
  | 0, _ => rfl
  | m + 1, h => by
    show gsum (fun k => cond (Nat.beq k p) (g k) 0) m + cond (Nat.beq m p) (g m) 0 = 0
    rw [kron_out g p m (Nat.le_of_succ_le h),
      LibAccSig3NLogN.beq_false_of_ne _ _ (fun q => by rw [q] at h; exact Nat.not_succ_le_self p h)]
    rfl

theorem kron_in (g : Nat → Nat) (p : Nat) : ∀ m, p < m → gsum (fun k => cond (Nat.beq k p) (g k) 0) m = g p
  | 0, h => absurd h (Nat.not_lt_zero p)
  | m + 1, h => by
    show gsum (fun k => cond (Nat.beq k p) (g k) 0) m + cond (Nat.beq m p) (g m) 0 = g p
    match Nat.lt_or_ge p m with
    | .inl hl =>
      rw [kron_in g p m hl, LibAccSig3NLogN.beq_false_of_ne _ _ (fun q => by rw [q] at hl; exact Nat.lt_irrefl p hl)]
      rfl
    | .inr hg =>
      have e : p = m := Nat.le_antisymm (Nat.le_of_lt_succ h) hg
      rw [← e, kron_out g p p (Nat.le_refl p), LibMod.beq_self]
      exact Nat.zero_add _

/-- The count of gates that are on. -/
def Cnt (h : Nat → Nat → Bool) (a : Nat → Nat → Nat) (r n : Nat) (y : Nat → Bool) : Nat :=
  gsum (fun i => ind (h i (md 6 (sw (a i) y n)))) r

theorem Cnt_congr (h : Nat → Nat → Bool) (a : Nat → Nat → Nat) (r n : Nat) (y y' : Nat → Bool) (hy : ∀ x, y x = y' x) :
    Cnt h a r n y = Cnt h a r n y' :=
  gsum_congr _ _ r (fun i _ => by rw [sw_congr (a i) y y' n (fun x _ => hy x)])

/-- **Six inputs each read by at most one gate (gate i may read only pos (pi i)) leave the circuit not Sep:** some
    input with a zero has the same count of gates on, mod 6, as the all-ones input. -/
theorem blk_notSep (h : Nat → Nat → Bool) (a : Nat → Nat → Nat) (r n : Nat) (pos π : Nat → Nat)
    (hpos : ∀ k, k < 6 → pos k < n) (hinj : ∀ k k', k < 6 → k' < 6 → pos k = pos k' → k = k')
    (hπ : ∀ i, i < r → ∀ k, k < 6 → k ≠ π i → a i (pos k) = 0) :
    ∃ y : Nat → Bool, (∃ x, x < n ∧ y x = false) ∧ md 6 (Cnt h a r n y) = md 6 (Cnt h a r n (fun _ => true)) := by
  let Y : (Nat → Bool) → Nat → Bool := fun b => yb pos b 6
  let φ : Nat → Bool → Bool := fun i c => h i (md 6 (sw (a i) (Y (upd1 (π i) c)) n))
  have gate : ∀ b i, i < r → h i (md 6 (sw (a i) (Y b) n)) = φ i (b (π i)) := fun b i hi => by
    show _ = h i (md 6 (sw (a i) (Y (upd1 (π i) (b (π i)))) n))
    rw [sw_agree (a i) (Y b) (Y (upd1 (π i) (b (π i)))) n (fun x _ hx => by
      obtain ⟨k, hk, hxk, hb⟩ := yb_diff pos b _ 6 x hx
      cases e : Nat.beq k (π i)
      · have hne : k ≠ π i := fun q => by rw [q, LibMod.beq_self] at e; exact Bool.noConfusion e
        rw [hxk]; exact hπ i hi k hk hne
      · exfalso; apply hb
        show b k = cond (Nat.beq k (π i)) (b (π i)) true
        rw [e, Nat.eq_of_beq_eq_true e]; rfl)]
  have far : ∀ i c, 6 ≤ π i → φ i c = φ i true := fun i c hp => by
    show h i (md 6 (sw (a i) (Y (upd1 (π i) c)) n)) = h i (md 6 (sw (a i) (Y (upd1 (π i) true)) n))
    rw [sw_congr (a i) _ (Y (upd1 (π i) true)) n (fun x _ => yb_congr pos _ _ 6 (fun k hk => by
      have hne : Nat.beq k (π i) = false := LibAccSig3NLogN.beq_false_of_ne _ _ (fun q => by
        rw [q] at hk; exact absurd hk (Nat.not_lt_of_ge hp))
      show cond (Nat.beq k (π i)) c true = cond (Nat.beq k (π i)) true true
      rw [hne]; rfl) x)]
  let f : Nat → Bool → Nat := fun k c => gsum (fun i => cond (Nat.beq k (π i)) (ind (φ i c)) 0) r
  let C : Nat := gsum (fun i => cond (Nat.blt (π i) 6) 0 (ind (φ i true))) r
  have split : ∀ b, Cnt h a r n (Y b) = C + gsum (fun k => f k (b k)) 6 := fun b => by
    have pt : ∀ i, i < r → ind (h i (md 6 (sw (a i) (Y b) n)))
        = cond (Nat.blt (π i) 6) 0 (ind (φ i true)) + gsum (fun k => cond (Nat.beq k (π i)) (ind (φ i (b k))) 0) 6 :=
      fun i hi => by
        rw [gate b i hi]
        match Nat.lt_or_ge (π i) 6 with
        | .inl hl =>
          rw [show Nat.blt (π i) 6 = true from Nat.ble_eq_true_of_le hl]
          exact (Eq.trans (Nat.zero_add _) (kron_in (fun k => ind (φ i (b k))) (π i) 6 hl)).symm
        | .inr hg =>
          rw [LibAccFanin1.blt_f hg, far i (b (π i)) hg]
          exact (Eq.trans (congrArg (ind (φ i true) + ·) (kron_out (fun k => ind (φ i (b k))) (π i) 6 hg)) (Nat.add_zero _)).symm
    show gsum (fun i => ind (h i (md 6 (sw (a i) (Y b) n)))) r = C + gsum (fun k => f k (b k)) 6
    rw [LibAccW66Cube.gs_eq _ _ r pt, LibAccW66Cube.gs_add]
    exact congrArg (C + ·) (LibAccW65Sum.gs_swap (fun k i => cond (Nat.beq k (π i)) (ind (φ i (b k))) 0) r 6).symm
  obtain ⟨b', ⟨k, hk, hbk⟩, hm⟩ := LibAccFanin1.fanin1_notSep f 6 (Nat.le_refl 6)
  refine ⟨Y b', ⟨pos k, hpos k hk, ?_⟩, ?_⟩
  · show yb pos b' 6 (pos k) = false
    rw [yb_at pos b' hinj 6 (Nat.le_refl 6) k hk]; exact hbk
  · have h1 : Cnt h a r n (fun _ => true) = Cnt h a r n (Y (fun _ => true)) :=
      Cnt_congr h a r n _ _ (fun x => (yb_true pos 6 x).symm)
    rw [h1, split b', split (fun _ => true), ← LibMod.md_add_r (by decide), hm, LibMod.md_add_r (by decide)]

end LibAccBlkSep

#print axioms LibAccBlkSep.yb
#print axioms LibAccBlkSep.yb_true
#print axioms LibAccBlkSep.yb_congr
#print axioms LibAccBlkSep.yb_diff
#print axioms LibAccBlkSep.yb_at
#print axioms LibAccBlkSep.sw_agree
#print axioms LibAccBlkSep.upd1
#print axioms LibAccBlkSep.kron_out
#print axioms LibAccBlkSep.kron_in
#print axioms LibAccBlkSep.Cnt
#print axioms LibAccBlkSep.Cnt_congr
#print axioms LibAccBlkSep.blk_notSep
