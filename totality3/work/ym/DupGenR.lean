/-
  ym/DupGenR — T45C-g1 step 22 (polynomial model of the duplicated system, part 1): two copies of the box are
  interleaved, the copies of the link b on the links 2b and 2b+1.  Relabelling the variables (blocks of size B) moves a
  polynomial on one copy to either copy, or swaps the two copies; the value at the interleaved configuration is the
  value at the first copy, the second copy, or the swapped configuration.
    ilv            interleave a list of pairs of link values
    rl, ev_rl      block b ↦ block 2b (k = 0) or 2b+1 (k = B):  valOf (ilv y) (rl k v) = valOf (fst/snd y) v
    sw, ev_sw      block 2b ↔ 2b+1:  valOf (ilv y) (sw v) = valOf (ilv (swap y)) v
  Recursion on a fuel bound (fuel > v), so that no well-founded recursion is used.  Lean 4 core only, no axioms.
-/
import ym.HaarGenI
import ym.HaarGenJ

namespace DupGenR

open LibRat Open.YangMills Open.YangMillsC HaarGenP HaarGenI

/-- interleave the two copies: (a, b) :: y ↦ a :: b :: … -/
def ilv : List ((Nat → Q) × (Nat → Q)) → List (Nat → Q)
  | [] => []
  | p :: y => p.1 :: p.2 :: ilv y

def fstC (y : List ((Nat → Q) × (Nat → Q))) : List (Nat → Q) := y.map Prod.fst
def sndC (y : List ((Nat → Q) × (Nat → Q))) : List (Nat → Q) := y.map Prod.snd
def swC (y : List ((Nat → Q) × (Nat → Q))) : List ((Nat → Q) × (Nat → Q)) := y.map (fun p => (p.2, p.1))

section
variable (B : Nat)

/-- block b ↦ block 2b, shifted by k inside the pair (fuel bounds the number of blocks) -/
def rl (k : Nat) : Nat → Nat → Nat
  | 0, v => v + k
  | f + 1, v => cond (Nat.blt v B) (v + k) (rl k f (v - B) + B + B)

/-- swap the two blocks of every pair -/
def sw : Nat → Nat → Nat
  | 0, v => v
  | f + 1, v => cond (Nat.blt v B) (v + B) (cond (Nat.blt v (B + B)) (v - B) (sw f (v - (B + B)) + B + B))

theorem val_skip (σ : Nat → Q) (c : List (Nat → Q)) (w : Nat) :
    valOf B (σ :: c) (w + B) = valOf B c w := by
  show cond (Nat.blt (w + B) B) _ _ = _
  rw [HaarGenJ.blt_big]
  show valOf B c (w + B - B) = _
  rw [LibNatSub.add_sub_r]

theorem val_low (σ : Nat → Q) (c : List (Nat → Q)) (v : Nat) (hv : Nat.blt v B = true) :
    valOf B (σ :: c) v = σ v := by
  show cond (Nat.blt v B) _ _ = _
  rw [hv]; rfl

theorem val_high (σ : Nat → Q) (c : List (Nat → Q)) (v : Nat) (hv : Nat.blt v B = false) :
    valOf B (σ :: c) v = valOf B c (v - B) := by
  show cond (Nat.blt v B) _ _ = _
  rw [hv]; rfl

theorem le_of_blt_false {v B : Nat} (h : Nat.blt v B = false) : B ≤ v := by
  cases Nat.lt_or_ge v B with
  | inl hl =>
    have t : Nat.blt v B = true := Nat.ble_eq_true_of_le hl
    rw [h] at t; exact Bool.noConfusion t
  | inr hr => exact hr

/-- a + b ≤ c + b ⇒ a ≤ c (by hand; core Nat.le_of_add_le_add_right uses propext) -/
theorem le_of_add_le_add_r' {a c : Nat} : ∀ b, a + b ≤ c + b → a ≤ c
  | 0, h => h
  | b + 1, h => le_of_add_le_add_r' b (Nat.le_of_succ_le_succ h)

theorem sub_add_cancel' {v B : Nat} (h : B ≤ v) : v - B + B = v := LibNatSub.sub_add h

/-- **the first copy**: block b of the interleaved configuration at 2b -/
theorem ev_rl0 (hB : 0 < B) : ∀ (f v : Nat) (y : List ((Nat → Q) × (Nat → Q))), v < f →
    valOf B (ilv y) (rl B 0 f v) = valOf B (fstC y) v
  | 0, _, _, hv => absurd hv (Nat.not_lt_zero _)
  | f + 1, v, [], _ => by
    show valOf B [] _ = valOf B [] v
    rfl
  | f + 1, v, p :: y, hv => by
    cases e : Nat.blt v B with
    | true =>
      show valOf B (p.1 :: p.2 :: ilv y) (cond (Nat.blt v B) (v + 0) _) = valOf B (p.1 :: fstC y) v
      rw [e]
      exact (val_low B _ _ v e).trans (val_low B _ _ v e).symm
    | false =>
      show valOf B (p.1 :: p.2 :: ilv y) (cond (Nat.blt v B) (v + 0) (rl B 0 f (v - B) + B + B)) = valOf B (p.1 :: fstC y) v
      rw [e, Bool.cond_false, val_skip, val_skip, val_high B _ _ v e]
      have hle := le_of_blt_false e
      exact ev_rl0 hB f (v - B) y (Nat.lt_of_lt_of_le (LibNatSub.sub_lt_self' hB hle) (Nat.le_of_lt_succ hv))

/-- **the second copy**: block b of the interleaved configuration at 2b+1 -/
theorem ev_rl1 (hB : 0 < B) : ∀ (f v : Nat) (y : List ((Nat → Q) × (Nat → Q))), v < f →
    valOf B (ilv y) (rl B B f v) = valOf B (sndC y) v
  | 0, _, _, hv => absurd hv (Nat.not_lt_zero _)
  | f + 1, v, [], _ => rfl
  | f + 1, v, p :: y, hv => by
    cases e : Nat.blt v B with
    | true =>
      show valOf B (p.1 :: p.2 :: ilv y) (cond (Nat.blt v B) (v + B) _) = valOf B (p.2 :: sndC y) v
      rw [e, cond_true, val_skip]
      exact (val_low B _ _ v e).trans (val_low B _ _ v e).symm
    | false =>
      show valOf B (p.1 :: p.2 :: ilv y) (cond (Nat.blt v B) (v + B) (rl B B f (v - B) + B + B)) = valOf B (p.2 :: sndC y) v
      rw [e, Bool.cond_false, val_skip, val_skip, val_high B _ _ v e]
      have hle := le_of_blt_false e
      exact ev_rl1 hB f (v - B) y (Nat.lt_of_lt_of_le (LibNatSub.sub_lt_self' hB hle) (Nat.le_of_lt_succ hv))

/-- **the swap of the two copies** -/
theorem ev_sw (hB : 0 < B) : ∀ (f v : Nat) (y : List ((Nat → Q) × (Nat → Q))), v < f →
    valOf B (ilv y) (sw B f v) = valOf B (ilv (swC y)) v
  | 0, _, _, hv => absurd hv (Nat.not_lt_zero _)
  | f + 1, v, [], _ => by
    show valOf B [] _ = valOf B [] v
    rfl
  | f + 1, v, p :: y, hv => by
    show valOf B (p.1 :: p.2 :: ilv y) (sw B (f + 1) v) = valOf B (p.2 :: p.1 :: ilv (swC y)) v
    cases e : Nat.blt v B with
    | true =>
      show valOf B (p.1 :: p.2 :: ilv y) (cond (Nat.blt v B) (v + B) _) = _
      rw [e, cond_true, val_skip]
      exact (val_low B _ _ v e).trans (val_low B _ _ v e).symm
    | false =>
      have hle := le_of_blt_false e
      cases e2 : Nat.blt v (B + B) with
      | true =>
        show valOf B (p.1 :: p.2 :: ilv y) (cond (Nat.blt v B) (v + B) (cond (Nat.blt v (B + B)) (v - B) _)) = _
        rw [e, e2, Bool.cond_false, cond_true, val_high B _ _ v e]
        have e3 : Nat.blt (v - B) B = true := by
          apply Nat.ble_eq_true_of_le
          have h1 : v + 1 ≤ B + B := Nat.le_of_ble_eq_true e2
          have h2 : v - B + 1 + B ≤ B + B := by
            rw [Nat.add_assoc, Nat.add_comm 1 B, ← Nat.add_assoc, sub_add_cancel' hle]; exact h1
          exact le_of_add_le_add_r' B h2
        rw [val_low B _ _ _ e3, val_low B _ _ _ e3]
      | false =>
        have hle2 := le_of_blt_false e2
        show valOf B (p.1 :: p.2 :: ilv y) (cond (Nat.blt v B) (v + B) (cond (Nat.blt v (B + B)) (v - B)
          (sw B f (v - (B + B)) + B + B))) = _
        rw [e, e2, Bool.cond_false, Bool.cond_false, val_skip, val_skip, val_high B _ _ v e]
        have e4 : Nat.blt (v - B) B = false := by
          cases e5 : Nat.blt (v - B) B with
          | false => rfl
          | true =>
            exfalso
            have h1 : v - B + 1 ≤ B := Nat.le_of_ble_eq_true e5
            have h2 : v + 1 ≤ B + B := by
              have := Nat.add_le_add_right h1 B
              rw [Nat.add_assoc, Nat.add_comm 1 B, ← Nat.add_assoc, sub_add_cancel' hle] at this
              exact this
            have t : Nat.blt v (B + B) = true := Nat.ble_eq_true_of_le h2
            rw [e2] at t; exact Bool.noConfusion t
        rw [val_high B _ _ _ e4, LibNatSub.sub_sub' v B B]
        have hB2 : 0 < B + B := Nat.lt_of_lt_of_le hB (Nat.le_add_right B B)
        exact ev_sw hB f (v - (B + B)) y (Nat.lt_of_lt_of_le (LibNatSub.sub_lt_self' hB2 hle2) (Nat.le_of_lt_succ hv))

end

end DupGenR

#print axioms DupGenR.ev_rl0
#print axioms DupGenR.ev_rl1
#print axioms DupGenR.ev_sw
