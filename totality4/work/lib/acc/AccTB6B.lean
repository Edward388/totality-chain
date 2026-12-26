/-
  lib/acc/AccTB6B.lean — T46 shared library, P vs NP cell 5' (round 1014, W66mix step 2).
  **Tardos-Barrington Theorem 6 with extra (large) gates** (tb6B). As AccTB6.tb6, but the mod-6 count is
  cnt(small gates) + E x, where E (the large gates) takes the same value at the origin and at all points ptB ε as soon
  as the chosen block subsets are common zeros of B side polynomials L b j (degree <= s). Then
  m <= (2^(s+1) + B) (2s). Uses AccTBLadderL.ladderL. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccTBLadderL
import lib.acc.AccTB6
import lib.acc.AccMix2
namespace LibAccTB6B
set_option autoImplicit false
open DetChain
open LibMod (ZN znR md)
open LibAccSqZero (Sq sqR)
open LibAccCube1 (sq1R ev)
open LibAccTopDeg (degLe)

open LibAccWeakOr (allF allF_congr weak_or_f2)
open LibAccInterp (cntS ksum)
open LibAccInterpD (interpD interpD_ev interpD_deg)
open LibAccTBStep (K3)
open LibAccTBLadder (inBlk ptB inBlk_lo inBlk_hi inBlk_of off_lt sub_add_of ptB_out ptB_congr allF_wit)
open LibAccTBLadderL (ladderL)
open LibAccTB6 (cnt cnt_congr ksum_mk anyM touch ptB_dep ptB_at ptB_zero sumK sumK_deg sumK_ev ksum_congrK)

/-- **Theorem 6 with extra gates.** As AccTB6.tb6, but the mod-6 count also has a term E x (the large gates) which
    is the same at the origin and at all points ptB ε whenever the chosen block subsets are common zeros of the side
    polynomials L b j (b < B). Then m <= (2^(s+1) + B) (2s). -/
theorem tb6B (r m s : Nat) (g : Nat → (Nat → Bool) → Bool) (S : Nat → Nat → Bool)
    (hg : ∀ i x y, (∀ z, S i z = true → x z = y z) → g i x = g i y)
    (hS : ∀ i j, j < s + 1 → cntS (fun l => S i (j * m + l)) m ≤ s)
    (hT : ∀ i, cntS (fun j => touch (S i) m j) (s + 1) ≤ s)
    (B : Nat) (L : Nat → Nat → Sq (ZN 2) m)
    (hLd : ∀ b j, degLe K3 m (L b j) s) (hL0 : ∀ b j, ev K3 m (L b j) (fun _ => false) = K3.zero)
    (E : (Nat → Bool) → Nat)
    (hE : ∀ qs : Nat → Nat → Bool, (∀ j, j < s + 1 → ∀ b, b < B → ev K3 m (L b j) (qs j) = K3.zero) →
      ∀ ε, E (ptB m qs ε (s + 1)) = E (fun _ => false))
    (hSep : ∀ x, (∃ z, z < (s + 1) * m ∧ x z = true) →
      md 6 (cnt (fun i => g i x) r + E x) ≠ md 6 (cnt (fun i => g i (fun _ => false)) r + E (fun _ => false))) :
    m ≤ (2 ^ (s + 1) + B) * (s + s) := by
  match Nat.lt_or_ge ((2 ^ (s + 1) + B) * (s + s)) m with
  | .inr h => exact h
  | .inl hm =>
    exfalso
    let F : Nat → (Nat → Bool) → ZN 2 := fun i x => LibMod.mk 2 (cond (g i x) 1 0)
    have hF : ∀ i x y, (∀ z, S i z = true → x z = y z) → F i x = F i y := fun i x y h => by
      show LibMod.mk 2 (cond (g i x) 1 0) = LibMod.mk 2 (cond (g i y) 1 0); rw [hg i x y h]
    obtain ⟨qs, hne, hLz, hV⟩ := ladderL r m s (s + 1) F S hF hS B L hLd hL0 hm (s + 1) (Nat.le_refl _)
    have hEq := hE qs hLz
    let pt : (Nat → Bool) → Nat → Bool := fun ε => ptB m qs ε (s + 1)
    have m3 : ∀ ε, md 3 (cnt (fun i => g i (pt ε)) r) = md 3 (cnt (fun i => g i (fun _ => false)) r) := fun ε => by
      have h := hV ε
      have a := ksum_mk 2 g (pt ε) r
      have b := ksum_mk 2 g (fun _ => false) r
      have c : LibMod.mk 2 (cnt (fun i => g i (pt ε)) r) = LibMod.mk 2 (cnt (fun i => g i (fun _ => false)) r) :=
        a.symm.trans (Eq.trans h b)
      exact congrArg (fun v : ZN 2 => v.val) c
    let f : Nat → (Nat → Bool) → ZN 1 := fun i ε => LibMod.mk 1 (cond (g i (pt ε)) 1 0)
    let Q : Sq (ZN 1) (s + 1) := sumK (znR 1) (s + 1) (fun i => interpD (znR 1) (s + 1) (f i)) r
    have fdep : ∀ i p q, (∀ j, j < s + 1 → p j = q j) → f i p = f i q := fun i p q h => by
      show LibMod.mk 1 (cond (g i (pt p)) 1 0) = LibMod.mk 1 (cond (g i (pt q)) 1 0)
      rw [hg i (pt p) (pt q) (fun z _ => ptB_congr m qs qs p q (s + 1) h (fun _ _ _ => rfl) z)]
    have hQd : degLe (znR 1) (s + 1) Q s :=
      sumK_deg (znR 1) (s + 1) s _ (fun i => interpD_deg (znR 1) (fun j => touch (S i) m j) (s + 1) s (f i) (hT i)
        (fun p q h => by
          show LibMod.mk 1 (cond (g i (pt p)) 1 0) = LibMod.mk 1 (cond (g i (pt q)) 1 0)
          rw [hg i (pt p) (pt q) (fun z hz => ptB_dep m qs (S i) p q (s + 1) h z hz)])) r
    have evQ : ∀ p, ev (znR 1) (s + 1) Q p = LibMod.mk 1 (cnt (fun i => g i (pt p)) r) := fun p => by
      rw [sumK_ev]
      have kc := ksum_congrK (znR 1) (fun i q => ev (znR 1) (s + 1) (interpD (znR 1) (s + 1) (f i)) q) f p p r
        (fun i _ => interpD_ev (znR 1) (s + 1) (f i) (fdep i) p)
      rw [kc]
      exact ksum_mk 1 (fun i ε => g i (pt ε)) p r
    have z0 : cnt (fun i => g i (pt (fun _ => false))) r = cnt (fun i => g i (fun _ => false)) r :=
      cnt_congr _ _ (fun i => hg i _ _ (fun z _ => ptB_zero m qs (s + 1) z)) r
    have hw : ∀ p, allF p (s + 1) = false → ev (znR 1) (s + 1) Q p ≠ ev (znR 1) (s + 1) Q (fun _ => false) := fun p hp heq => by
      obtain ⟨j, hj, pj⟩ := allF_wit p (s + 1) hp
      obtain ⟨l, hl, ql⟩ := allF_wit (qs j) m (hne j hj)
      have hz : j * m + l < (s + 1) * m :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hl _) (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right m hj)
      have hx : pt p (j * m + l) = true := by
        show ptB m qs p (s + 1) (j * m + l) = true
        rw [ptB_at m qs p (s + 1) j l hj hl, pj, ql]; rfl
      have d6' := hSep (pt p) ⟨_, hz, hx⟩
      have d6 : md 6 (cnt (fun i => g i (pt p)) r) ≠ md 6 (cnt (fun i => g i (fun _ => false)) r) := fun e => by
        apply d6'
        show md 6 (cnt (fun i => g i (pt p)) r + E (ptB m qs p (s + 1))) = _
        rw [hEq p, LibMod.md_add (by decide : 0 < 6), e, ← LibMod.md_add (by decide : 0 < 6)]
      rw [evQ, evQ, z0] at heq
      have d2 : md 2 (cnt (fun i => g i (pt p)) r) = md 2 (cnt (fun i => g i (fun _ => false)) r) :=
        congrArg (fun v : ZN 1 => v.val) heq
      match LibAccMix2.split23 _ _ d6 with
      | .inl h2 => exact h2 d2
      | .inr h3 => exact h3 (m3 p)
    exact Nat.not_succ_le_self s (weak_or_f2 (s + 1) s Q hQd hw)

end LibAccTB6B

#print axioms LibAccTB6B.tb6B
