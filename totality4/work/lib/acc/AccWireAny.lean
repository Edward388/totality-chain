/-
  lib/acc/AccWireAny.lean — T46 shared library, P vs NP cell 5' (round 1152). The superlinear wire bound with no
  side condition: if R + 1 MOD_3 gates with 0/1 weights on n inputs, XORed with a constant, compute the second
  count bit with at most L*n wires, then 9*n <= 9 + 64*(8L + 3)*L (wires_superlin), so every such circuit has
  wires of order at least n^(3/2). Gates on equal supports are merged as in LibAccGatesLinAny; merging never adds
  wires (gsum_skip).
    gsum_skip, wires_superlin
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccWireLow
import lib.acc.AccGatesLinAny
namespace LibAccWireAny
set_option autoImplicit false
open LibAccDelta3 (T3 nc)
open LibAccSubXor (ev cntB bself bne)
open LibAccSubXorTop (xsF b2f)
open LibAccFacetCount (cntS xsF_congr)
open LibAccFacetList (cntS_eqOn)
open LibAccMergeSame (tx ev_tx)
open LibAccDegGe (exB_any exB_any_t exB_any_f)
open LibAccDep2Sep (gsum gsum_congr)
open LibAccMaxBound (cnt)
open LibAccGatesLinAny (sk sk_lt xsF_skip xsF_upd allEqB allEqB_f bad bad_t exB_true)
open LibAccWireLow (wires_superlin_d)

/-- **Removing term b from a sum.** -/
theorem gsum_skip (f : Nat → Nat) (b : Nat) : ∀ R, b ≤ R → gsum f (R + 1) = gsum (fun h => f (sk b h)) R + f b
  | R, h => by
    match Nat.eq_or_lt_of_le h with
    | .inl e =>
      rw [← e]
      show gsum f b + f b = _
      rw [gsum_congr f (fun h => f (sk b h)) b (fun g l => by rw [sk_lt b g l])]
    | .inr l =>
      match R, l with
      | 0, l0 => exact absurd l0 (Nat.not_lt_zero b)
      | R' + 1, l' =>
        show gsum f (R' + 1) + f (R' + 1) = gsum (fun h => f (sk b h)) R' + f (sk b R') + f b
        rw [gsum_skip f b R' (Nat.le_of_lt_succ l')]
        have e : sk b R' = R' + 1 := by
          show cond (Nat.blt R' b) R' (R' + 1) = R' + 1
          cases a : Nat.blt R' b
          · rfl
          · exact absurd (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true a) (Nat.le_of_lt_succ l')) (Nat.lt_irrefl R')
        rw [e, Nat.add_right_comm]

/-- **Superlinear wires, no side condition.** If R + 1 MOD_3 gates with 0/1 weights on n inputs, XORed with a
  constant c, compute the second count bit with at most L*n wires, then 9*n <= 9 + 64*(8L + 3)*L. -/
theorem wires_superlin (n : Nat) (c : Bool) (L : Nat) : ∀ (R : Nat) (S : Nat → Nat → Bool) (t : Nat → T3),
    (∀ y : Nat → Bool, xsF (fun g y => ev (t g) (cntS (S g) y n)) (R + 1) y = xor c (b2f (cntB y n))) →
    gsum (fun g => cnt (S g) n) (R + 1) ≤ L * n → 9 * n ≤ 9 + 64 * (8 * L + 3) * L
  | R, S, t, hC, hL => by
    cases hs : exB_any (fun g => exB_any (fun g' => bad n S t g g') (R + 1)) (R + 1)
    · refine wires_superlin_d n R S t c L hC (fun g g' hg hg' hne n1 n2 e1 e2 => ?_) hL
      have nb := exB_any_f _ (R + 1) (exB_any_f _ (R + 1) hs g hg) g' hg'
      have nb' : (!Nat.beq g g' && nc (t g) && nc (t g') && exB_any (S g) n && exB_any (S g') n && allEqB (S g) (S g') n) = false := nb
      rw [bne g g' hne, n1, n2, exB_true _ n e1, exB_true _ n e2] at nb'
      exact allEqB_f _ _ n nb'
    · obtain ⟨g, hg, hb0⟩ := exB_any_t _ (R + 1) hs
      obtain ⟨g', hg', hb⟩ := exB_any_t _ (R + 1) hb0
      obtain ⟨hne, n1, n2, eq⟩ := bad_t n S t g g' hb
      have core : ∀ a b, a < b → b < R + 1 → (∀ j, j < n → S a j = S b j) → 9 * n ≤ 9 + 64 * (8 * L + 3) * L := by
        intro a b lab lb eab
        match R, lb with
        | 0, lb0 => exact absurd (Nat.lt_of_lt_of_le lab (Nat.le_of_lt_succ lb0)) (Nat.not_lt_zero a)
        | R' + 1, lb1 =>
          let F : Nat → (Nat → Bool) → Bool := fun h y => ev (t h) (cntS (S h) y n)
          let S2 : Nat → Nat → Bool := fun h => S (sk b h)
          let t2 : Nat → T3 := fun h => cond (Nat.beq h a) (tx (t a) (t b)) (t (sk b h))
          have hC2 : ∀ y : Nat → Bool, xsF (fun h y => ev (t2 h) (cntS (S2 h) y n)) (R' + 1) y = xor c (b2f (cntB y n)) := by
            intro y
            have up := xsF_upd (fun h y => F (sk b h) y) (fun h y => ev (t2 h) (cntS (S2 h) y n)) a y (F b y)
              (fun h ne => by
                show ev (cond (Nat.beq h a) (tx (t a) (t b)) (t (sk b h))) _ = _
                rw [bne h a ne]; rfl)
              (by
                show ev (cond (Nat.beq a a) (tx (t a) (t b)) (t (sk b a))) (cntS (S (sk b a)) y n) = xor (F (sk b a) y) (F b y)
                rw [bself, sk_lt b a lab]
                show ev (tx (t a) (t b)) (cntS (S a) y n) = xor (ev (t a) (cntS (S a) y n)) (ev (t b) (cntS (S b) y n))
                rw [cntS_eqOn (S b) (S a) y n (fun j l => (eab j l).symm), ev_tx])
              (R' + 1) (Nat.lt_of_lt_of_le lab (Nat.le_of_lt_succ lb1))
            rw [up, ← xsF_skip F b y (R' + 1) (Nat.le_of_lt_succ lb1)]
            exact hC y
          have hL2 : gsum (fun h => cnt (S2 h) n) (R' + 1) ≤ L * n := by
            refine Nat.le_trans ?_ hL
            rw [gsum_skip (fun g => cnt (S g) n) b (R' + 1) (Nat.le_of_lt_succ lb1)]
            exact Nat.le_add_right _ _
          exact wires_superlin n c L R' S2 t2 hC2 hL2
      cases Nat.lt_or_ge g g' with
      | inl l => exact core g g' l hg' eq
      | inr ge =>
        exact core g' g (match Nat.eq_or_lt_of_le ge with
          | .inl e => absurd e.symm hne
          | .inr l => l) hg (fun j l => (eq j l).symm)

end LibAccWireAny

#print axioms LibAccWireAny.gsum_skip
#print axioms LibAccWireAny.wires_superlin
