/-
  lib/acc/AccPropNorm.lean — T46 shared library, P vs NP cell 5' (round 896, route m1 of W65). **Normal form: no gate
  row is a multiple of an earlier one.** Gates g are y -> h g (md 6 (sw (a g) y n)). Processing gates one by one, a new
  gate whose row is c times the row of a kept gate (mod 6, c < 6; decided by finite search propB / exC, no excluded
  middle) is absorbed into that gate with AccPropMerge.merge_prop; otherwise it is appended (prop_norm). The result
  computes the same XOR, has at most as many wires, every kept row is an original row, and for g' < g no c < 6 gives
  row g = c * row g' (PropOK). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccPropMerge
import lib.acc.AccGateMerge
namespace LibAccPropNorm
set_option autoImplicit false
open LibMod (md)
open LibAccMod2Affine (sw)
open LibAccSubXorTop (xsF)
open LibAccDep2Sep (gsum gsum_congr)
open LibAccMod3Gates (sz)
open LibAccUniW (supp)
open LibAccOneFacet (exB exB_t exB_f)
open LibAccTopPartners (fnd fnd_spec)
open LibAccGateMerge (allN allN_spec allN_f xsF_congr xsF_upd upd upd_eq upd_ne lt_or_eq_of_lt_succ)

/-- The gate family. -/
def GF (n : Nat) (a : Nat → Nat → Nat) (h : Nat → Nat → Bool) : Nat → (Nat → Bool) → Bool :=
  fun g y => h g (md 6 (sw (a g) y n))

/-- Row b is c times row a below n. -/
def propB (a b : Nat → Nat) (n c : Nat) : Bool := allN (fun e => Nat.beq (b e) (md 6 (c * a e))) n

def exC (a b : Nat → Nat) (n : Nat) : Bool := exB (fun c => propB a b n c) 6

def wires (n : Nat) (a : Nat → Nat → Nat) (r : Nat) : Nat := gsum (fun g => sz (supp (a g)) n) r

def PropOK (n r : Nat) (a : Nat → Nat → Nat) (h : Nat → Nat → Bool)
    (r' : Nat) (a' : Nat → Nat → Nat) (h' : Nat → Nat → Bool) : Prop :=
  (∀ y, xsF (GF n a' h') r' y = xsF (GF n a h) r y) ∧ wires n a' r' ≤ wires n a r ∧
  (∀ g' g, g' < g → g < r' → ∀ c, c < 6 → propB (a' g') (a' g) n c = false) ∧
  (∀ g, g < r' → ∃ k, k < r ∧ ∀ e, a' g e = a k e)

theorem propB_spec (a b : Nat → Nat) (n c : Nat) (h : propB a b n c = true) : ∀ e, e < n → b e = md 6 (c * a e) :=
  fun e he => Nat.eq_of_beq_eq_true (allN_spec _ n h e he)

theorem exC_f (a b : Nat → Nat) (n : Nat) (h : exC a b n = false) : ∀ c, c < 6 → propB a b n c = false :=
  exB_f _ 6 h

/-- **prop_norm.** -/
theorem prop_norm (n : Nat) (a : Nat → Nat → Nat) (h : Nat → Nat → Bool) :
    ∀ r, ∃ r' a' h', PropOK n r a h r' a' h'
  | 0 => ⟨0, a, h, fun _ => rfl, Nat.le_refl _, fun _ g _ hg => absurd hg (Nat.not_lt_zero g),
      fun g hg => absurd hg (Nat.not_lt_zero g)⟩
  | r + 1 => by
    obtain ⟨r', a', h', h1, h2, h3, h4⟩ := prop_norm n a h r
    cases e : exB (fun g => exC (a' g) (a r) n) r'
    · -- append
      refine ⟨r' + 1, upd a' r' (a r), upd h' r' (h r), ?_, ?_, ?_, ?_⟩
      · intro y
        show xor (xsF (GF n (upd a' r' (a r)) (upd h' r' (h r))) r' y) (GF n (upd a' r' (a r)) (upd h' r' (h r)) r' y)
          = xor (xsF (GF n a h) r y) (GF n a h r y)
        rw [xsF_congr _ (GF n a' h') y r' (fun g hg => by
          show upd h' r' (h r) g (md 6 (sw (upd a' r' (a r) g) y n)) = h' g (md 6 (sw (a' g) y n))
          rw [upd_ne h' r' (h r) g (Nat.ne_of_lt hg), upd_ne a' r' (a r) g (Nat.ne_of_lt hg)]), h1 y]
        show xor _ (upd h' r' (h r) r' (md 6 (sw (upd a' r' (a r) r') y n))) = _
        rw [upd_eq, upd_eq]; rfl
      · show gsum (fun g => sz (supp (upd a' r' (a r) g)) n) r' + sz (supp (upd a' r' (a r) r')) n
          ≤ wires n a r + sz (supp (a r)) n
        rw [gsum_congr _ (fun g => sz (supp (a' g)) n) r' (fun g hg => by
          show sz (supp (upd a' r' (a r) g)) n = sz (supp (a' g)) n
          rw [upd_ne a' r' (a r) g (Nat.ne_of_lt hg)]), upd_eq]
        exact Nat.add_le_add_right h2 _
      · intro g' g hlt hg c hc
        cases lt_or_eq_of_lt_succ hg with
        | inl l =>
          rw [upd_ne a' r' (a r) g' (Nat.ne_of_lt (Nat.lt_trans hlt l)), upd_ne a' r' (a r) g (Nat.ne_of_lt l)]
          exact h3 g' g hlt l c hc
        | inr eg =>
          have l' : g' < r' := eg ▸ hlt
          rw [upd_ne a' r' (a r) g' (Nat.ne_of_lt l'), eg, upd_eq]
          exact exC_f _ _ n (exB_f _ r' e g' l') c hc
      · intro g hg
        cases lt_or_eq_of_lt_succ hg with
        | inl l =>
          obtain ⟨k, hk, ek⟩ := h4 g l
          refine ⟨k, Nat.lt_succ_of_lt hk, fun e' => ?_⟩
          rw [upd_ne a' r' (a r) g (Nat.ne_of_lt l)]; exact ek e'
        | inr eg => exact ⟨r, Nat.lt_succ_self r, fun e' => by rw [eg, upd_eq]⟩
    · -- absorb into a kept gate
      have s := fnd_spec _ r' e
      generalize fnd (fun g => exC (a' g) (a r) n) r' = g1 at s
      have sc := fnd_spec _ 6 s.2
      generalize fnd (fun c => propB (a' g1) (a r) n c) 6 = c at sc
      have hp := propB_spec (a' g1) (a r) n c sc.2
      refine ⟨r', a', upd h' g1 (fun v => xor (h' g1 v) (h r (md 6 (c * v)))), ?_, ?_, h3, fun g hg => match h4 g hg with | ⟨k, hk, ek⟩ => ⟨k, Nat.lt_succ_of_lt hk, ek⟩⟩
      · intro y
        rw [xsF_upd (GF n a' h') (GF n a' (upd h' g1 (fun v => xor (h' g1 v) (h r (md 6 (c * v)))))) y g1 (GF n a h r y)
          (fun g hg => by
            show upd h' g1 _ g (md 6 (sw (a' g) y n)) = h' g (md 6 (sw (a' g) y n))
            rw [upd_ne h' g1 _ g hg])
          (by
            show upd h' g1 (fun v => xor (h' g1 v) (h r (md 6 (c * v)))) g1 (md 6 (sw (a' g1) y n))
              = xor (h' g1 (md 6 (sw (a' g1) y n))) (h r (md 6 (sw (a r) y n)))
            rw [upd_eq, LibAccPropMerge.gate_prop (h r) (a' g1) (a r) c n hp y])
          r' s.1, h1 y]
        rfl
      · exact Nat.le_trans h2 (Nat.le_add_right _ _)

end LibAccPropNorm

#print axioms LibAccPropNorm.GF
#print axioms LibAccPropNorm.propB
#print axioms LibAccPropNorm.exC
#print axioms LibAccPropNorm.wires
#print axioms LibAccPropNorm.PropOK
#print axioms LibAccPropNorm.propB_spec
#print axioms LibAccPropNorm.exC_f
#print axioms LibAccPropNorm.prop_norm
