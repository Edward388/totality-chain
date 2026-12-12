/-
  stmt/clay/Bisect — T45C-b5b: bisection on [−1/2, 1/2] with exact rational decisions.
  For any B : Q → Q and target t, bis B t k = (a_k, w_k) halves the interval k times, keeping the half where
  B(a) ≤ t ≤ B(a + w) (the sign of B(m) − t is decided on the numerator, sgnB).  If B(−1/2) ≤ t ≤ B(1/2) then for
  every k (bis_inv):  B(a_k) ≤ t ≤ B(a_k + w_k),  −1/2 ≤ a_k,  a_k + w_k ≤ 1/2,  w_k = (1/2)^k (bis_w).
  No modulus of any real number is used: the decisions are on rationals.  Lean 4 core only, no axioms.
-/
import stmt.clay.CSBound

namespace Open.YangMillsC.Bisect

open LibRat Open.YangMills Open.YangMillsC DetChain LibRing LibCS LibGron LibCauchy Open.YangMillsC.CSBound

local notation "Le" => LibGron.le LibRat.ratR LibRat.ratPos
local notation "pwh" => LibGeomCauchy.pw LibRat.ratR Open.YangMillsC.CSBound.hf

/-- the sign test: true iff the numerator is ≥ 0 -/
def sgnB (x : Q) : Bool :=
  match x.num with
  | .ofNat _ => true
  | .negSucc _ => false

theorem sgnB_t (x : Q) (h : sgnB x = true) : ratPos.nn x := by
  unfold sgnB at h
  cases e : x.num with
  | ofNat n => exact ⟨n, e⟩
  | negSucc n => rw [e] at h; exact nomatch h

theorem sgnB_f (x : Q) (h : sgnB x = false) : ratPos.nn (ratR.neg x) := by
  unfold sgnB at h
  cases e : x.num with
  | ofNat n => rw [e] at h; exact nomatch h
  | negSucc n =>
    show NN (negQ x)
    rw [self_norm x, neg_n]
    exact nn_normQ _ ⟨n + 1, by rw [e]; rfl⟩

def mid (p : Q × Q) : Q := ratR.add p.1 (ratR.mul p.2 hf)

def bstep (B : Q → Q) (t : Q) (p : Q × Q) : Q × Q :=
  cond (sgnB (sub ratR (B (mid p)) t)) (p.1, ratR.mul p.2 hf) (mid p, ratR.mul p.2 hf)

def bis (B : Q → Q) (t : Q) : Nat → Q × Q
  | 0 => (ratR.neg hf, ratR.one)
  | k + 1 => bstep B t (bis B t k)

theorem bstep_w (B : Q → Q) (t : Q) (p : Q × Q) : (bstep B t p).2 = ratR.mul p.2 hf := by
  unfold bstep
  cases sgnB (sub ratR (B (mid p)) t) <;> rfl

theorem bis_w (B : Q → Q) (t : Q) : ∀ k, (bis B t k).2 = pwh k
  | 0 => rfl
  | k + 1 => by
    show (bstep B t (bis B t k)).2 = ratR.mul (pwh k) hf
    rw [bstep_w, bis_w B t k]

/-- the invariant of one interval -/
def Inv (B : Q → Q) (t : Q) (p : Q × Q) : Prop :=
  Le (B p.1) t ∧ Le t (B (ratR.add p.1 p.2)) ∧ Le (ratR.neg hf) p.1 ∧ Le (ratR.add p.1 p.2) hf ∧ ratPos.nn p.2

theorem half_add (a w : Q) : ratR.add (mid (a, w)) (ratR.mul w hf) = ratR.add a w := by
  have h := hf_two
  calc ratR.add (mid (a, w)) (ratR.mul w hf) = ratR.add a (ratR.mul w (ratR.mul hf (LibCauchy.two ratR))) := by
        show ratR.add (ratR.add a (ratR.mul w hf)) (ratR.mul w hf) = _
        unfold LibCauchy.two; lib_ring
    _ = ratR.add a w := by rw [h]; lib_ring

theorem step_inv (B : Q → Q) (t : Q) (p : Q × Q) (h : Inv B t p) : Inv B t (bstep B t p) := by
  unfold Inv at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hw2 : ratPos.nn (ratR.mul p.2 hf) := ratPos.nn_mul _ _ h5 nn_hf
  -- a + w/2 ≤ a + w
  have e5 : sub ratR (ratR.add p.1 p.2) (ratR.add p.1 (ratR.mul p.2 hf)) = ratR.mul p.2 hf := by
    have k := hf_two
    calc _ = ratR.add (ratR.mul p.2 (ratR.add ratR.one (ratR.neg (ratR.mul hf (LibCauchy.two ratR)))))
          (ratR.mul p.2 hf) := by unfold sub; unfold LibCauchy.two; lib_ring
      _ = _ := by rw [k]; lib_ring
  have hle : Le (mid p) (ratR.add p.1 p.2) := by
    show ratPos.nn (sub ratR (ratR.add p.1 p.2) (ratR.add p.1 (ratR.mul p.2 hf)))
    rw [e5]; exact hw2
  unfold bstep Inv
  cases hs : sgnB (sub ratR (B (mid p)) t) with
  | true =>
    have hm : Le t (B (mid p)) := sgnB_t _ hs
    refine ⟨h1, hm, h3, LibGron.le_trans ratR ratPos hle h4, hw2⟩
  | false =>
    have hm : Le (B (mid p)) t := by
      have q := sgnB_f _ hs
      show ratPos.nn (sub ratR t (B (mid p)))
      rw [show sub ratR t (B (mid p)) = ratR.neg (sub ratR (B (mid p)) t) by unfold sub; lib_ring]
      exact q
    have ea : ratR.add (mid p) (ratR.mul p.2 hf) = ratR.add p.1 p.2 := half_add p.1 p.2
    refine ⟨hm, ?_, ?_, ?_, hw2⟩
    · show Le t (B (ratR.add (mid p) (ratR.mul p.2 hf)))
      rw [ea]; exact h2
    · show Le (ratR.neg hf) (ratR.add p.1 (ratR.mul p.2 hf))
      have g : Le p.1 (ratR.add p.1 (ratR.mul p.2 hf)) := by
        show ratPos.nn (sub ratR (ratR.add p.1 (ratR.mul p.2 hf)) p.1)
        rw [show sub ratR (ratR.add p.1 (ratR.mul p.2 hf)) p.1 = ratR.mul p.2 hf by unfold sub; lib_ring]
        exact hw2
      exact LibGron.le_trans ratR ratPos h3 g
    · show Le (ratR.add (mid p) (ratR.mul p.2 hf)) hf
      rw [ea]; exact h4

theorem init_inv (B : Q → Q) (t : Q) (h0 : Le (B (ratR.neg hf)) t) (h1 : Le t (B hf)) :
    Inv B t (ratR.neg hf, ratR.one) := by
  have e : ratR.add (ratR.neg hf) ratR.one = hf := rfl
  unfold Inv
  refine ⟨h0, ?_, LibGron.le_refl ratR ratPos _, ?_, nn_one'⟩
  · show Le t (B (ratR.add (ratR.neg hf) ratR.one)); rw [e]; exact h1
  · show Le (ratR.add (ratR.neg hf) ratR.one) hf; rw [e]; exact LibGron.le_refl ratR ratPos _

/-- **the bisection invariant** -/
theorem bis_inv (B : Q → Q) (t : Q) (h0 : Le (B (ratR.neg hf)) t) (h1 : Le t (B hf)) :
    ∀ k, Inv B t (bis B t k)
  | 0 => init_inv B t h0 h1
  | k + 1 => step_inv B t _ (bis_inv B t h0 h1 k)

end Open.YangMillsC.Bisect

#print axioms Open.YangMillsC.Bisect.sgnB_t
#print axioms Open.YangMillsC.Bisect.sgnB_f
#print axioms Open.YangMillsC.Bisect.bstep_w
#print axioms Open.YangMillsC.Bisect.bis_w
#print axioms Open.YangMillsC.Bisect.half_add
#print axioms Open.YangMillsC.Bisect.step_inv
#print axioms Open.YangMillsC.Bisect.init_inv
#print axioms Open.YangMillsC.Bisect.bis_inv
