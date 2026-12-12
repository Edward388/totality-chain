/-
  lib/PtBezout.lean — T46 shared library: the Euclidean algorithm in the polynomial ring Pt K of
  lib/PolyCRing over a constructive field (decidable equality and an inverse inv with x ≠ 0 ⇒ x inv x = 1):
    PDvd a b             a divides b in Pt K
    pdvd_refl, pdvd_zero, pdvd_add, pdvd_mul_left       divisibility rules
    bezout_fuel          length g ≤ n  ⇒  ∃ u v d, u f + v g = d, d | f, d | g
    bezout               the same for all f, g
    common_dvd           e | f, e | g, u f + v g = d  ⇒  e | d
  Each step divides by g, whose top coefficient is nonzero and hence a unit (lib/PtDivUnit).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PtInterpUnique

namespace LibPtBezout
open DetChain LibRing LibPoly LibSylvRes LibResCoprime LibPolyNorm LibPolyCRing LibPtDeg LibPtDivMonic
  LibPtSmallLen LibPtDivUnit

variable {R : Type} [DecidableEq R] (K : CRing R)

/-- a divides b. -/
def PDvd (a b : Pt K) : Prop := ∃ c : Pt K, b = (polyR K).mul a c

theorem pdvd_refl (a : Pt K) : PDvd K a a := ⟨(polyR K).one, by lib_ring⟩

theorem pdvd_zero (a : Pt K) : PDvd K a (polyR K).zero := ⟨(polyR K).zero, by lib_ring⟩

theorem pdvd_add (a b c : Pt K) (hb : PDvd K a b) (hc : PDvd K a c) : PDvd K a ((polyR K).add b c) := by
  cases hb with
  | intro x hx =>
    cases hc with
    | intro y hy => exact ⟨(polyR K).add x y, by rw [hx, hy]; lib_ring⟩

theorem pdvd_mul_left (a b m : Pt K) (hb : PDvd K a b) : PDvd K a ((polyR K).mul m b) := by
  cases hb with
  | intro x hx => exact ⟨(polyR K).mul m x, by rw [hx]; lib_ring⟩

/-- **Bézout identity, by induction on a bound for the length of g.** -/
theorem bezout_fuel (inv : R → R) (hinv : ∀ x, x ≠ K.zero → K.mul x (inv x) = K.one) :
    ∀ (n : Nat) (f g : Pt K), g.1.length ≤ n → ∃ u v d : Pt K,
      (polyR K).add ((polyR K).mul u f) ((polyR K).mul v g) = d ∧ PDvd K d f ∧ PDvd K d g
  | 0, f, g, hn => by
    have g0 : g = (polyR K).zero := by
      cases hg : g.1 with
      | nil => exact Subtype.ext hg
      | cons c t => rw [hg] at hn; exact absurd hn (Nat.not_succ_le_zero _)
    exact ⟨(polyR K).one, (polyR K).zero, f, by lib_ring, pdvd_refl K f, by rw [g0]; exact pdvd_zero K f⟩
  | n + 1, f, g, hn => by
    cases hg : g.1 with
    | nil =>
      have g0 : g = (polyR K).zero := Subtype.ext hg
      exact ⟨(polyR K).one, (polyR K).zero, f, by lib_ring, pdvd_refl K f, by rw [g0]; exact pdvd_zero K f⟩
    | cons c t =>
      have hl : g.1.length = t.length + 1 := by rw [hg]; rfl
      have hn' : t.length + 1 ≤ n + 1 := by rw [← hl]; exact hn
      have hk : t.length ≤ n := Nat.le_of_succ_le_succ hn'
      have htop := top_of_trim K g.1 t.length g.2 hl
      cases div_unit K g t.length _ (inv (cf K g.1 t.length)) (hinv _ htop) rfl
          (fun j hj => cf_ge K g.1 j (by rw [hl]; exact hj)) f with
      | intro q hq =>
        cases hq with
        | intro r hr =>
          have hrl : r.1.length ≤ n := Nat.le_trans (len_of_small K _ r hr.2) hk
          cases bezout_fuel inv hinv n g r hrl with
          | intro u' h1 =>
            cases h1 with
            | intro v' h2 =>
              cases h2 with
              | intro d h3 =>
                refine ⟨v', (polyR K).add u' ((polyR K).neg ((polyR K).mul v' q)), d, ?_, ?_, h3.2.1⟩
                · rw [← h3.1, hr.1]; lib_ring
                · rw [hr.1]
                  exact pdvd_add K d _ _ (pdvd_mul_left K d g q h3.2.1) h3.2.2

/-- **Bézout identity in K[x].** -/
theorem bezout (inv : R → R) (hinv : ∀ x, x ≠ K.zero → K.mul x (inv x) = K.one) (f g : Pt K) :
    ∃ u v d : Pt K, (polyR K).add ((polyR K).mul u f) ((polyR K).mul v g) = d ∧ PDvd K d f ∧ PDvd K d g :=
  bezout_fuel K inv hinv g.1.length f g (Nat.le_refl _)

/-- Every common divisor divides the Bézout combination. -/
theorem common_dvd (e f g u v d : Pt K) (hf : PDvd K e f) (hg : PDvd K e g)
    (hd : (polyR K).add ((polyR K).mul u f) ((polyR K).mul v g) = d) : PDvd K e d := by
  rw [← hd]; exact pdvd_add K e _ _ (pdvd_mul_left K e f u hf) (pdvd_mul_left K e g v hg)

end LibPtBezout

#print axioms LibPtBezout.pdvd_refl
#print axioms LibPtBezout.pdvd_zero
#print axioms LibPtBezout.pdvd_add
#print axioms LibPtBezout.pdvd_mul_left
#print axioms LibPtBezout.bezout_fuel
#print axioms LibPtBezout.bezout
#print axioms LibPtBezout.common_dvd
