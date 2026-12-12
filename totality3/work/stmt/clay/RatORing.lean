/-
  stmt/clay/RatORing — T45C toolkit: the rationals as an ordered ring in the sense of YMChain.ORing (ratO), with
  le a b := ratPos.nn (b − a), the order of ym/YMOpen.qle; from nn_add, nn_mul, rat_total, rat_antisymm and rat_noZD.
  So the ordered-ring results of the T45 chain (e.g. ym/GaussPos.gauss_pos) apply to Q.  Lean 4 core only, no axioms.
-/
import YMChain
import lib.RatField
import lib.Gronwall

namespace Open.YangMillsC.RatORing

open LibRat LibRing DetChain

theorem sub_eq (a b : Q) : sub ratR b a = ratR.add b (ratR.neg a) := rfl

theorem nn_of_eq {x y : Q} (e : x = y) (h : ratPos.nn x) : ratPos.nn y := e ▸ h

theorem zero_of_both {x : Q} (h1 : ratPos.nn x) (h2 : ratPos.nn (sub ratR ratR.zero x)) : x = ratR.zero :=
  rat_antisymm x h1 (nn_of_eq (by unfold sub; lib_ring) h2)

/-- **the order of Q as a YMChain.ORing** -/
def ratO : YMChain.ORing ratR where
  le a b := ratPos.nn (sub ratR b a)
  le_refl a := nn_of_eq (by unfold sub; lib_ring) ratPos.nn_zero
  le_trans a b c h1 h2 := nn_of_eq (by unfold sub; lib_ring) (ratPos.nn_add _ _ h2 h1)
  le_antisymm a b h1 h2 := by
    have z : sub ratR b a = ratR.zero := zero_of_both h1 (nn_of_eq (by unfold sub; lib_ring) h2)
    calc a = ratR.add a (sub ratR b a) := by rw [z]; lib_ring
      _ = b := by unfold sub; lib_ring
  le_total a b := by
    rcases rat_total (sub ratR b a) with h | h
    · exact Or.inl h
    · exact Or.inr (nn_of_eq (by unfold sub; lib_ring) h)
  add_le_add a b c d h1 h2 := nn_of_eq (by unfold sub; lib_ring) (ratPos.nn_add _ _ h1 h2)
  mul_nonneg a b h1 h2 := by
    have h1' : ratPos.nn a := nn_of_eq (by unfold sub; lib_ring) h1
    have h2' : ratPos.nn b := nn_of_eq (by unfold sub; lib_ring) h2
    exact nn_of_eq (by unfold sub; lib_ring) (ratPos.nn_mul _ _ h1' h2')
  mul_le_mul_right a b c h1 h2 := by
    have h2' : ratPos.nn c := nn_of_eq (by unfold sub; lib_ring) h2
    exact nn_of_eq (by unfold sub; lib_ring) (ratPos.nn_mul _ _ h1 h2')
  pos_cancel a b c h0 hc h := by
    have hc' : ratPos.nn c := nn_of_eq (by unfold sub; lib_ring) h0
    rcases rat_total (sub ratR b a) with h' | h'
    · exact h'
    · have m1 : ratPos.nn (ratR.mul (ratR.neg (sub ratR b a)) c) := ratPos.nn_mul _ _ h' hc'
      have m2 : ratPos.nn (ratR.mul (sub ratR b a) c) := nn_of_eq (by unfold sub; lib_ring) h
      have z : ratR.mul (sub ratR b a) c = ratR.zero :=
        zero_of_both m2 (nn_of_eq (by unfold sub; lib_ring) m1)
      rcases rat_noZD _ _ z with e | e
      · rw [e]; exact ratPos.nn_zero
      · exact absurd e hc
  pos_mul_eq_zero a b h0 ha h := by
    rcases rat_noZD _ _ h with e | e
    · exact absurd e ha
    · exact e

theorem le_iff (a b : Q) : ratO.le a b = ratPos.nn (sub ratR b a) := rfl

theorem one_nn : ratO.le ratR.zero ratR.one := nn_of_eq (by unfold sub; lib_ring) (⟨1, rfl⟩ : ratPos.nn ratR.one)

end Open.YangMillsC.RatORing

#print axioms Open.YangMillsC.RatORing.sub_eq
#print axioms Open.YangMillsC.RatORing.nn_of_eq
#print axioms Open.YangMillsC.RatORing.zero_of_both
#print axioms Open.YangMillsC.RatORing.ratO
#print axioms Open.YangMillsC.RatORing.le_iff
#print axioms Open.YangMillsC.RatORing.one_nn
