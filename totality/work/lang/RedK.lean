/-
  lang/RedK — the reduction map O_(Q̄_l)/l^(k+r) → O_(Q̄_l)/l^k (LGL P2d-0, K7c; the transition maps of the inverse
  system whose limit is O_(C_l), and of the tilt). An element keeps its level and representative (red); equal
  elements stay equal (red_eqK: weaken l^(k+r) to l^k with lang/EqwDvd, then replace carrying modulo l^(k+r) by
  carrying modulo l^k with lang/PushKCompat), and red respects sums and products up to EqK (red_add, red_mul).
    red, lev_comm, red_eqK, red_add, red_mul
  Lean 4 core plus lang/PushKCompat; proofs by hand (lib_nat), no axioms.
-/
import lang.PushKCompat
import lib.Semi

namespace RedK

open LibInt (intR)
open NumField (ZP addZ mulZ)
open AlgClos (Tower pushTo EltK EqK addK mulK)

/-- the reduction O/l^(k+r) → O/l^k. -/
def red {l : Nat} (T : Tower l) (k r : Nat) (x : EltK T (k + r)) : EltK T k := ⟨x.lev, x.a⟩

theorem lev_comm (a b : Nat) : b + a = a + b := by lib_nat

/-- **reduction respects equality.** -/
theorem red_eqK (l : Nat) (hl : 0 < l) (T : Tower l) (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one])
    (k r : Nat) (x y : EltK T (k + r)) (h : EqK T (k + r) x y) : EqK T k (red T k r x) (red T k r y) := by
  obtain ⟨d, e, hle, hw⟩ := h
  refine ⟨d, e, hle, ?_⟩
  obtain ⟨g, hg⟩ := hmon (x.lev + d)
  have hpos := SeqComp.pow_pos' l hl k
  have c1 := PushKCompat.push_k_compat l hl T hmon k r x.lev x.a d
  have c2 := PushKCompat.push_k_compat l hl T hmon k r y.lev y.a e
  rw [← hle] at c2
  rw [hg] at hw c1 c2
  show GalRepW.EqW (T.h (x.lev + d)) _ (pushTo T k x.lev d x.a) (pushTo T k y.lev e y.a)
  rw [hg]
  exact PushTrans.eqw_trans_l g _ _ _ (l ^ k) hpos (PushEq.eqw_symm_l g _ _ (l ^ k) hpos c1)
    (PushTrans.eqw_trans_l g _ _ _ (l ^ k) hpos (EqwDvd.eqw_pow_le l hl g _ _ k r hw) c2)

/-- **reduction respects sums.** -/
theorem red_add (l : Nat) (hl : 0 < l) (T : Tower l) (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one])
    (k r : Nat) (x y : EltK T (k + r)) :
    EqK T k (red T k r (addK T (k + r) x y)) (addK T k (red T k r x) (red T k r y)) := by
  refine ⟨0, 0, rfl, ?_⟩
  obtain ⟨g, hg⟩ := hmon (x.lev + y.lev)
  have hpos := SeqComp.pow_pos' l hl k
  have c1 := PushKCompat.push_k_compat l hl T hmon k r x.lev x.a y.lev
  have c2 := PushKCompat.push_k_compat l hl T hmon k r y.lev y.a x.lev
  rw [lev_comm x.lev y.lev] at c2
  rw [hg] at c1 c2
  show GalRepW.EqW (T.h (x.lev + y.lev)) _
    (addZ (pushTo T (k + r) x.lev y.lev x.a) (pushTo T (k + r) y.lev x.lev y.a))
    (addZ (pushTo T k x.lev y.lev x.a) (pushTo T k y.lev x.lev y.a))
  rw [hg]
  exact PushK.eqw_add_l g _ _ _ _ (l ^ k) hpos c1 c2

/-- **reduction respects products.** -/
theorem red_mul (l : Nat) (hl : 0 < l) (T : Tower l) (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one])
    (k r : Nat) (x y : EltK T (k + r)) :
    EqK T k (red T k r (mulK T (k + r) x y)) (mulK T k (red T k r x) (red T k r y)) := by
  refine ⟨0, 0, rfl, ?_⟩
  obtain ⟨g, hg⟩ := hmon (x.lev + y.lev)
  have hpos := SeqComp.pow_pos' l hl k
  have c1 := PushKCompat.push_k_compat l hl T hmon k r x.lev x.a y.lev
  have c2 := PushKCompat.push_k_compat l hl T hmon k r y.lev y.a x.lev
  rw [lev_comm x.lev y.lev] at c2
  rw [hg] at c1 c2
  show GalRepW.EqW (T.h (x.lev + y.lev)) _
    (mulZ (pushTo T (k + r) x.lev y.lev x.a) (pushTo T (k + r) y.lev x.lev y.a))
    (mulZ (pushTo T k x.lev y.lev x.a) (pushTo T k y.lev x.lev y.a))
  rw [hg]
  exact PushK.eqw_mul_l g _ _ _ _ (l ^ k) hpos c1 c2

end RedK

#print axioms RedK.red
#print axioms RedK.lev_comm
#print axioms RedK.red_eqK
#print axioms RedK.red_add
#print axioms RedK.red_mul
