/-
  lang/FrobMul — powers on O_(Q̄_l)/l^k are multiplicative (LGL P2d-0, K7c). In a layer the class of
  powZ (mulZ A B) n is (a b)^n = a^n b^n (lang/FrobLayer.qred_powZ, Frobenius.pw_mul), and carrying respects powers
  (lang/FrobLayer.push_pow), so (x y)^n = x^n y^n up to AlgClos.EqK (powK_mul); also 1^n = 1 (pw_one, one_pow).
  With lang/FrobLayer.frobK, x ↦ x^l is a ring endomorphism of O/l up to EqK.
    pw_one, powK_mul, one_pow
  Lean 4 core plus lang/FrobLayer; proofs by hand (lib_ring), no axioms.
-/
import lang.FrobLayer
import lib.RingTac

namespace FrobMul

open LibInt (intR)
open Found.Mot60 (mk)
open PolQuotZ (QT qRing qred)
open LocDich (intZT)
open NumField (ZP addZ mulZ)
open GalFin (powZ)
open AlgClos (Tower pushTo EltK EqK mulK powK)
open AvoidPick (add_comm')
open PushOne (oneK)

theorem pw_one {R : Type} (K : DetChain.CRing R) : ∀ n : Nat, Frobenius.pw K K.one n = K.one
  | 0 => rfl
  | n + 1 => by
    show K.mul (Frobenius.pw K K.one n) K.one = K.one
    rw [pw_one K n]
    lib_ring

/-- **(x y)^n = x^n y^n up to EqK.** -/
theorem powK_mul (l : Nat) (hl : 0 < l) (T : Tower l) (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one])
    (k : Nat) (x y : EltK T k) (n : Nat) :
    EqK T k (powK T k (mulK T k x y) n) (mulK T k (powK T k x n) (powK T k y n)) := by
  obtain ⟨g, hg⟩ := hmon (x.lev + y.lev)
  have hpos := SeqComp.pow_pos' l hl k
  have P1 := FrobLayer.push_pow l hl T hmon k x.lev y.lev x.a n
  have P2 := FrobLayer.push_pow l hl T hmon k y.lev x.lev y.a n
  rw [add_comm' y.lev x.lev, hg] at P2
  rw [hg] at P1
  have S : GalRepW.EqW (g ++ [intR.one]) (Int.ofNat (l ^ k))
      (powZ (mulZ (pushTo T k x.lev y.lev x.a) (pushTo T k y.lev x.lev y.a)) n)
      (mulZ (powZ (pushTo T k x.lev y.lev x.a) n) (powZ (pushTo T k y.lev x.lev y.a) n)) := by
    apply PushRing.eqw_of_class
    rw [FrobLayer.qred_powZ, PushRing.qred_mulZ, PushRing.qred_mulZ, FrobLayer.qred_powZ, FrobLayer.qred_powZ]
    exact Frobenius.pw_mul (qRing intR intZT g) _ _ n
  refine Exists.intro 0 (Exists.intro 0 ⟨rfl, ?_⟩)
  show GalRepW.EqW (T.h (x.lev + y.lev)) (Int.ofNat (l ^ k))
    (powZ (mulZ (pushTo T k x.lev y.lev x.a) (pushTo T k y.lev x.lev y.a)) n)
    (mulZ (pushTo T k x.lev y.lev (powZ x.a n)) (pushTo T k y.lev x.lev (powZ y.a n)))
  rw [hg]
  exact PushTrans.eqw_trans_l g _ _ _ (l ^ k) hpos S
    (PushEq.eqw_symm_l g _ _ (l ^ k) hpos (PushK.eqw_mul_l g _ _ _ _ (l ^ k) hpos P1 P2))

/-- **1^n = 1 up to EqK.** -/
theorem one_pow (l : Nat) (T : Tower l) (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one])
    (k : Nat) (n : Nat) : EqK T k (powK T k (oneK T k) n) (oneK T k) := by
  obtain ⟨g, hg⟩ := hmon 0
  refine Exists.intro 0 (Exists.intro 0 ⟨rfl, ?_⟩)
  show GalRepW.EqW (T.h 0) (Int.ofNat (l ^ k)) (powZ [intR.one] n) [intR.one]
  rw [hg]
  apply PushRing.eqw_of_class
  rw [FrobLayer.qred_powZ]
  show Frobenius.pw (qRing intR intZT g) (qRing intR intZT g).one n = (qRing intR intZT g).one
  exact pw_one (qRing intR intZT g) n

end FrobMul

#print axioms FrobMul.pw_one
#print axioms FrobMul.powK_mul
#print axioms FrobMul.one_pow
