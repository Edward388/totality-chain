/-
  lang/GenCubicInst — T43, cycle 188: 𝔽_{q³} = F[∛c] as a finite field of the interface, for every F of the interface with
  |F| = q = 2j + 3, given the Frobenius data of GenCubic (q ≡ 1 mod 3, c a non-cube).

    compG, cardG     the q³ triples, listed once each
    ivG, fermatG     inverses (GenCubicField.inverse3), Fermat by FiniteField.unit_pow
    ffG              the FF structure (MkFF)
  Next: discharge the Frobenius data from GenCubic.frob3G at the levels of TowerPow.tower2 (fields of order p^(3·2^L)).

  Lean 4 core only, proofs by hand (lib_nat, lib_int), no axioms.
-/
import lang.GenCubicField
import lang.CubicInst

namespace GenCubicInst

open FTAChain YMChain FiniteRecChain Frobenius

variable {R : Type} [DecidableEq R] (F : FinField.FF R) (c : R) (j : Nat) (w : R)

theorem compG : Complete LibInt.intR (CubicInst.prodL (CubicInst.prodL F.els F.els) F.els) :=
  CubicInst.comp_prodL F.els (CubicInst.prodL F.els F.els) F.comp (CubicInst.comp_prodL F.els F.els F.comp F.comp)

theorem cardG (hj : F.h = j + 1) : sumK LibInt.intR (fun _ => (1 : Int)) (CubicInst.prodL (CubicInst.prodL F.els F.els) F.els) = Int.ofNat (2 * ((4 * j * j * j + 18 * j * j + 27 * j + 12) + 1) + 1) := by
  have h1 : sumK LibInt.intR (fun _ => (1 : Int)) F.els = Int.ofNat (2 * j + 1 + 1 + 1) := by
    rw [F.card, hj]; exact congrArg Int.ofNat (by lib_nat)
  rw [CubicInst.card_prodL F.els (CubicInst.prodL F.els F.els) _ _ h1 (CubicInst.card_prodL F.els F.els _ _ h1 h1), ← CubicInst.cube_form j]
  rfl

def ivG (x : R × R × R) : R × R × R :=
  (GenCubic.R3 F.K c).mul ((GenCubic.R3 F.K c).mul (pw (GenCubic.R3 F.K c) x (2 * j + 1 + 1 + 1)) (pw (GenCubic.R3 F.K c) x ((2 * j + 1 + 1 + 1) * (2 * j + 1 + 1 + 1)))) (F.iv (GenCubicField.Nm F c (2 * j + 1 + 1 + 1) x).1, F.K.zero, F.K.zero)

theorem one_ne_zero3 : (GenCubic.R3 F.K c).one ≠ (GenCubic.R3 F.K c).zero := fun e => by
  have h1 : F.K.one = F.K.zero := congrArg Prod.fst e
  apply F.ne_pm
  rw [h1]
  exact (DetChain.neg_unique F.K _ _ (F.K.zero_add _)).symm

theorem fermatG (hj : F.h = j + 1) (hfrob : ∀ x : R × R × R, Frobenius.pw (GenCubic.R3 F.K c) x (2 * j + 1 + 1 + 1) = (x.1, F.K.mul w x.2.1, F.K.mul (F.K.mul w w) x.2.2)) (hw3 : F.K.mul w (F.K.mul w w) = F.K.one) (Rq : Nat) (hR : (2 * j + 1 + 1 + 1) * (2 * j + 1 + 1 + 1) * (2 * j + 1 + 1 + 1) = (1 + (2 * j + 1 + 1 + 1) + (2 * j + 1 + 1 + 1) * (2 * j + 1 + 1 + 1)) + Rq) (hω : w ≠ F.K.one) (x : R × R × R) (hx : x ≠ (GenCubic.R3 F.K c).zero) : pw (GenCubic.R3 F.K c) x (2 * ((4 * j * j * j + 18 * j * j + 27 * j + 12) + 1)) = (GenCubic.R3 F.K c).one := by
  have hc : ∀ z, FinList.cnt z (CubicInst.prodL (CubicInst.prodL F.els F.els) F.els) = 1 := fun z => Int.ofNat.inj ((FinList.cnt_int z _).symm.trans (compG F z))
  have hl := FinList.len_nzL (GenCubic.R3 F.K c).zero (CubicInst.prodL (CubicInst.prodL F.els F.els) F.els)
  have hlen : ((CubicInst.prodL (CubicInst.prodL F.els F.els) F.els)).length = 2 * ((4 * j * j * j + 18 * j * j + 27 * j + 12) + 1) + 1 := Int.ofNat.inj ((FinList.len_int _).symm.trans (cardG F j hj))
  rw [hc, hlen] at hl
  rw [← Nat.succ.inj hl]
  apply FiniteField.unit_pow (GenCubic.R3 F.K c) (GenCubicField.nozd3 F c (2 * j + 1 + 1 + 1) w hfrob hw3 Rq hR hω) (ivG F c j)
    (fun y hy => by unfold ivG; rw [(GenCubic.R3 F.K c).mul_comm]; exact GenCubicField.inverse3 F c (2 * j + 1 + 1 + 1) w hfrob hw3 Rq hR hω y hy)
  · intro z
    rw [QuadExt.cnt_eq, QuadExt.cnt_nzL]
    by_cases e : z = (GenCubic.R3 F.K c).zero
    · rw [ite_pos' _ _ e, ite_pos' _ _ e]
    · rw [ite_neg' _ _ e, ite_neg' _ _ e, hc]
  · intro z hz e
    rw [QuadExt.cnt_eq, QuadExt.cnt_nzL, ite_pos' _ _ e] at hz
    exact Nat.lt_irrefl 0 hz
  · exact one_ne_zero3 F c
  · exact hx

/-- **F[∛c] as a finite field of the interface, |F[∛c]| = |F|³.** -/
def ffG (hj : F.h = j + 1) (hfrob : ∀ x : R × R × R, Frobenius.pw (GenCubic.R3 F.K c) x (2 * j + 1 + 1 + 1) = (x.1, F.K.mul w x.2.1, F.K.mul (F.K.mul w w) x.2.2)) (hw3 : F.K.mul w (F.K.mul w w) = F.K.one) (Rq : Nat) (hR : (2 * j + 1 + 1 + 1) * (2 * j + 1 + 1 + 1) * (2 * j + 1 + 1 + 1) = (1 + (2 * j + 1 + 1 + 1) + (2 * j + 1 + 1 + 1) * (2 * j + 1 + 1 + 1)) + Rq) (hω : w ≠ F.K.one) : FinField.FF (R × R × R) :=
  MkFF.mkFF (GenCubic.R3 F.K c) (GenCubicField.nozd3 F c (2 * j + 1 + 1 + 1) w hfrob hw3 Rq hR hω) (CubicInst.prodL (CubicInst.prodL F.els F.els) F.els) (compG F) (4 * j * j * j + 18 * j * j + 27 * j + 12) (cardG F j hj)
    (fun e => F.ne_pm (congrArg Prod.fst e)) (fermatG F c j w hj hfrob hw3 Rq hR hω)

theorem ffG_h (hj : F.h = j + 1) (hfrob : ∀ x : R × R × R, Frobenius.pw (GenCubic.R3 F.K c) x (2 * j + 1 + 1 + 1) = (x.1, F.K.mul w x.2.1, F.K.mul (F.K.mul w w) x.2.2)) (hw3 : F.K.mul w (F.K.mul w w) = F.K.one) (Rq : Nat) (hR : (2 * j + 1 + 1 + 1) * (2 * j + 1 + 1 + 1) * (2 * j + 1 + 1 + 1) = (1 + (2 * j + 1 + 1 + 1) + (2 * j + 1 + 1 + 1) * (2 * j + 1 + 1 + 1)) + Rq) (hω : w ≠ F.K.one) : (ffG F c j w hj hfrob hw3 Rq hR hω).h = (4 * j * j * j + 18 * j * j + 27 * j + 12) + 1 := rfl

end GenCubicInst

#print axioms GenCubicInst.compG
#print axioms GenCubicInst.cardG
#print axioms GenCubicInst.ivG
#print axioms GenCubicInst.one_ne_zero3
#print axioms GenCubicInst.fermatG
#print axioms GenCubicInst.ffG
#print axioms GenCubicInst.ffG_h
