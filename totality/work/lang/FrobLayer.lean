/-
  lang/FrobLayer — Frobenius on O_(Q̄_l)/l is additive (LGL P2d-0, K7c). In a layer Z[y]/(g) the class of powZ p n is
  the n-th power of the class of p (qred_powZ), n • 1 is the image of n (nsm_iota), so lang/FrobGen.frob_gen gives
      (A + B)^l ≡ A^l + B^l   modulo (g, l)                                                     (frob_layer)
  for l prime. Carrying respects powers up to congruence (push_pow, from lang/PushRing.push_mul and
  lang/PushOne.push_one), so on O/l (k = 1) the l-th power of a sum is the sum of the l-th powers up to
  AlgClos.EqK (frobK).
    one_mul', push_pow, qred_powZ, nsm_iota, frob_layer, frobK
  Lean 4 core plus lang/PushOne, lang/FrobGen; proofs by hand (lib_ring), no axioms.
-/
import lang.PushOne
import lang.FrobGen
import lib.RingTac

namespace FrobLayer

open LibInt (intR)
open Found.Mot60 (mk)
open PolQuotZ (QT qRing qred)
open AdjRootZ (iota)
open LocDich (intZT)
open NumField (ZP addZ negZ mulZ)
open GalFin (powZ)
open AlgClos (Tower pushTo EltK EqK addK powK)
open AvoidPick (add_comm')
open FTAChain (Dv)

theorem one_mul' : ∀ n : Nat, 1 * n = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (one_mul' n)

/-- **carrying respects powers up to congruence.** -/
theorem push_pow (ℓ : Nat) (hℓ : 0 < ℓ) (T : Tower ℓ) (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one])
    (k m d : Nat) (a : ZP) : ∀ n, GalRepW.EqW (T.h (m + d)) (Int.ofNat (ℓ ^ k)) (pushTo T k m d (powZ a n))
      (powZ (pushTo T k m d a) n)
  | 0 => PushOne.push_one ℓ hℓ T hmon k m d
  | n + 1 => by
    obtain ⟨g, hg⟩ := hmon (m + d)
    have h1 := PushRing.push_mul ℓ hℓ T hmon k m a (powZ a n) d
    have h2 := push_pow ℓ hℓ T hmon k m d a n
    rw [hg] at h1 h2
    show GalRepW.EqW (T.h (m + d)) _ (pushTo T k m d (mulZ a (powZ a n)))
      (mulZ (pushTo T k m d a) (powZ (pushTo T k m d a) n))
    rw [hg]
    exact PushTrans.eqw_trans_l g _ _ _ (ℓ ^ k) (SeqComp.pow_pos' ℓ hℓ k) h1
      (PushK.eqw_mul_l g _ _ _ _ (ℓ ^ k) (SeqComp.pow_pos' ℓ hℓ k) (PushEq.eqw_refl_l g _ _) h2)

/-- the class of powZ p n is the n-th power of the class of p. -/
theorem qred_powZ (g p : ZP) : ∀ n, qred intR intZT g (mk intR intZT (powZ p n))
    = Frobenius.pw (qRing intR intZT g) (qred intR intZT g (mk intR intZT p)) n
  | 0 => rfl
  | n + 1 => by
    show qred intR intZT g (mk intR intZT (mulZ p (powZ p n)))
      = (qRing intR intZT g).mul (Frobenius.pw (qRing intR intZT g) (qred intR intZT g (mk intR intZT p)) n)
        (qred intR intZT g (mk intR intZT p))
    rw [PushRing.qred_mulZ, qred_powZ g p n]
    exact (qRing intR intZT g).mul_comm _ _

/-- n • 1 in the layer is the image of n. -/
theorem nsm_iota (g : ZP) : ∀ p : Nat,
    Frobenius.nsm (qRing intR intZT g) p (qRing intR intZT g).one = (iota intR intZT g).f (Int.ofNat p)
  | 0 => (iota intR intZT g).zero.symm
  | p + 1 => by
    show (qRing intR intZT g).add (Frobenius.nsm (qRing intR intZT g) p (qRing intR intZT g).one)
      (qRing intR intZT g).one = (iota intR intZT g).f (Int.ofNat (p + 1))
    rw [nsm_iota g p, show Int.ofNat (p + 1) = intR.add (Int.ofNat p) intR.one from rfl,
      (iota intR intZT g).add, (iota intR intZT g).one]

/-- **(A + B)^l ≡ A^l + B^l modulo (g, l), l = j + 2 prime.** -/
theorem frob_layer (j : Nat) (hpr : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (g A B : ZP) :
    GalRepW.EqW (g ++ [intR.one]) (Int.ofNat (j + 1 + 1)) (powZ (addZ A B) (j + 1 + 1))
      (addZ (powZ A (j + 1 + 1)) (powZ B (j + 1 + 1))) := by
  obtain ⟨E, hE⟩ := FrobGen.frob_gen (qRing intR intZT g) j hpr
    (qred intR intZT g (mk intR intZT A)) (qred intR intZT g (mk intR intZT B))
  apply RootSeqLayer.eqw_of
  apply SeqComp.class_eqw' g _ (Int.ofNat (j + 1 + 1)) E
  rw [RootSeqLayer.qred_sub, PushRing.qred_addZ, qred_powZ, qred_powZ, qred_powZ, PushRing.qred_addZ, hE,
    Frobenius.nsm_eq_mul, nsm_iota]
  show (qRing intR intZT g).add _ ((qRing intR intZT g).neg _) = _
  lib_ring

/-- **on O/l the l-th power of a sum is the sum of the l-th powers, up to EqK.** -/
theorem frobK (j : Nat) (hpr : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (T : Tower (j + 1 + 1))
    (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one]) (x y : EltK T 1) :
    EqK T 1 (powK T 1 (addK T 1 x y) (j + 1 + 1)) (addK T 1 (powK T 1 x (j + 1 + 1)) (powK T 1 y (j + 1 + 1))) := by
  obtain ⟨g, hg⟩ := hmon (x.lev + y.lev)
  have hl : 0 < j + 1 + 1 := Nat.succ_pos _
  have hpos := SeqComp.pow_pos' (j + 1 + 1) hl 1
  have P1 := push_pow (j + 1 + 1) hl T hmon 1 x.lev y.lev x.a (j + 1 + 1)
  have P2 := push_pow (j + 1 + 1) hl T hmon 1 y.lev x.lev y.a (j + 1 + 1)
  rw [add_comm' y.lev x.lev, hg] at P2
  rw [hg] at P1
  have F : GalRepW.EqW (g ++ [intR.one]) (Int.ofNat ((j + 1 + 1) ^ 1))
      (powZ (addZ (pushTo T 1 x.lev y.lev x.a) (pushTo T 1 y.lev x.lev y.a)) (j + 1 + 1))
      (addZ (powZ (pushTo T 1 x.lev y.lev x.a) (j + 1 + 1)) (powZ (pushTo T 1 y.lev x.lev y.a) (j + 1 + 1))) := by
    rw [show (j + 1 + 1) ^ 1 = j + 1 + 1 from one_mul' (j + 1 + 1)]
    exact frob_layer j hpr g _ _
  refine Exists.intro 0 (Exists.intro 0 ⟨rfl, ?_⟩)
  show GalRepW.EqW (T.h (x.lev + y.lev)) (Int.ofNat ((j + 1 + 1) ^ 1))
    (powZ (addZ (pushTo T 1 x.lev y.lev x.a) (pushTo T 1 y.lev x.lev y.a)) (j + 1 + 1))
    (addZ (pushTo T 1 x.lev y.lev (powZ x.a (j + 1 + 1))) (pushTo T 1 y.lev x.lev (powZ y.a (j + 1 + 1))))
  rw [hg]
  exact PushTrans.eqw_trans_l g _ _ _ ((j + 1 + 1) ^ 1) hpos F
    (PushEq.eqw_symm_l g _ _ ((j + 1 + 1) ^ 1) hpos (PushK.eqw_add_l g _ _ _ _ ((j + 1 + 1) ^ 1) hpos P1 P2))

end FrobLayer

#print axioms FrobLayer.one_mul'
#print axioms FrobLayer.push_pow
#print axioms FrobLayer.qred_powZ
#print axioms FrobLayer.nsm_iota
#print axioms FrobLayer.frob_layer
#print axioms FrobLayer.frobK
