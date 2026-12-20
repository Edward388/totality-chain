/-
  lang/EqwDvd — weakening the modulus of a layer congruence, and the compatibility of the embedding roots
  (LGL P2d-0, K7c; towards the reduction maps O_(Q̄_l)/l^(k+r) → O_(Q̄_l)/l^k). A congruence modulo (g, M) is one
  modulo (g, M') whenever M = M' c (eqw_dvd_l: the class difference ι(M) y is ι(M') (ι(c) y)); with
  l^(k+r) = l^k l^r (pow_add') it weakens from l^(k+r) to l^k (eqw_pow_le). Chaining the compatibility
  j m (N + 1) ≡ j m N (mod l^N) of AlgClos.Tower.emb, the embedding root used modulo l^(k+r) agrees with the one
  used modulo l^k (j_compat).
    pow_add', eqw_dvd_l, eqw_pow_le, j_compat
  Lean 4 core plus lang/PushK; proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.PushK
import lib.RingTac
import lib.Semi

namespace EqwDvd

open LibInt (intR)
open Found.Mot60 (mk)
open PolQuotZ (QT qRing qred)
open AdjRootZ (iota)
open LocDich (intZT)
open NumField (ZP)
open AlgClos (Tower)

theorem pow_add' (a k : Nat) : ∀ r, a ^ (k + r) = a ^ k * a ^ r
  | 0 => by
    show a ^ k = a ^ k * 1
    lib_nat
  | r + 1 => by
    show a ^ (k + r) * a = a ^ k * (a ^ r * a)
    rw [pow_add' a k r]
    lib_nat

/-- **a congruence modulo M is one modulo every divisor M' of M.** -/
theorem eqw_dvd_l (g a b : ZP) (M M' c : Nat) (hM : 0 < M) (h : M = M' * c)
    (hw : GalRepW.EqW (g ++ [intR.one]) (Int.ofNat M) a b) : GalRepW.EqW (g ++ [intR.one]) (Int.ofNat M') a b := by
  obtain ⟨y, hy⟩ := EqwClass.eqw_sub g a b M hM hw
  subst h
  apply RootSeqLayer.eqw_of
  apply SeqComp.class_eqw' g _ (Int.ofNat M')
    ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat c)) (qred intR intZT g y))
  rw [RootSeqLayer.qred_sub, hy, show Int.ofNat (M' * c) = intR.mul (Int.ofNat M') (Int.ofNat c) from rfl,
    (iota intR intZT g).mul]
  show (qRing intR intZT g).add _ ((qRing intR intZT g).neg _) = _
  lib_ring

/-- **from l^(k+r) to l^k.** -/
theorem eqw_pow_le (l : Nat) (hl : 0 < l) (g a b : ZP) (k r : Nat)
    (h : GalRepW.EqW (g ++ [intR.one]) (Int.ofNat (l ^ (k + r))) a b) :
    GalRepW.EqW (g ++ [intR.one]) (Int.ofNat (l ^ k)) a b :=
  eqw_dvd_l g a b (l ^ (k + r)) (l ^ k) (l ^ r) (SeqComp.pow_pos' l hl (k + r)) (pow_add' l k r) h

/-- **the embedding roots modulo l^(k+r) and modulo l^k agree modulo l^k.** -/
theorem j_compat (l : Nat) (hl : 0 < l) (T : Tower l) (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one])
    (m k : Nat) : ∀ r, GalRepW.EqW (T.h (m + 1)) (Int.ofNat (l ^ k)) (T.j m (k + r)) (T.j m k)
  | 0 => by
    obtain ⟨g, hg⟩ := hmon (m + 1)
    rw [hg]
    exact PushEq.eqw_refl_l g _ _
  | r + 1 => by
    obtain ⟨g, hg⟩ := hmon (m + 1)
    have h1 := (T.emb m (k + r)).2
    have h2 := j_compat l hl T hmon m k r
    rw [hg] at h1 h2
    rw [hg]
    exact PushTrans.eqw_trans_l g _ _ _ (l ^ k) (SeqComp.pow_pos' l hl k) (eqw_pow_le l hl g _ _ k r h1) h2

end EqwDvd

#print axioms EqwDvd.pow_add'
#print axioms EqwDvd.eqw_dvd_l
#print axioms EqwDvd.eqw_pow_le
#print axioms EqwDvd.j_compat
