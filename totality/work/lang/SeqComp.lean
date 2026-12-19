/-
  lang/SeqComp — root sequences compose between layers (LGL P2d-0, K7c, toward Tower.emb and Tower.closed: a root
  of P in K_1 = ℚ_ℓ[y]/(G1) and an embedding K_1 → K_2 give a root of P in K_2). In any commutative ring, with
  evaluation through a ring map φ : ℤ → K:
      (hcomp e s 1)(x) = e(s(x))                                                                  (evR_hcomp)
      EqW h m a b  ⇒  a(x) = b(x) + h(x) U(x) + φ(m) E(x)                                         (ev_eqw)
  In the layer R2 = ℤ[y]/(G2), G2 = g2 ++ [1], if r is a root sequence of P in ℤ_ℓ[y]/(G1) and s a root sequence
  of G1 in R2 (AlgClos.RootSeq), then N ↦ r_N(s_N) is a root sequence of P in R2                (rootseq_comp):
  P(r_N(σ)) = (P∘r_N)(σ) ≡ G1(σ) U(σ) ≡ 0 and r_(N+1)(σ′) − r_N(σ) = (r_(N+1) − r_N)(σ′) + (r_N(σ′) − r_N(σ)),
  both multiples of ι(ℓ^N) (lang/EqwClass.eqw_class, eqw_sub, lang/ConjSeq.ev_cong).
    evR_negZ, evR_powZ, evR_hcompAux, evR_hcomp, ev_eqw, pow_pos', class_eqw', rootseq_comp
  Lean 4 core plus lang/EqwClass, lang/ConjSeq, lang/CompRoot; proofs by hand (lib_ring), no axioms.
-/
import lang.EqwClass
import lang.ConjSeq
import lang.CompRoot
import lib.RingTac

namespace SeqComp

open DetChain LibRing
open LibInt (intR)
open LibPoly (ev)
open Found.Mot55 (RHom)
open Found.Mot60 (PolT mk)
open PolQuotZ (QT qRing qred)
open AdjRootZ (iota)
open LocDich (intZT)
open NumField (ZP cf addZ negZ mulZ scZ)
open GalFin (powZ hcompAux hcomp)
open DetPEval (evR evR_addZ evR_scZ evR_mulZ evR_cf)

section
variable {R : Type} (K : CRing R) (φ : RHom intR K)

theorem evR_negZ (x : R) : ∀ p : ZP, evR K φ x (negZ p) = K.neg (evR K φ x p)
  | [] => by
    show K.zero = K.neg K.zero
    lib_ring
  | a :: p => by
    show K.add (φ.f (intR.neg a)) (K.mul x (evR K φ x (negZ p))) = K.neg (K.add (φ.f a) (K.mul x (evR K φ x p)))
    rw [evR_negZ x p, φ.neg a]
    lib_ring

theorem evR_powZ (x : R) (s : ZP) : ∀ i, evR K φ x (powZ s i) = pw K (evR K φ x s) i
  | 0 => by
    show K.add (φ.f intR.one) (K.mul x K.zero) = K.one
    rw [φ.one]
    lib_ring
  | i + 1 => by
    show evR K φ x (mulZ s (powZ s i)) = K.mul (pw K (evR K φ x s) i) (evR K φ x s)
    rw [evR_mulZ, evR_powZ x s i]
    lib_ring

theorem evR_hcompAux (x : R) (s : ZP) : ∀ (e : ZP) (i : Nat),
    evR K φ x (hcompAux s 1 e i) = K.mul (pw K (evR K φ x s) i) (evR K φ (evR K φ x s) e)
  | [], i => by
    show K.zero = K.mul _ K.zero
    lib_ring
  | c :: e, i => by
    show evR K φ x (addZ (scZ (c * 1 ^ e.length) (powZ s i)) (hcompAux s 1 e (i + 1)))
      = K.mul (pw K (evR K φ x s) i) (K.add (φ.f c) (K.mul (evR K φ x s) (evR K φ (evR K φ x s) e)))
    rw [evR_addZ, evR_scZ, evR_powZ K φ x s i, evR_hcompAux x s e (i + 1), HcompEv.one_pow', HcompEv.pw_succ']
    show K.add (K.mul (φ.f (intR.mul c intR.one)) _) _ = _
    rw [φ.mul, φ.one]
    lib_ring

/-- **(e ∘ s)(x) = e(s(x)).** -/
theorem evR_hcomp (x : R) (e s : ZP) : evR K φ x (hcomp e s 1) = evR K φ (evR K φ x s) e := by
  show evR K φ x (hcompAux s 1 e 0) = _
  rw [evR_hcompAux]
  show K.mul K.one _ = _
  lib_ring

/-- **a congruence modulo (h, m) evaluated at any point.** -/
theorem ev_eqw (x : R) (h a b : ZP) (m : Int) (H : GalRepW.EqW h m a b) :
    Exists fun U : ZP => Exists fun E : ZP =>
      evR K φ x a = K.add (evR K φ x b) (K.add (K.mul (evR K φ x h) (evR K φ x U)) (K.mul (φ.f m) (evR K φ x E))) := by
  obtain ⟨u, hu⟩ := H
  obtain ⟨E, hE⟩ := CompRoot.split m (mulZ h u) (addZ a (negZ b)) (CharPolyMod.pm_symm m _ _ hu)
  refine ⟨u, E, ?_⟩
  have e1 : K.add (evR K φ x a) (K.neg (evR K φ x b))
      = K.add (K.mul (evR K φ x h) (evR K φ x u)) (K.mul (φ.f m) (evR K φ x E)) := by
    rw [← evR_negZ, ← evR_addZ,
      evR_cf K φ x (addZ a (negZ b)) (addZ (mulZ h u) (scZ m E)) (fun i => by
        rw [ZPDeg.cf_addZ (mulZ h u) (scZ m E), ZPDeg.cf_scZ]
        exact hE i),
      evR_addZ, evR_mulZ, evR_scZ]
  rw [← e1]
  lib_ring

end

theorem pow_pos' (ℓ : Nat) (h : 0 < ℓ) : ∀ N, 0 < ℓ ^ N
  | 0 => Nat.zero_lt_one
  | N + 1 => Nat.mul_pos (pow_pos' ℓ h N) h

/-- class identity with any element of the layer as quotient. -/
theorem class_eqw' (g x : ZP) (m : Int) (z : QT intR intZT g)
    (h : qred intR intZT g (mk intR intZT x) = (qRing intR intZT g).mul ((iota intR intZT g).f m) z) :
    GalRepW.EqW (g ++ [intR.one]) m x [] :=
  ClassEqW.class_eqw g x m (mk intR intZT z.1.1) (by rw [RootSeqLayer.qred_rep g z]; exact h)

/-- **root sequences compose: r in K_1 and an embedding s of K_1 into the layer K_2 give r ∘ s in K_2.** -/
theorem rootseq_comp (ℓ : Nat) (hℓ : 0 < ℓ) (P G1 g2 : ZP) (r s : Nat → ZP)
    (hr : AlgClos.RootSeq ℓ P G1 r) (hs : AlgClos.RootSeq ℓ G1 (g2 ++ [intR.one]) s) :
    AlgClos.RootSeq ℓ P (g2 ++ [intR.one]) (fun N => hcomp (r N) (s N) 1) := by
  intro N
  have hM := pow_pos' ℓ hℓ N
  have hcl : ∀ e t : ZP, qred intR intZT g2 (mk intR intZT (hcomp e t 1))
      = evR (qRing intR intZT g2) (iota intR intZT g2) (qred intR intZT g2 (mk intR intZT t)) e :=
    fun e t => HcompEv.hcomp_ev g2 e t
  constructor
  · -- P(r_N(σ)) is a multiple of ι(ℓ^N)
    obtain ⟨y, hy⟩ := EqwClass.eqw_class g2 (hcomp G1 (s N) 1) (ℓ ^ N) hM (hs N).1
    obtain ⟨U, E, hUE⟩ := ev_eqw (qRing intR intZT g2) (iota intR intZT g2)
      (qred intR intZT g2 (mk intR intZT (s N))) G1 (hcomp P (r N) 1) [] (Int.ofNat (ℓ ^ N)) (hr N).1
    apply class_eqw' g2 _ (Int.ofNat (ℓ ^ N))
      ((qRing intR intZT g2).add
        ((qRing intR intZT g2).mul (qred intR intZT g2 y)
          (evR (qRing intR intZT g2) (iota intR intZT g2) (qred intR intZT g2 (mk intR intZT (s N))) U))
        (evR (qRing intR intZT g2) (iota intR intZT g2) (qred intR intZT g2 (mk intR intZT (s N))) E))
    rw [hcl, hcl, ← evR_hcomp, hUE, ← hcl G1 (s N), hy]
    show (qRing intR intZT g2).add (qRing intR intZT g2).zero _ = _
    lib_ring
  · -- r_(N+1)(σ′) − r_N(σ) is a multiple of ι(ℓ^N)
    obtain ⟨y, hy⟩ := EqwClass.eqw_class g2 (hcomp G1 (s (N + 1)) 1) (ℓ ^ (N + 1)) (pow_pos' ℓ hℓ (N + 1)) (hs (N + 1)).1
    obtain ⟨w, hw⟩ := EqwClass.eqw_sub g2 (s (N + 1)) (s N) (ℓ ^ N) hM (hs N).2
    obtain ⟨U, E, hUE⟩ := ev_eqw (qRing intR intZT g2) (iota intR intZT g2)
      (qred intR intZT g2 (mk intR intZT (s (N + 1)))) G1 (r (N + 1)) (r N) (Int.ofNat (ℓ ^ N)) (hr N).2
    obtain ⟨E2, hE2⟩ := ConjSeq.ev_cong (qRing intR intZT g2) (qred intR intZT g2 (mk intR intZT (s N)))
      ((iota intR intZT g2).f (Int.ofNat (ℓ ^ N))) (qred intR intZT g2 w) ((r N).map (iota intR intZT g2).f)
    have hl : (iota intR intZT g2).f (Int.ofNat (ℓ ^ (N + 1)))
        = (qRing intR intZT g2).mul ((iota intR intZT g2).f (Int.ofNat (ℓ ^ N))) ((iota intR intZT g2).f (Int.ofNat ℓ)) :=
      (iota intR intZT g2).mul (Int.ofNat (ℓ ^ N)) (Int.ofNat ℓ)
    apply RootSeqLayer.eqw_of
    apply class_eqw' g2 _ (Int.ofNat (ℓ ^ N))
      ((qRing intR intZT g2).add E2
        ((qRing intR intZT g2).add
          ((qRing intR intZT g2).mul ((qRing intR intZT g2).mul ((iota intR intZT g2).f (Int.ofNat ℓ)) (qred intR intZT g2 y))
            (evR (qRing intR intZT g2) (iota intR intZT g2) (qred intR intZT g2 (mk intR intZT (s (N + 1)))) U))
          (evR (qRing intR intZT g2) (iota intR intZT g2) (qred intR intZT g2 (mk intR intZT (s (N + 1)))) E)))
    rw [RootSeqLayer.qred_sub, hcl, hcl, hUE, ← hcl G1 (s (N + 1)), hy, hl, hw]
    have hE2' : evR (qRing intR intZT g2) (iota intR intZT g2)
        ((qRing intR intZT g2).add (qred intR intZT g2 (mk intR intZT (s N)))
          ((qRing intR intZT g2).mul ((iota intR intZT g2).f (Int.ofNat (ℓ ^ N))) (qred intR intZT g2 w))) (r N)
        = (qRing intR intZT g2).add (evR (qRing intR intZT g2) (iota intR intZT g2) (qred intR intZT g2 (mk intR intZT (s N))) (r N))
          ((qRing intR intZT g2).mul ((iota intR intZT g2).f (Int.ofNat (ℓ ^ N))) E2) := hE2
    rw [hE2']
    show (qRing intR intZT g2).add _ ((qRing intR intZT g2).neg _) = _
    lib_ring

end SeqComp

#print axioms SeqComp.evR_negZ
#print axioms SeqComp.evR_powZ
#print axioms SeqComp.evR_hcompAux
#print axioms SeqComp.evR_hcomp
#print axioms SeqComp.ev_eqw
#print axioms SeqComp.pow_pos'
#print axioms SeqComp.class_eqw'
#print axioms SeqComp.rootseq_comp
