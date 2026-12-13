/-
  lang/DistSeq — the conjugate root sequences of two conjugates are distinct (LGL P2d-0, T4, Tr23f-3g, K7c,
  MG9c-7b-3). In the layer ℤ[y]/(G) with a root sequence ρ_M of H, lang/LayerRho.conj_seq builds for a numerator
  relation hq(P; U ℓ^k) = s H (denominator D = U ℓ^k) the root sequence
      x_N = u′_N · dvk_k (φ_(ρ_M)(P)),   M = k(n+1) + N.
  Generic steps (any commutative ring):
      z = (u ℓ^k) · u′ dvk_k(z) + ℓ^N (−t z)       when Q(z; u ℓ^k) = (ℓ^k)^n ℓ^N E, u′u = 1 + ℓ^N t   (num_approx)
      ρ_(N+j) = ρ_N + ℓ^N e                          for a compatible sequence                         (far)
      z = c x + m E, z = Z + m F  ⇒  Z = c x + m (E − F)                                               (shift)
  For two conjugates (P, k, U, D) and (P′, k′, U′, D′) and a relation (P D′ − P′ D) B = d + 1 + s″ H in ℤ[x] (from
  lang/DistNum), evaluation at ρ_(d+1) and lang/DistLayer.dist_layer_ne show that the two sequences are not
  congruent modulo ℓ^(d+1)                                                                         (dist_seq)
    num_approx, far, shift, dist_seq
  Lean 4 core plus lang/LayerRho, lang/DistLayer; proofs by hand (lib_ring), no axioms.
-/
import lang.LayerRho
import lang.DistLayer
import lib.RingTac

namespace DistSeq

open DetChain LibRing HomVal
open LibInt (intR)
open Found.Mot60 (ZTest PolT mk polRing)
open PolQuotZ (QT qRing qred Gm)
open AdjRootZ (iota)
open LocDich (intZT)
open HqEv (rv)

section
variable {R : Type} (K : CRing R)

/-- **the numerator is the denominator times the root approximation, modulo ℓ^N.** -/
theorem num_approx (l : R) (hnzd : ∀ x, K.mul l x = K.zero → x = K.zero)
    (IC : ∀ (z c c0 : R) (cs : List R), hq K z l 0 (c0 :: cs) K.one = K.mul (pw K l (cs.length + 1)) c →
      Exists fun a : R => z = K.mul l a)
    (dv : R → R) (hdv : ∀ z a : R, z = K.mul l a → z = K.mul l (dv z))
    (k N : Nat) (u u' t z E c0 : R) (cs : List R)
    (hz : hq K z (K.mul u (pw K l k)) 0 (c0 :: cs) K.one = K.mul (pw K (pw K l k) (cs.length + 1)) (K.mul (pw K l N) E))
    (hu : K.mul u' u = K.add K.one (K.mul (pw K l N) t)) :
    z = K.add (K.mul (K.mul u (pw K l k)) (K.mul u' (ConjRootSeq.dvk dv k z))) (K.mul (pw K l N) (K.neg (K.mul t z))) := by
  obtain ⟨w, F, hw, _⟩ := ConjRoot.conj_root K l hnzd IC k N u u' t z E c0 cs hz hu
  have hd : ConjRootSeq.dvk dv k z = w := ConjRootSeq.dvk_spec K l hnzd dv hdv k z w hw
  rw [hd]
  have e : K.mul (K.mul u (pw K l k)) (K.mul u' w) = K.mul (K.mul u' u) (K.mul (pw K l k) w) := by lib_ring
  rw [e, hu, ← hw]
  lib_ring

/-- **a compatible sequence stays congruent modulo ℓ^N from N on.** -/
theorem far (l : R) (ρ : Nat → R) (hs : ∀ M, Exists fun e : R => ρ (M + 1) = K.add (ρ M) (K.mul (pw K l M) e))
    (N : Nat) : ∀ j : Nat, Exists fun e : R => ρ (N + j) = K.add (ρ N) (K.mul (pw K l N) e)
  | 0 => ⟨K.zero, by
    show ρ N = K.add (ρ N) (K.mul (pw K l N) K.zero)
    lib_ring⟩
  | j + 1 => by
    obtain ⟨e, he⟩ := far l ρ hs N j
    obtain ⟨e', he'⟩ := hs (N + j)
    refine ⟨K.add e (K.mul (pw K l j) e'), ?_⟩
    show ρ (N + j + 1) = _
    rw [he', he, pw_add' K l N j]
    lib_ring

/-- **moving the approximated element by a multiple of m.** -/
theorem shift (z Z c x m E F : R) (ha : z = K.add (K.mul c x) (K.mul m E)) (hF : z = K.add Z (K.mul m F)) :
    Z = K.add (K.mul c x) (K.mul m (K.add E (K.neg F))) := by
  have e : Z = K.add (K.add Z (K.mul m F)) (K.neg (K.mul m F)) := by lib_ring
  rw [e, ← hF, ha]
  lib_ring

end

/-- **the root sequences of two conjugates with an integer relation are distinct.** -/
theorem dist_seq (g h : List Int) (hg : 1 ≤ g.length) (l' : Nat) (r : Nat → List Int)
    (hr : AlgClos.RootSeq (l' + 2) (h ++ [intR.one]) (g ++ [intR.one]) r)
    (IC : ∀ (z c c0 : QT intR intZT g) (cs : List (QT intR intZT g)),
      hq (qRing intR intZT g) z ((iota intR intZT g).f (Int.ofNat (l' + 2))) 0 (c0 :: cs) (qRing intR intZT g).one
        = (qRing intR intZT g).mul (pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat (l' + 2))) (cs.length + 1)) c →
      Exists fun a : QT intR intZT g => z = (qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (l' + 2))) a)
    (C0 : Int) (Cs : List Int)
    (k : Nat) (U D : Int) (P s : PolT intR intZT)
    (hrel : hq (polRing intR intZT) P (mk intR intZT [D]) 0 ((C0 :: Cs).map (fun c => mk intR intZT [c]))
      (polRing intR intZT).one = (polRing intR intZT).mul s (Gm intR intZT h))
    (hD : (iota intR intZT g).f D = (qRing intR intZT g).mul ((iota intR intZT g).f U)
      (pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat (l' + 2))) k))
    (u' : Nat → QT intR intZT g)
    (hu : ∀ N, Exists fun t : QT intR intZT g => (qRing intR intZT g).mul (u' N) ((iota intR intZT g).f U)
      = (qRing intR intZT g).add (qRing intR intZT g).one
          ((qRing intR intZT g).mul (pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat (l' + 2))) N) t))
    (k2 : Nat) (U2 D2 : Int) (P2 s2 : PolT intR intZT)
    (hrel2 : hq (polRing intR intZT) P2 (mk intR intZT [D2]) 0 ((C0 :: Cs).map (fun c => mk intR intZT [c]))
      (polRing intR intZT).one = (polRing intR intZT).mul s2 (Gm intR intZT h))
    (hD2 : (iota intR intZT g).f D2 = (qRing intR intZT g).mul ((iota intR intZT g).f U2)
      (pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat (l' + 2))) k2))
    (u2 : Nat → QT intR intZT g)
    (hu2 : ∀ N, Exists fun t : QT intR intZT g => (qRing intR intZT g).mul (u2 N) ((iota intR intZT g).f U2)
      = (qRing intR intZT g).add (qRing intR intZT g).one
          ((qRing intR intZT g).mul (pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat (l' + 2))) N) t))
    (B s3 : PolT intR intZT) (d : Nat)
    (hB : (polRing intR intZT).mul ((polRing intR intZT).add ((polRing intR intZT).mul P (mk intR intZT [D2]))
        ((polRing intR intZT).neg ((polRing intR intZT).mul P2 (mk intR intZT [D])))) B
      = (polRing intR intZT).add (mk intR intZT [Int.ofNat (d + 1)]) ((polRing intR intZT).mul s3 (Gm intR intZT h))) :
    AlgClos.DistinctSeq (l' + 2) (g ++ [intR.one])
      (fun N => ((qRing intR intZT g).mul (u' N) (ConjRootSeq.dvk (LayerDiv.dvL g (l' + 2)) k
        ((LayerHz.phi g (qred intR intZT g (mk intR intZT (r (k * (Cs.length + 1) + N))))).f P))).1.1)
      (fun N => ((qRing intR intZT g).mul (u2 N) (ConjRootSeq.dvk (LayerDiv.dvL g (l' + 2)) k2
        ((LayerHz.phi g (qred intR intZT g (mk intR intZT (r (k2 * (Cs.length + 1) + N))))).f P2))).1.1) := by
  refine ⟨d + 1, fun hE => ?_⟩
  have hnzd := fun x hx => ScalarQ.l_nzd g l' x hx
  have hdv := fun z a hz => LayerDiv.hdv g (l' + 2) (Nat.zero_lt_succ _) z a hz
  have hs := LayerRho.rho_step g h l' r hr
  -- first conjugate
  obtain ⟨E1, hE1⟩ := LayerHz.layer_hz g h (l' + 2) k U D C0 Cs P s hrel hD
    (fun M => qred intR intZT g (mk intR intZT (r M))) (LayerRho.rho_root g h l' r hr) (d + 1)
  obtain ⟨t1, ht1⟩ := hu (d + 1)
  have a1 := num_approx (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat (l' + 2))) hnzd IC
    (LayerDiv.dvL g (l' + 2)) hdv k (d + 1) ((iota intR intZT g).f U) (u' (d + 1)) t1 _ E1
    ((iota intR intZT g).f C0) (Cs.map (iota intR intZT g).f) hE1 ht1
  obtain ⟨e1, he1⟩ := far (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat (l' + 2)))
    (fun M => qred intR intZT g (mk intR intZT (r M))) hs (d + 1) (k * (Cs.length + 1))
  obtain ⟨F1, hF1⟩ := LayerHz.phi_cong g _ _ _ e1 he1 P
  rw [Nat.add_comm (d + 1) (k * (Cs.length + 1))] at hF1
  have hz1 := shift (qRing intR intZT g) _ _ _ _ _ _ _ a1 hF1
  rw [← hD, ← RootSeqLayer.iota_pow g (l' + 2) (d + 1)] at hz1
  -- second conjugate
  obtain ⟨E2, hE2⟩ := LayerHz.layer_hz g h (l' + 2) k2 U2 D2 C0 Cs P2 s2 hrel2 hD2
    (fun M => qred intR intZT g (mk intR intZT (r M))) (LayerRho.rho_root g h l' r hr) (d + 1)
  obtain ⟨t2, ht2⟩ := hu2 (d + 1)
  have a2 := num_approx (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat (l' + 2))) hnzd IC
    (LayerDiv.dvL g (l' + 2)) hdv k2 (d + 1) ((iota intR intZT g).f U2) (u2 (d + 1)) t2 _ E2
    ((iota intR intZT g).f C0) (Cs.map (iota intR intZT g).f) hE2 ht2
  obtain ⟨e2, he2⟩ := far (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat (l' + 2)))
    (fun M => qred intR intZT g (mk intR intZT (r M))) hs (d + 1) (k2 * (Cs.length + 1))
  obtain ⟨F2, hF2⟩ := LayerHz.phi_cong g _ _ _ e2 he2 P2
  rw [Nat.add_comm (d + 1) (k2 * (Cs.length + 1))] at hF2
  have hz2 := shift (qRing intR intZT g) _ _ _ _ _ _ _ a2 hF2
  rw [← hD2, ← RootSeqLayer.iota_pow g (l' + 2) (d + 1)] at hz2
  -- the relation at ρ_(d+1)
  have hB' := congrArg (LayerHz.phi g (qred intR intZT g (mk intR intZT (r (d + 1))))).f hB
  rw [(LayerHz.phi g (qred intR intZT g (mk intR intZT (r (d + 1))))).mul,
    (LayerHz.phi g (qred intR intZT g (mk intR intZT (r (d + 1))))).add,
    (LayerHz.phi g (qred intR intZT g (mk intR intZT (r (d + 1))))).add,
    (LayerHz.phi g (qred intR intZT g (mk intR intZT (r (d + 1))))).neg,
    (LayerHz.phi g (qred intR intZT g (mk intR intZT (r (d + 1))))).mul,
    (LayerHz.phi g (qred intR intZT g (mk intR intZT (r (d + 1))))).mul,
    (LayerHz.phi g (qred intR intZT g (mk intR intZT (r (d + 1))))).mul,
    LayerHz.phi_C, LayerHz.phi_C, LayerHz.phi_C] at hB'
  obtain ⟨EN, hEN⟩ := LayerRho.rho_root g h l' r hr (d + 1)
  rw [hEN] at hB'
  have hb : (qRing intR intZT g).mul ((qRing intR intZT g).add
        ((qRing intR intZT g).mul ((LayerHz.phi g (qred intR intZT g (mk intR intZT (r (d + 1))))).f P)
          ((iota intR intZT g).f D2))
        ((qRing intR intZT g).neg ((qRing intR intZT g).mul
          ((LayerHz.phi g (qred intR intZT g (mk intR intZT (r (d + 1))))).f P2) ((iota intR intZT g).f D))))
        ((LayerHz.phi g (qred intR intZT g (mk intR intZT (r (d + 1))))).f B)
      = (qRing intR intZT g).add ((iota intR intZT g).f (Int.ofNat (d + 1)))
          ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat ((l' + 2) ^ (d + 1))))
            ((qRing intR intZT g).mul ((LayerHz.phi g (qred intR intZT g (mk intR intZT (r (d + 1))))).f s3) EN)) := by
    rw [hB', RootSeqLayer.iota_pow g (l' + 2) (d + 1)]
    lib_ring
  -- congruent representatives give congruent elements
  obtain ⟨y, hy⟩ := EqwClass.eqw_sub g _ _ ((l' + 2) ^ (d + 1)) (LayerRho.pow_pos' (l' + 1) (d + 1)) hE
  rw [RootSeqLayer.qred_rep, RootSeqLayer.qred_rep] at hy
  exact DistLayer.dist_layer_ne g hg l' d _ _ _ _ _ _ _ _ _ _ hz1 hz2 hb _ hy

end DistSeq

#print axioms DistSeq.num_approx
#print axioms DistSeq.far
#print axioms DistSeq.shift
#print axioms DistSeq.dist_seq
