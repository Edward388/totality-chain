/-
  lang/PairSeq — the conjugate root sequences of two conjugates satisfy a pair relation at every precision (LGL
  P2d-0, T4, K7c, MG9d-3c-3c, the hypothesis AllPair of the root bound lang/HSplitE). In the setting of
  lang/DistSeq.dist_seq (two conjugates with numerator relations and (P D′ − P′ D) B = d + 1 + s″ H in ℤ[x]) the two
  sequences x_N, x′_N satisfy, for every N,
      b (x_N − x′_N) = ι(d + 1) + ℓ^N E                                                          (pair_seq)
  (the same evaluation at ρ_N as in dist_seq, at precision N instead of d + 1; the ring identity is pair_of:
  z = c x + m E, z′ = c′ x′ + m E′, (z c′ − z′ c) b = D + m E″ give (c c′ b)(x − x′) = D + m (E″ − (E c′ − E′ c) b)).
    pair_of, pair_seq
  Lean 4 core plus lang/DistSeq; proofs by hand (lib_ring), no axioms.
-/
import lang.DistSeq
import lib.RingTac

namespace PairSeq

open DetChain LibRing HomVal
open LibInt (intR)
open Found.Mot60 (ZTest PolT mk polRing)
open PolQuotZ (QT qRing qred Gm)
open AdjRootZ (iota)
open LocDich (intZT)
open HqEv (rv)
open DistSeq (num_approx far shift)

section
variable {R : Type} (K : CRing R)

/-- **the pair relation from two approximations and the relation between their numerators.** -/
theorem pair_of (x x' z z' c c' b E E' E'' D m : R)
    (hz : z = K.add (K.mul c x) (K.mul m E)) (hz' : z' = K.add (K.mul c' x') (K.mul m E'))
    (hb : K.mul (K.add (K.mul z c') (K.neg (K.mul z' c))) b = K.add D (K.mul m E'')) :
    K.mul (K.mul (K.mul c c') b) (K.add x (K.neg x'))
      = K.add D (K.mul m (K.add E'' (K.neg (K.mul (K.add (K.mul E c') (K.neg (K.mul E' c))) b)))) := by
  have e : K.mul (K.mul (K.mul c c') b) (K.add x (K.neg x'))
      = K.add (K.mul (K.add (K.mul z c') (K.neg (K.mul z' c))) b)
          (K.neg (K.mul m (K.mul (K.add (K.mul E c') (K.neg (K.mul E' c))) b))) := by
    rw [hz, hz']
    lib_ring
  rw [e, hb]
  lib_ring

end

/-- **the pair relation of two conjugate root sequences at precision N.** -/
theorem pair_seq (g h : List Int) (l' : Nat) (r : Nat → List Int)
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
    (B s3 : PolT intR intZT) (d N : Nat)
    (hB : (polRing intR intZT).mul ((polRing intR intZT).add ((polRing intR intZT).mul P (mk intR intZT [D2]))
        ((polRing intR intZT).neg ((polRing intR intZT).mul P2 (mk intR intZT [D])))) B
      = (polRing intR intZT).add (mk intR intZT [Int.ofNat (d + 1)]) ((polRing intR intZT).mul s3 (Gm intR intZT h))) :
    Exists fun b : QT intR intZT g => Exists fun E : QT intR intZT g =>
      (qRing intR intZT g).mul b ((qRing intR intZT g).add
          ((qRing intR intZT g).mul (u' N) (ConjRootSeq.dvk (LayerDiv.dvL g (l' + 2)) k
            ((LayerHz.phi g (qred intR intZT g (mk intR intZT (r (k * (Cs.length + 1) + N))))).f P)))
          ((qRing intR intZT g).neg ((qRing intR intZT g).mul (u2 N) (ConjRootSeq.dvk (LayerDiv.dvL g (l' + 2)) k2
            ((LayerHz.phi g (qred intR intZT g (mk intR intZT (r (k2 * (Cs.length + 1) + N))))).f P2)))))
        = (qRing intR intZT g).add ((iota intR intZT g).f (Int.ofNat (d + 1)))
          ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat ((l' + 2) ^ N))) E) := by
  have hnzd := fun x hx => ScalarQ.l_nzd g l' x hx
  have hdv := fun z a hz => LayerDiv.hdv g (l' + 2) (Nat.zero_lt_succ _) z a hz
  have hs := LayerRho.rho_step g h l' r hr
  -- first conjugate
  obtain ⟨E1, hE1⟩ := LayerHz.layer_hz g h (l' + 2) k U D C0 Cs P s hrel hD
    (fun M => qred intR intZT g (mk intR intZT (r M))) (LayerRho.rho_root g h l' r hr) N
  obtain ⟨t1, ht1⟩ := hu N
  have a1 := num_approx (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat (l' + 2))) hnzd IC
    (LayerDiv.dvL g (l' + 2)) hdv k N ((iota intR intZT g).f U) (u' N) t1 _ E1
    ((iota intR intZT g).f C0) (Cs.map (iota intR intZT g).f) hE1 ht1
  obtain ⟨e1, he1⟩ := far (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat (l' + 2)))
    (fun M => qred intR intZT g (mk intR intZT (r M))) hs N (k * (Cs.length + 1))
  obtain ⟨F1, hF1⟩ := LayerHz.phi_cong g _ _ _ e1 he1 P
  rw [Nat.add_comm N (k * (Cs.length + 1))] at hF1
  have hz1 := shift (qRing intR intZT g) _ _ _ _ _ _ _ a1 hF1
  rw [← hD, ← RootSeqLayer.iota_pow g (l' + 2) N] at hz1
  -- second conjugate
  obtain ⟨E2, hE2⟩ := LayerHz.layer_hz g h (l' + 2) k2 U2 D2 C0 Cs P2 s2 hrel2 hD2
    (fun M => qred intR intZT g (mk intR intZT (r M))) (LayerRho.rho_root g h l' r hr) N
  obtain ⟨t2, ht2⟩ := hu2 N
  have a2 := num_approx (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat (l' + 2))) hnzd IC
    (LayerDiv.dvL g (l' + 2)) hdv k2 N ((iota intR intZT g).f U2) (u2 N) t2 _ E2
    ((iota intR intZT g).f C0) (Cs.map (iota intR intZT g).f) hE2 ht2
  obtain ⟨e2, he2⟩ := far (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat (l' + 2)))
    (fun M => qred intR intZT g (mk intR intZT (r M))) hs N (k2 * (Cs.length + 1))
  obtain ⟨F2, hF2⟩ := LayerHz.phi_cong g _ _ _ e2 he2 P2
  rw [Nat.add_comm N (k2 * (Cs.length + 1))] at hF2
  have hz2 := shift (qRing intR intZT g) _ _ _ _ _ _ _ a2 hF2
  rw [← hD2, ← RootSeqLayer.iota_pow g (l' + 2) N] at hz2
  -- the relation at ρ_(d+1)
  have hB' := congrArg (LayerHz.phi g (qred intR intZT g (mk intR intZT (r N)))).f hB
  rw [(LayerHz.phi g (qred intR intZT g (mk intR intZT (r N)))).mul,
    (LayerHz.phi g (qred intR intZT g (mk intR intZT (r N)))).add,
    (LayerHz.phi g (qred intR intZT g (mk intR intZT (r N)))).add,
    (LayerHz.phi g (qred intR intZT g (mk intR intZT (r N)))).neg,
    (LayerHz.phi g (qred intR intZT g (mk intR intZT (r N)))).mul,
    (LayerHz.phi g (qred intR intZT g (mk intR intZT (r N)))).mul,
    (LayerHz.phi g (qred intR intZT g (mk intR intZT (r N)))).mul,
    LayerHz.phi_C, LayerHz.phi_C, LayerHz.phi_C] at hB'
  obtain ⟨EN, hEN⟩ := LayerRho.rho_root g h l' r hr N
  rw [hEN] at hB'
  have hb : (qRing intR intZT g).mul ((qRing intR intZT g).add
        ((qRing intR intZT g).mul ((LayerHz.phi g (qred intR intZT g (mk intR intZT (r N)))).f P)
          ((iota intR intZT g).f D2))
        ((qRing intR intZT g).neg ((qRing intR intZT g).mul
          ((LayerHz.phi g (qred intR intZT g (mk intR intZT (r N)))).f P2) ((iota intR intZT g).f D))))
        ((LayerHz.phi g (qred intR intZT g (mk intR intZT (r N)))).f B)
      = (qRing intR intZT g).add ((iota intR intZT g).f (Int.ofNat (d + 1)))
          ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat ((l' + 2) ^ N)))
            ((qRing intR intZT g).mul ((LayerHz.phi g (qred intR intZT g (mk intR intZT (r N)))).f s3) EN)) := by
    rw [hB', RootSeqLayer.iota_pow g (l' + 2) N]
    lib_ring
  exact ⟨_, _, pair_of (qRing intR intZT g) _ _ _ _ _ _ _ _ _ _ _ _ hz1 hz2 hb⟩

end PairSeq

#print axioms PairSeq.pair_of
#print axioms PairSeq.pair_seq
