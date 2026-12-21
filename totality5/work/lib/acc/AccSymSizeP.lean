/-
  lib/acc/AccSymSizeP.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, ACC0[p^e] case, B3 with short seeds):
  an ACC0 formula whose MOD gates all use the one prime p = k + 1 is one SYM gate over AND gates with short seeds. For
  the layered circuit glOf of the formula (G = (R + 1) · dpA f layers, S = toSlots slots, fan-in bound B), a field R0
  of characteristic p with |field| = p^(e+1) and seed pairs els, t rounds with 2 G |S| Fw^t < |els|^(2t), and j with
  2 #Seeds ≤ Q = p^(2^j), the one AND list L = topS (independent of the input x) satisfies, for every x,
      evA x f = xb (majZ #Seeds (bmod Q (#true ANDs of L at x))) neg,
  every AND of L has fan-in ≤ 3^j · V · k and |L| < 2^(2^j depth p + depth #Seeds + 3^j (depth 5 + k V)) with
  V = (4 X (2 depth 1 + 4))^(3^G), X = Eb k t E (depth 5 + depth (8 B p) + 1)      (acc_sym_short_p).
    out_valsG          the output wire read from the layers of glOf
    acc_sym_short_p    the formula as one SYM gate over AND gates, with its size
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccShortGL

namespace LibAccSymSizeP
open DetChain LibRing LibPoly LibDist LibInt LibMod LibZp LibAccMultilin LibAccModAmp LibAccBMod LibAccEvalI
  LibAccGateI LibAccNormI LibAccSubstI LibAccFoldStep LibAccFoldI LibAccAmpDepth LibAccLayerC LibAccWirePol
  LibAccGatePolL LibAccDegI LibAccGateDeg LibAccDepthSeed LibAccDepthBd LibAccDepth2 LibAccDNBound
  Found.Pnp815 LibAccRSCount LibAccGoodSeed LibAccGoodMajor LibAccTopMaj LibAccTopMajS LibAccTimedSlots LibAccPrimeList
  LibAccToLC LibAccToLCShape LibAccCertPos LibAccTopMajC LibAccGateRare LibAccSeedPrefix LibAccToLCGL LibAccLayerDeg
  LibAccLayerNorm LibAccLayerNormP LibAccMajFinal LibAccFold2 LibAccSmallBias LibAccFqRounds LibAccFqCirc LibAccMajShort
  LibAccFqShape LibAccSymShort LibAccShortSize LibAccShortBits LibAccShortGL LibAccPolAnd LibAccTopSum LibAccTopOne
  LibAccB3Cube

theorem out_valsG (v : List Bool) (Gl : GL) (w : Nat) :
    nthB (evLayers v (revL (gatesG Gl))) w = nthB (valsG v Gl) w := by
  rw [← gatesOf_layT Gl [], evLayers_revL, valsT_layT]

variable {R0 : Type} [DecidableEq R0] (K : CRing R0) (k : Nat)

/-- **An ACC0[p^e] formula as one SYM gate over AND gates with short seeds, with its size.** -/
theorem acc_sym_short_p (n R : Nat) (ps : List Nat) (fac : Nat → List (Nat × Nat)) (f : AF) (B t : Nat)
    (hR : ps.length ≤ R) (hv : VarsOK n f) (hcf : ModsOK (CertP ps fac) f)
    (hk1 : 1 ≤ k) (hp : Prime1 k) (hps : ∀ i, i < R → nthD ps i = k)
    (hB : fanA f ≤ B) (hRB : R ≤ B) (hB1 : 1 ≤ B)
    (hc : castN K (k + 1) = K.zero) (hK : NoZD K) (h10 : K.one ≠ K.zero) (k' : Nat) (hk : k = k' + 1)
    (e : Nat) (hF : ∀ a : R0, pw K a ((k + 1) ^ (e + 1)) = a) (els : List R0) (hd : Dist els) (Fw : Nat)
    (hFw : B * els.length + els.length * (k + 1) ^ e ≤ Fw + els.length)
    (hmaj : 2 * ((R + 1) * dpA f) * ((toSlots n R ps fac f).length * Fw ^ t) < sumS (fun _ => 1) (tupL (prodL els els) t))
    (j : Nat) (hQ : 2 * lenS (tupL (tupL (prodL els els) t) ((R + 1) * dpA f)) ≤ sqNat (k + 1) j) (x : Nat → Bool) :
    evA x f = xb (majZ (lenS (tupL (tupL (prodL els els) t) ((R + 1) * dpA f)))
      (bmod (sqNat (k + 1) j) (Int.ofNat (cntA (nthB (varL n x))
        (topS K k (e + 1) (glOf (toSlots n R ps fac f) R ps k B t ((R + 1) * dpA f))
          (bdOf (maxEF fac f) (glOf (toSlots n R ps fac f) R ps k B t ((R + 1) * dpA f)))
          (compF R ps fac f n).2.1 j els t))))) (compF R ps fac f n).2.2 ∧
    FanL (3 ^ j * ((4 * (Eb k t (maxEF fac f) * (depth 5 + depth (8 * B * (k + 1)) + 1)) * (2 * depth 1 + 4)) ^
        (3 ^ ((R + 1) * dpA f)) * k))
      (topS K k (e + 1) (glOf (toSlots n R ps fac f) R ps k B t ((R + 1) * dpA f))
        (bdOf (maxEF fac f) (glOf (toSlots n R ps fac f) R ps k B t ((R + 1) * dpA f))) (compF R ps fac f n).2.1 j els t) ∧
    lenL (topS K k (e + 1) (glOf (toSlots n R ps fac f) R ps k B t ((R + 1) * dpA f))
        (bdOf (maxEF fac f) (glOf (toSlots n R ps fac f) R ps k B t ((R + 1) * dpA f))) (compF R ps fac f n).2.1 j els t) <
      2 ^ (2 ^ j * depth (k + 1) + (depth (lenS (tupL (tupL (prodL els els) t) ((R + 1) * dpA f))) +
        3 ^ j * (depth 5 + k * (4 * (Eb k t (maxEF fac f) * (depth 5 + depth (8 * B * (k + 1)) + 1)) *
          (2 * depth 1 + 4)) ^ (3 ^ ((R + 1) * dpA f))))) := by
  have hkd : 1 ≤ k ∧ Prime1 k := ⟨hk1, hp⟩
  have hps' : ∀ i, i < R → 1 ≤ nthD ps i ∧ Prime1 (nthD ps i) := fun i hi => by rw [hps i hi]; exact hkd
  have hcOK : ModsOK (CertOK ps fac) f := mods_mono _ _ (fun _ h => h.1) f hcf
  have hval := layer_value n R ps fac f x hR hv hcOK
  have hPr : PrimeAt (toSlots n R ps fac f) R ps := fun l j p e hj hg =>
    match layer_prime n R ps fac f hR hcOK l j p e hj hg with
    | ⟨h, i, h1, h2, h3, _⟩ => ⟨h, i, h1, h2, h3⟩
  have hSt := statOK_glOf (toSlots n R ps fac f) R ps k B t hkd hps' hPr ((R + 1) * dpA f)
  have hW : AllSl (fun s => s.2.2.length ≤ B) (toSlots n R ps fac f) :=
    allSl_app _ _ _ (allSl_varSlots B n)
      (fanin_F R ps fac f n B hB hRB (mods_mono _ _ (certP_pieces ps fac R hR) f hcf))
  have hE : ∀ l j p e, j < (toSlots n R ps fac f).length →
      (gateAt l j (nthS (toSlots n R ps fac f) j)).1 = GK.modK p e → e ≤ maxEF fac f := fun l j p e hj hg =>
    match layer_prime n R ps fac f hR hcOK l j p e hj hg with
    | ⟨_, _, _, _, _, h⟩ => h
  have hG := glStat_glOf (toSlots n R ps fac f) R ps k B t (maxEF fac f) hkd hps' hB1 hW hE ((R + 1) * dpA f)
  have hAK := allK_glOf (toSlots n R ps fac f) R ps k k B t rfl hps ((R + 1) * dpA f)
  have hT := allT_glOf (toSlots n R ps fac f) R ps k B t ((R + 1) * dpA f)
  have hL := layOK_glOf (toSlots n R ps fac f) R ps k k B t rfl hps hB1 hW ((R + 1) * dpA f)
  have hlen := len_glOf (toSlots n R ps fac f) R ps k B t ((R + 1) * dpA f)
  have hmaj' : 2 * (glOf (toSlots n R ps fac f) R ps k B t ((R + 1) * dpA f)).length *
      ((toSlots n R ps fac f).length * Fw ^ t) < sumS (fun _ => 1) (tupL (prodL els els) t) := by rw [hlen]; exact hmaj
  have hQ' : 2 * lenS (tupL (tupL (prodL els els) t) (glOf (toSlots n R ps fac f) R ps k B t ((R + 1) * dpA f)).length) ≤
      sqNat (k + 1) j := by rw [hlen]; exact hQ
  have hsym := sym_short_gl K k hk1 hp hc hK h10 k' hk e hF n x _ (maxEF fac f) hG hAK hSt B _ Fw hL els hd t hT hFw hmaj'
    (compF R ps fac f n).2.1 j hQ'
  have hX : 1 ≤ Eb k t (maxEF fac f) * (depth 5 + depth (8 * B * (k + 1)) + 1) :=
    Nat.mul_le_mul (le_Eb3 k t (maxEF fac f)) (Nat.le_add_left 1 _)
  have hbits := short_bits K k hk1 hp hc hK h10 e hF _ (maxEF fac f) hG hAK els t hT (compF R ps fac f n).2.1 j _ hX
    (b1_glOf (toSlots n R ps fac f) R ps k B t (maxEF fac f) hB1 ((R + 1) * dpA f))
    (bx_glOf (toSlots n R ps fac f) R ps k k B t (maxEF fac f) rfl hps ((R + 1) * dpA f) [])
  rw [hlen] at hsym hbits
  refine ⟨?_, hbits.1, hbits.2⟩
  rw [← hval]
  show wireV (evLayers (varL n x) (toLC n R ps fac f).1) (compF R ps fac f n).2 = _
  rw [show (toLC n R ps fac f).1 = revL (gatesG (glOf (toSlots n R ps fac f) R ps k B t ((R + 1) * dpA f))) from
    (revL_glOf _ R ps k B t _).symm]
  show xb (nthB (evLayers (varL n x) (revL (gatesG (glOf (toSlots n R ps fac f) R ps k B t ((R + 1) * dpA f)))))
    (compF R ps fac f n).2.1) (compF R ps fac f n).2.2 = _
  rw [out_valsG, hsym]

end LibAccSymSizeP

#print axioms LibAccSymSizeP.out_valsG
#print axioms LibAccSymSizeP.acc_sym_short_p
