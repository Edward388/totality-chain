/-
  T330 piece 3655. found/Pnp3655 -- chain 3, step c5d-15i: window 4's static layer data of the computed layer list.
  The moduli bound vb_ffMsQ (Pnp3654) assumes GLStat E0 of window 4's layer list glOf (toSlots ...). For an ACC0 formula
  with certificates, window 4's facts give it at E0 = maxEF fac f: every gate of toLC reads at most B wires (fanin_F with
  allSl_varSlots) and every modK exponent is at most maxEF (layer_prime), so glStat_glOf applies (glStat_comp). Then
  vb_ffMsQ holds with GLStat replaced by the formula's certificate, prime and fan-in hypotheses (vb_ffMsC).
    * glStat_comp, vb_ffMsC.
  Lean 4 core only, proofs by hand, no axioms.
-/
import found.Pnp3654
import lib.acc.AccMajFinal

namespace Found.Pnp3655
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp3001 (VB)
open Found.Pnp3046 (meT tabE)
open Found.Pnp3306 (glTy)
open Found.Pnp3307 (bdOfT)
open Found.Pnp3514 (tlN dnS)
open Found.Pnp3516 (hdL)
open Found.Pnp3648 (LayOK)
open Found.Pnp815 LibMod LibZp LibAccMultilin LibAccRSCount LibAccGoodSeed LibAccGoodMajor LibAccTopMaj LibAccTopMajS
  LibAccLayerC LibAccTimedSlots LibAccPrimeList LibAccToLC LibAccToLCShape LibAccCertPos LibAccDepthSeed LibAccDepthBd
  LibAccTopMajC LibAccGateRare LibAccSeedPrefix LibAccToLCGL LibAccLayerDeg LibAccLayerNorm LibAccLayerNormP LibAccMajFinal

/-- **window 4's static layer data of toLC's layer list, from the formula's hypotheses.** -/
theorem glStat_comp (n R : Nat) (ps : List Nat) (fac : Nat → List (Nat × Nat)) (f : AF) (kd B t : Nat)
    (hR : ps.length ≤ R) (hc : ModsOK (CertP ps fac) f)
    (hkd : 1 ≤ kd ∧ Prime1 kd) (hps : ∀ i, i < R → 1 ≤ nthD ps i ∧ Prime1 (nthD ps i))
    (hB : fanA f ≤ B) (hRB : R ≤ B) (hB1 : 1 ≤ B) (L : Nat) :
    GLStat (maxEF fac f) (glOf (toSlots n R ps fac f) R ps kd B t L) := by
  have hcOK : ModsOK (CertOK ps fac) f := mods_mono _ _ (fun _ h => h.1) f hc
  have hW : AllSl (fun s => s.2.2.length ≤ B) (toSlots n R ps fac f) :=
    allSl_app _ _ _ (allSl_varSlots B n)
      (fanin_F R ps fac f n B hB hRB (mods_mono _ _ (certP_pieces ps fac R hR) f hc))
  have hE : ∀ l j p e, j < (toSlots n R ps fac f).length →
      (gateAt l j (nthS (toSlots n R ps fac f) j)).1 = GK.modK p e → e ≤ maxEF fac f := fun l j p e hj hg =>
    match layer_prime n R ps fac f hR hcOK l j p e hj hg with
    | ⟨_, _, _, _, _, h⟩ => h
  exact glStat_glOf (toSlots n R ps fac f) R ps kd B t (maxEF fac f) hkd hps hB1 hW hE L

variable {G : List Ty}

/-- **the moduli list bound with GLStat discharged by the formula's hypotheses.** -/
theorem vb_ffMsC (n : Tm G .nat) (R0 : Nat) (psL : Tm G (.list .nat)) (fac : Nat -> List (Nat × Nat)) (M : Nat)
    (kd B : Tm G .nat) (bits : Tm G (.list .bool)) (r : Env G) (f : Found.Pnp815.AF)
    (hb : den bits r = Found.Pnp821.encA f []) (hm : LibAccPrimeList.ModsOK (fun m => m <= M) f)
    (Ms V P X Mb : Nat) (h3 : 3 * (6 * Ms + 2) + 2 <= V) (h8 : 8 <= V)
    (hS : Found.Pnp3486.stc Ms <= V) (h3M : 3 <= Ms)
    (hR : (den psL r).length ≤ R0) (hc : ModsOK (CertP (den psL r) fac) f)
    (hkd : Nat.le 1 (den kd r) ∧ Prime1 (den kd r)) (hps : ∀ i, i < R0 → 1 ≤ nthD (den psL r) i ∧ Prime1 (nthD (den psL r) i))
    (hBf : Nat.le (fanA f) (den B r)) (hRB : Nat.le R0 (den B r)) (hB1 : Nat.le 1 (den B r))
    (hG : VB V (Found.Pnp3348.GQT n R0 psL fac M kd B bits) r) (hE : VB V (meT (tabE fac M) bits) r) (hN : VB V (Found.Pnp3348.ffSQT n R0 psL fac M kd B bits) r)
    (hb3 : 3 * (6 * Mb + 2) + 2 <= V) (hb8 : 6 * 8 + 2 <= V) (h8M : 8 <= Mb) (hEM : Nat.le (den (meT (tabE fac M) bits) r) Mb)
    (hout : (cV (vc (.list (.prod .nat .nat)) (den (bdOfT (Found.Pnp3348.GQT n R0 psL fac M kd B bits) (meT (tabE fac M) bits)) r))).length <= V)
    (hall : forall y, List.Mem y (den (Found.Pnp3348.GQT n R0 psL fac M kd B bits) r) -> LayOK Mb (den (meT (tabE fac M) bits) r) y.2.2.1 y.2.2.2 y.2.1)
    (h1 : 1 <= X) (xG : (cV (vc (.list glTy) (den (Found.Pnp3348.GQT n R0 psL fac M kd B bits) r))).length <= X)
    (xB : (cV (vc (.list (.prod .nat .nat)) (den (bdOfT (Found.Pnp3348.GQT n R0 psL fac M kd B bits) (meT (tabE fac M) bits)) r))).length <= X) (xM : Ms <= X)
    (xJ : (den (Found.Pnp3348.GQT n R0 psL fac M kd B bits) r).length <= X)
    (hX : 64 * (X * X) <= V) (h20 : 20 <= V)
    (pN : Nat.le 1 (den (Found.Pnp3348.ffSQT n R0 psL fac M kd B bits) r))
    (hK : forall j, j < (den (Found.Pnp3348.GQT n R0 psL fac M kd B bits) r).length -> Nat.succ (hdL (tlN j (den (Found.Pnp3348.GQT n R0 psL fac M kd B bits) r))).2.1 <= P)
    (hDJ : (dnS (den (bdOfT (Found.Pnp3348.GQT n R0 psL fac M kd B bits) (meT (tabE fac M) bits)) r) 1 (den (Found.Pnp3348.ffSQT n R0 psL fac M kd B bits) r) (den (Found.Pnp3348.GQT n R0 psL fac M kd B bits) r).length).2.1 <= Ms)
    (hNJ : 16 * (dnS (den (bdOfT (Found.Pnp3348.GQT n R0 psL fac M kd B bits) (meT (tabE fac M) bits)) r) 1 (den (Found.Pnp3348.ffSQT n R0 psL fac M kd B bits) r) (den (Found.Pnp3348.GQT n R0 psL fac M kd B bits) r).length).2.2 + 4 <= Ms)
    (hP : LibAccEvalI.sqNat P (LibAccDepth2.depth2 (dnS (den (bdOfT (Found.Pnp3348.GQT n R0 psL fac M kd B bits) (meT (tabE fac M) bits)) r) 1 (den (Found.Pnp3348.ffSQT n R0 psL fac M kd B bits) r) (den (Found.Pnp3348.GQT n R0 psL fac M kd B bits) r).length).2.2) <= Ms) :
    VB V (Found.Pnp3348.ffMsQT n R0 psL fac M kd B bits) r     :=
  Found.Pnp3654.vb_ffMsQ n R0 psL fac M kd B bits r f hb hm Ms V P X Mb (maxEF fac f) h3 h8 hS h3M
    (glStat_comp (den n r) R0 (den psL r) fac f (den kd r) (den B r) _ hR hc hkd hps hBf hRB hB1 _)
    hG hE hN hb3 hb8 h8M hEM hout hall h1 xG xB xM xJ hX h20 pN hK hDJ hNJ hP

end Found.Pnp3655

#print axioms Found.Pnp3655.glStat_comp
#print axioms Found.Pnp3655.vb_ffMsC
