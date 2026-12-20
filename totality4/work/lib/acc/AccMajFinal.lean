/-
  lib/acc/AccMajFinal.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, S1 + S2 of window 5): acc_majority
  without the BdOK hypothesis. The layer bounds are window 5's (E_l, (8 B p_l)^E_l) with E_l = max (t k_l, dE k_l E, 1),
  E = maxEF fac f, B the fan-in bound and seed length; at every enumerated seed list each layer's seed tuple has length
  t and entries ≤ k_l, every gate of toLC reads at most B wires and every modK exponent is at most E, so BdOK holds.
    bdOf, GLStat, bdOK_gl         per-layer bounds and their proof from static data
    glStat_glOf                   the static data of toLC's layers
    acc_majority_full             evA x f = majZ #Seeds (Σ_σ [xb (h_σ (P_σ (emb x))) flag]) for every x
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccLayerNormP

namespace LibAccMajFinal
open Found.Pnp815 LibMod LibZp LibAccMultilin LibAccRSCount LibAccGoodSeed LibAccGoodMajor LibAccTopMaj LibAccTopMajS
  LibAccLayerC LibAccTimedSlots LibAccPrimeList LibAccToLC LibAccToLCShape LibAccCertPos LibAccDepthSeed LibAccDepthBd
  LibAccTopMajC LibAccGateRare LibAccSeedPrefix LibAccToLCGL LibAccLayerDeg LibAccLayerNorm LibAccLayerNormP

/-- window 5's layer bounds, top first. -/
def bdOf (E : Nat) : GL → List (Nat × Nat)
  | [] => []
  | (_, k, n, t) :: Gl => (Eb k t E, BP n k t E) :: bdOf E Gl

/-- static data of every layer: k ≥ 1, n ≥ 1, every gate reads ≤ n wires, every modK exponent ≤ E. -/
def GLStat (E : Nat) : GL → Prop
  | [] => True
  | (gs, k, n, _) :: Gl => (1 ≤ k ∧ 1 ≤ n ∧ ∀ i g, nthL gs i = some g →
      g.2.length ≤ n ∧ ∀ p e, g.1 = GK.modK p e → e ≤ E) ∧ GLStat E Gl

/-- **BdOK at every enumerated seed list.** -/
theorem bdOK_gl (v : List Bool) (E : Nat) : ∀ (Gl : GL) (σ : List (List (List Nat))), GLStat E Gl →
    InP (lbs v Gl) σ → BdOK (layT Gl σ) (bdOf E Gl)
  | [], _, _, _ => trivial
  | (gs, k, n, t) :: Gl, σ, ⟨⟨hk, hn, hg⟩, hS⟩, hI => by
    match σ, hI with
    | s :: ss, ⟨h1, h2⟩ =>
      exact ⟨layer_bdP n k t E hn hk gs s (tup_len (k + 1) n t s h1) (ent_tup k n t s h1) hg,
        bdOK_gl v E Gl ss hS h2⟩

theorem allSl_varSlots (B : Nat) : ∀ n, AllSl (fun s => s.2.2.length ≤ B) (varSlots n)
  | 0 => allSl_nil _
  | n + 1 => allSl_app _ _ _ (allSl_varSlots B n) (allSl_single _ _ (Nat.zero_le B))

theorem gateAt_len (B l j : Nat) (s : Slot) (hB : 1 ≤ B) (hs : s.2.2.length ≤ B) : (gateAt l j s).2.length ≤ B := by
  show (match Nat.beq s.1 l with | true => s.2 | false => (GK.passK, [(j, false)])).2.length ≤ B
  cases Nat.beq s.1 l with
  | true => exact hs
  | false => exact hB

theorem glStat_glOf (S : List Slot) (R : Nat) (ps : List Nat) (kd B t E : Nat) (hkd : 1 ≤ kd ∧ Prime1 kd)
    (hps : ∀ i, i < R → 1 ≤ nthD ps i ∧ Prime1 (nthD ps i)) (hB : 1 ≤ B)
    (hW : AllSl (fun s => s.2.2.length ≤ B) S)
    (hE : ∀ l j p e, j < S.length → (gateAt l j (nthS S j)).1 = GK.modK p e → e ≤ E) :
    ∀ L, GLStat E (glOf S R ps kd B t L)
  | 0 => trivial
  | L + 1 => by
    refine ⟨⟨(kAt_ok R ps kd hkd hps (L + 1)).1, hB, fun j g hj => ?_⟩, glStat_glOf S R ps kd B t E hkd hps hB hW hE L⟩
    match nthL_layerAux (L + 1) S 0 j g hj with
    | ⟨h1, h2⟩ =>
      rw [h2, Nat.zero_add]
      exact ⟨gateAt_len B (L + 1) j _ hB (hW j h1), fun p e he => hE (L + 1) j p e h1 he⟩

/-- **S1 + S2, no further hypotheses on the seeds:** an ACC0 formula f with certificates equals, at every input x,
    the top majority over all seed lists of the folded polynomials P_σ read through h_σ, with window 5's layer bounds. -/
theorem acc_majority_full (n R : Nat) (ps : List Nat) (fac : Nat → List (Nat × Nat)) (f : AF) (kd B t : Nat)
    (x : Nat → Bool)
    (hR : ps.length ≤ R) (hv : VarsOK n f) (hc : ModsOK (CertP ps fac) f)
    (hkd : 1 ≤ kd ∧ Prime1 kd) (hps : ∀ i, i < R → 1 ≤ nthD ps i ∧ Prime1 (nthD ps i))
    (hB : fanA f ≤ B) (hRB : R ≤ B) (hB1 : 1 ≤ B)
    (hs : 2 * ((R + 1) * dpA f) * (toSlots n R ps fac f).length < 2 ^ t) :
    evA x f = majZ (totP (lbs (varL n x) (glOf (toSlots n R ps fac f) R ps kd B t ((R + 1) * dpA f))))
      (Int.ofNat (cntP (lbs (varL n x) (glOf (toSlots n R ps fac f) R ps kd B t ((R + 1) * dpA f)))
        (fun σ => bv (outS n (glOf (toSlots n R ps fac f) R ps kd B t ((R + 1) * dpA f))
          (bdOf (maxEF fac f) (glOf (toSlots n R ps fac f) R ps kd B t ((R + 1) * dpA f)))
          (compF R ps fac f n).2 x σ)))) := by
  have hcOK : ModsOK (CertOK ps fac) f := mods_mono _ _ (fun _ h => h.1) f hc
  have hW : AllSl (fun s => s.2.2.length ≤ B) (toSlots n R ps fac f) :=
    allSl_app _ _ _ (allSl_varSlots B n)
      (fanin_F R ps fac f n B hB hRB (mods_mono _ _ (certP_pieces ps fac R hR) f hc))
  have hE : ∀ l j p e, j < (toSlots n R ps fac f).length →
      (gateAt l j (nthS (toSlots n R ps fac f) j)).1 = GK.modK p e → e ≤ maxEF fac f := fun l j p e hj hg =>
    match layer_prime n R ps fac f hR hcOK l j p e hj hg with
    | ⟨_, _, _, _, _, h⟩ => h
  have hG := glStat_glOf (toSlots n R ps fac f) R ps kd B t (maxEF fac f) hkd hps hB1 hW hE ((R + 1) * dpA f)
  exact acc_majority n R ps fac f kd B t _ x hR hv hc hkd hps hB hRB hs
    (fun σ hσ => bdOK_gl (varL n x) (maxEF fac f) _ σ hG hσ)

end LibAccMajFinal

#print axioms LibAccMajFinal.bdOK_gl
#print axioms LibAccMajFinal.allSl_varSlots
#print axioms LibAccMajFinal.gateAt_len
#print axioms LibAccMajFinal.glStat_glOf
#print axioms LibAccMajFinal.acc_majority_full
