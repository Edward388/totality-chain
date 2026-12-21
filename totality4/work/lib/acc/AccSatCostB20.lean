/-
  lib/acc/AccSatCostB20.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), window 5 request M4 (2026-12-20 09:06),
  twentieth piece of the counted build (AccSatCostB): the hypotheses of the counted LF (AccSatCostB19) at every product seed
  list, discharged from layer statistics. With GLStat E Gl (AccMajFinal), primes ≤ K, fan-in ≤ B and rounds ≤ T in every
  layer (GLK), and seed tables in range (RangeOK, AccMixedField):
    allS_of_allP          conversion between the two list predicates
    gQ_stat               every gate polynomial of a layer meets the uniform bound of AccSatCostB15
    gok_stat              GOK (gAu·2^gWu) gWu (layT Gl σ) for every σ with PerS (tupQ Gl) σ
    gok_prod, bd_prod     GOK and BdOK at every σ in prodL' (vecsOf Fs Gl)
    lfC_stat              the cost bound of lfC with only static hypotheses
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSatCostB19

namespace LibAccSatCostB20
open LibAccGateI LibAccSatCostB1 LibAccSatCostB11 LibAccSatCostB12 LibAccSatCostB14 LibAccSatCostB15 LibAccSatCostB16
  LibAccSatCostB18 LibAccSatCostB19 LibAccLayerC LibAccDepthBd LibAccDepthSeed LibAccTopMajC LibAccTopMajS LibAccFold2
  LibAccProdBad LibAccMixedField LibAccMixedMaj LibAccMajFinal LibAccGoodSeed LibAccLayerDeg LibAccGatePolL LibAccSatCostB7

theorem allS_of_allP (P : Sig → Prop) : ∀ l : List Sig, LibAccShortSize.AllP P l → AllS P l
  | [], _ => trivial
  | _ :: l, ⟨h1, h2⟩ => ⟨h1, allS_of_allP P l h2⟩

/-- primes ≤ K, fan-in ≤ B, rounds ≤ T in every layer. -/
def GLK (K B T : Nat) : GL → Prop
  | [] => True
  | (_, k, n, t) :: Gl => (k ≤ K ∧ n ≤ B ∧ t ≤ T) ∧ GLK K B T Gl

theorem gQ_stat (K B T E k n t : Nat) (gs : List LG) (s : List (List Nat)) (hk : k ≤ K) (hn : n ≤ B) (ht : t ≤ T)
    (hs : s.length = t) (hg : ∀ i g, nthL gs i = some g → g.2.length ≤ n ∧ ∀ p e, g.1 = GK.modK p e → e ≤ E)
    (i : Nat) : nT (gQ k gs s i) ≤ gAu K B T E * 2 ^ gWu K B T E ∧ WdLe (gWu K B T E) (gQ k gs s i) := by
  unfold gQ
  cases hi : nthL gs i with
  | none => exact ⟨Nat.zero_le _, trivial⟩
  | some g =>
    have hok := hg i g hi
    have h := gatePol_le k g s E hok.2
    have hT : s.length ≤ T := by rw [hs]; exact ht
    have hA := gA_le k g.2.length s.length E K B T E hk (Nat.le_trans hok.1 hn) hT (Nat.le_refl E)
    have hW := gW_le k g.2.length s.length E K B T E hk (Nat.le_trans hok.1 hn) hT (Nat.le_refl E)
    exact ⟨Nat.le_trans h.1 (Nat.mul_le_mul hA (LibAccSatCostB8.pow_mono_e (by decide) hW)),
      LibAccSatCostB9.wd_mono _ _ _ hW h.2⟩

theorem gok_stat (K B T E : Nat) : ∀ (Gl : GL) (σ : Sig), GLStat E Gl → GLK K B T Gl → PerS (tupQ Gl) σ →
    GOK (gAu K B T E * 2 ^ gWu K B T E) (gWu K B T E) (layT Gl σ)
  | [], _, _, _, _ => trivial
  | (gs, k, n, t) :: Gl, σ, ⟨⟨_, _, hg⟩, hS⟩, ⟨⟨hk, hn, ht⟩, hK⟩, hP => by
    match σ, hP with
    | s :: ss, ⟨h1, h2⟩ =>
      exact ⟨gQ_stat K B T E k n t gs s hk hn ht (tup_len (k + 1) n t s h1) hg, gok_stat K B T E Gl ss hS hK h2⟩

theorem gok_prod (K B T E : Nat) (Fs : Nat → List (List (List Nat))) (Gl : GL) (hS : GLStat E Gl) (hK : GLK K B T Gl)
    (hR : RangeOK Fs Gl) :
    AllS (fun σ => GOK (gAu K B T E * 2 ^ gWu K B T E) (gWu K B T E) (layT Gl σ)) (prodL' (vecsOf Fs Gl)) :=
  allS_of_allP _ _ (allP_restrict _ _ (allP_prod (tupQ Gl) (vecsOf Fs Gl) (perL_vecsOf Fs Gl hR)) _
    (fun σ h => gok_stat K B T E Gl σ hS hK h))

theorem bd_prod (E : Nat) (Fs : Nat → List (List (List Nat))) (Gl : GL) (hS : GLStat E Gl) (hR : RangeOK Fs Gl) :
    AllS (fun σ => BdOK (layT Gl σ) (bdOf E Gl)) (prodL' (vecsOf Fs Gl)) :=
  allS_of_allP _ _ (allP_restrict _ _ (allP_prod (tupQ Gl) (vecsOf Fs Gl) (perL_vecsOf Fs Gl hR)) _
    (fun σ h => bdOK_gl [] E Gl σ hS (inP_perS [] Gl σ h)))

/-- **Cost of LF from static hypotheses.** -/
theorem lfC_stat (K B T E : Nat) (Fs : Nat → List (List (List Nat))) (gs : List LG) (k n t : Nat) (Gl : GL) (w : Nat)
    (hS : GLStat E ((gs, k, n, t) :: Gl)) (hK : GLK K B T ((gs, k, n, t) :: Gl)) (hR : RangeOK Fs ((gs, k, n, t) :: Gl))
    (hV : AllPos (vecsOf Fs ((gs, k, n, t) :: Gl))) :
    (lfC gs k n t Gl (bdOf E ((gs, k, n, t) :: Gl)) w (vecsOf Fs ((gs, k, n, t) :: Gl))).2 ≤
      2 * ((vecsOf Fs ((gs, k, n, t) :: Gl)).length + 1) * prodN (vecsOf Fs ((gs, k, n, t) :: Gl)) +
      (LibAccTopOne.lenS (prodL' (vecsOf Fs ((gs, k, n, t) :: Gl))) *
          FC (gAu K B T E * 2 ^ gWu K B T E) (gWu K B T E)
            (shL ((gs, k, n, t) :: Gl) (bdOf E ((gs, k, n, t) :: Gl)) 1 (LibAccTopOne.lenS (prodL' (vecsOf Fs ((gs, k, n, t) :: Gl))))) 1 1 +
        LibAccTopOne.lenS (prodL' (vecsOf Fs ((gs, k, n, t) :: Gl))) *
          FT (gAu K B T E * 2 ^ gWu K B T E) (gWu K B T E)
            (shL ((gs, k, n, t) :: Gl) (bdOf E ((gs, k, n, t) :: Gl)) 1 (LibAccTopOne.lenS (prodL' (vecsOf Fs ((gs, k, n, t) :: Gl))))) 1 1 +
        (3 * (topQ Gl (bdOf E ((gs, k, n, t) :: Gl)) k (prodL' (vecsOf Fs ((gs, k, n, t) :: Gl))) - 1) + 5) *
          (LibAccTopOne.lenS (prodL' (vecsOf Fs ((gs, k, n, t) :: Gl))) *
            (DNfun2 (layT ((gs, k, n, t) :: Gl) []) (bdOf E ((gs, k, n, t) :: Gl)) 1
              (LibAccTopOne.lenS (prodL' (vecsOf Fs ((gs, k, n, t) :: Gl))))).2)) :=
  lfC_le _ _ (Nat.mul_le_mul (Nat.le_add_left 1 _) (LibAccSatCostB8.pow_ge1 (by decide) _)) gs k n t Gl _ w _ hV
    (gok_prod K B T E Fs _ hS hK hR) (bd_prod E Fs _ hS hR)

end LibAccSatCostB20

#print axioms LibAccSatCostB20.allS_of_allP
#print axioms LibAccSatCostB20.gQ_stat
#print axioms LibAccSatCostB20.gok_stat
#print axioms LibAccSatCostB20.gok_prod
#print axioms LibAccSatCostB20.bd_prod
#print axioms LibAccSatCostB20.lfC_stat
