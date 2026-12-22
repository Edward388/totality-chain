/-
  lib/acc/AccFieldCost36.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), M4 count F36: the uniform layer
  bounds (AccSatCostB15) and the static cost bound of the counted LF (AccSatCostB20) redone with the degree forms of
  AccFieldCost35. With primes ≤ K, fan-in ≤ B, rounds ≤ T, MOD exponents ≤ E:
      gAu' K B T E = (1 + (2B+1)^K)^T + (1 + (1 + (B+1)^K)^T) + (1 + (1 + ((B+1)^((K+1)^E))^K)^E) + 1
      gWu' K T E   = T·K + E·(K·(K+1)^E) + 1         (no fan-in)
  gA'_le, gW'_le bound the per-gate forms; gQ_stat', gok_stat', gok_prod' give the GOK hypothesis with
  a = gAu'·2^gWu', W = gWu'; lfC_stat' is lfC_stat with these — every factor polynomial in B for fixed K, T, E.
    pp_base, gAu', gWu', gA'_le, gW'_le, gQ_stat', gok_stat', gok_prod', lfC_stat'
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFieldCost35

namespace LibAccFieldCost36
open LibAccGateI LibAccSatCostB1 LibAccSatCostB11 LibAccSatCostB12 LibAccSatCostB14 LibAccSatCostB15 LibAccSatCostB16
  LibAccSatCostB18 LibAccSatCostB19 LibAccSatCostB20 LibAccLayerC LibAccDepthBd LibAccDepthSeed LibAccTopMajC LibAccTopMajS
  LibAccFold2 LibAccProdBad LibAccMixedField LibAccMixedMaj LibAccMajFinal LibAccGoodSeed LibAccLayerDeg LibAccGatePolL
  LibAccSatCostB7 LibAccSatCostB8 LibAccLucasB LibAccFieldCost34 LibAccFieldCost35

theorem pp_base {p q : Nat} (h : p ≤ q) : ∀ j, pp p j ≤ pp q j
  | 0 => Nat.le_refl 1
  | j + 1 => Nat.mul_le_mul h (pp_base h j)

def gAu' (K B T E : Nat) : Nat :=
  (1 + (2 * B + 1) ^ K) ^ T + (1 + (1 + (B + 1) ^ K) ^ T) + (1 + (1 + ((B + 1) ^ pp (K + 1) E) ^ K) ^ E) + 1
def gWu' (K T E : Nat) : Nat := T * K + E * (K * pp (K + 1) E) + 1

theorem gA'_le (k n t e K B T E : Nat) (hk : k ≤ K) (hn : n ≤ B) (ht : t ≤ T) (he : e ≤ E) :
    gA' k n t e ≤ gAu' K B T E := by
  have h1 : (1 + (2 * n) ^ k) ^ t ≤ (1 + (2 * B + 1) ^ K) ^ T := by
    have hb : (2 * n) ^ k ≤ (2 * B + 1) ^ K :=
      Nat.le_trans (pow_base (Nat.le_succ_of_le (Nat.mul_le_mul_left 2 hn)) k)
        (pow_mono_e (Nat.le_add_left 1 _) hk)
    exact pow_both (Nat.le_add_right 1 _) (Nat.add_le_add_left hb 1) ht
  have h2 : (1 + n ^ k) ^ t ≤ (1 + (B + 1) ^ K) ^ T := by
    have hb : n ^ k ≤ (B + 1) ^ K :=
      Nat.le_trans (pow_base (Nat.le_succ_of_le hn) k) (pow_mono_e (Nat.le_add_left 1 _) hk)
    exact pow_both (Nat.le_add_right 1 _) (Nat.add_le_add_left hb 1) ht
  have h3 : (1 + ((n + 1) ^ pp (k + 1) e) ^ k) ^ e ≤ (1 + ((B + 1) ^ pp (K + 1) E) ^ K) ^ E := by
    have hp : pp (k + 1) e ≤ pp (K + 1) E :=
      Nat.le_trans (pp_base (Nat.succ_le_succ hk) e) (pp_mono (K + 1) (Nat.le_add_left 1 K) he)
    have hq : (n + 1) ^ pp (k + 1) e ≤ (B + 1) ^ pp (K + 1) E :=
      pow_both (Nat.le_add_left 1 n) (Nat.succ_le_succ hn) hp
    have hr : ((n + 1) ^ pp (k + 1) e) ^ k ≤ ((B + 1) ^ pp (K + 1) E) ^ K :=
      pow_both (pow_ge1 (Nat.le_add_left 1 n) _) hq hk
    exact pow_both (Nat.le_add_right 1 _) (Nat.add_le_add_left hr 1) he
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add h1 (Nat.add_le_add_left h2 1)) (Nat.add_le_add_left h3 1)) 1

theorem gW'_le (k t e K T E : Nat) (hk : k ≤ K) (ht : t ≤ T) (he : e ≤ E) : gW' k t e ≤ gWu' K T E :=
  Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul ht hk)
    (Nat.mul_le_mul he (Nat.mul_le_mul hk (Nat.le_trans (pp_base (Nat.succ_le_succ hk) e)
      (pp_mono (K + 1) (Nat.le_add_left 1 K) he))))) 1

theorem gQ_stat' (K B T E k n t : Nat) (gs : List LG) (s : List (List Nat)) (hk : k ≤ K) (hn : n ≤ B) (ht : t ≤ T)
    (hs : s.length = t) (hg : ∀ i g, nthL gs i = some g → g.2.length ≤ n ∧ ∀ p e, g.1 = GK.modK p e → e ≤ E)
    (i : Nat) : nT (gQ k gs s i) ≤ gAu' K B T E * 2 ^ gWu' K T E ∧ WdLe (gWu' K T E) (gQ k gs s i) := by
  unfold gQ
  cases hi : nthL gs i with
  | none => exact ⟨Nat.zero_le _, trivial⟩
  | some g =>
    have hok := hg i g hi
    have h := gatePol_le' k g s E hok.2
    have hT : s.length ≤ T := by rw [hs]; exact ht
    have hA := gA'_le k g.2.length s.length E K B T E hk (Nat.le_trans hok.1 hn) hT (Nat.le_refl E)
    have hW := gW'_le k s.length E K T E hk hT (Nat.le_refl E)
    exact ⟨Nat.le_trans h.1 (Nat.mul_le_mul hA (LibAccSatCostB8.pow_mono_e (by decide) hW)),
      LibAccSatCostB9.wd_mono _ _ _ hW h.2⟩

theorem gok_stat' (K B T E : Nat) : ∀ (Gl : GL) (σ : Sig), GLStat E Gl → GLK K B T Gl → PerS (tupQ Gl) σ →
    GOK (gAu' K B T E * 2 ^ gWu' K T E) (gWu' K T E) (layT Gl σ)
  | [], _, _, _, _ => trivial
  | (gs, k, n, t) :: Gl, σ, ⟨⟨_, _, hg⟩, hS⟩, ⟨⟨hk, hn, ht⟩, hK⟩, hP => by
    match σ, hP with
    | s :: ss, ⟨h1, h2⟩ =>
      exact ⟨gQ_stat' K B T E k n t gs s hk hn ht (tup_len (k + 1) n t s h1) hg, gok_stat' K B T E Gl ss hS hK h2⟩

theorem gok_prod' (K B T E : Nat) (Fs : Nat → List (List (List Nat))) (Gl : GL) (hS : GLStat E Gl) (hK : GLK K B T Gl)
    (hR : RangeOK Fs Gl) :
    AllS (fun σ => GOK (gAu' K B T E * 2 ^ gWu' K T E) (gWu' K T E) (layT Gl σ)) (prodL' (vecsOf Fs Gl)) :=
  allS_of_allP _ _ (allP_restrict _ _ (allP_prod (tupQ Gl) (vecsOf Fs Gl) (perL_vecsOf Fs Gl hR)) _
    (fun σ h => gok_stat' K B T E Gl σ hS hK h))


theorem lfC_stat' (K B T E : Nat) (Fs : Nat → List (List (List Nat))) (gs : List LG) (k n t : Nat) (Gl : GL) (w : Nat)
    (hS : GLStat E ((gs, k, n, t) :: Gl)) (hK : GLK K B T ((gs, k, n, t) :: Gl)) (hR : RangeOK Fs ((gs, k, n, t) :: Gl))
    (hV : AllPos (vecsOf Fs ((gs, k, n, t) :: Gl))) :
    (lfC gs k n t Gl (bdOf E ((gs, k, n, t) :: Gl)) w (vecsOf Fs ((gs, k, n, t) :: Gl))).2 ≤
      2 * ((vecsOf Fs ((gs, k, n, t) :: Gl)).length + 1) * prodN (vecsOf Fs ((gs, k, n, t) :: Gl)) +
      (LibAccTopOne.lenS (prodL' (vecsOf Fs ((gs, k, n, t) :: Gl))) *
          FC (gAu' K B T E * 2 ^ gWu' K T E) (gWu' K T E)
            (shL ((gs, k, n, t) :: Gl) (bdOf E ((gs, k, n, t) :: Gl)) 1 (LibAccTopOne.lenS (prodL' (vecsOf Fs ((gs, k, n, t) :: Gl))))) 1 1 +
        LibAccTopOne.lenS (prodL' (vecsOf Fs ((gs, k, n, t) :: Gl))) *
          FT (gAu' K B T E * 2 ^ gWu' K T E) (gWu' K T E)
            (shL ((gs, k, n, t) :: Gl) (bdOf E ((gs, k, n, t) :: Gl)) 1 (LibAccTopOne.lenS (prodL' (vecsOf Fs ((gs, k, n, t) :: Gl))))) 1 1 +
        (3 * (topQ Gl (bdOf E ((gs, k, n, t) :: Gl)) k (prodL' (vecsOf Fs ((gs, k, n, t) :: Gl))) - 1) + 5) *
          (LibAccTopOne.lenS (prodL' (vecsOf Fs ((gs, k, n, t) :: Gl))) *
            (DNfun2 (layT ((gs, k, n, t) :: Gl) []) (bdOf E ((gs, k, n, t) :: Gl)) 1
              (LibAccTopOne.lenS (prodL' (vecsOf Fs ((gs, k, n, t) :: Gl))))).2)) :=
  lfC_le _ _ (Nat.mul_le_mul (Nat.le_add_left 1 _) (LibAccSatCostB8.pow_ge1 (by decide) _)) gs k n t Gl _ w _ hV
    (gok_prod' K B T E Fs _ hS hK hR) (bd_prod E Fs _ hS hR)


end LibAccFieldCost36

#print axioms LibAccFieldCost36.pp_base
#print axioms LibAccFieldCost36.gA'_le
#print axioms LibAccFieldCost36.gW'_le
#print axioms LibAccFieldCost36.gQ_stat'
#print axioms LibAccFieldCost36.gok_stat'
#print axioms LibAccFieldCost36.gok_prod'
#print axioms LibAccFieldCost36.lfC_stat'
