/-
  lib/acc/AccMixedMaj.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, composite m): the SYM gate over AND
  gates for product seeds. For a layered circuit Gl with layers of possibly different primes and per-layer lists Vs of
  seed tuples in range (TupB of the layer: PerL (tupQ Gl) Vs) with few bad tuples (LayBad), every product seed list is
  in range (inP_perS), so the static bounds bdOf hold (AccMajFinal.bdOK_gl), more than half are good (prod_maj), and
      majZ #ss (nest ms (#true ANDs of symS at x)) = output bit      (maj_mixed).
    tupQ, inP_perS       the per-layer range conditions give InP
    good_half            #ss < 2 · #good from prod_maj
    maj_mixed            the SYM gate over AND gates, mixed primes, product seeds
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccProdBad

namespace LibAccMixedMaj
open LibMod LibInt LibZp LibAccMultilin LibAccBMod LibAccEvalI LibAccGateI LibAccLayerC LibAccDepthSeed LibAccFold2
  LibAccDepthBd LibAccFoldA LibAccTopMajC LibAccShortSize LibAccGoodMajor LibAccFqRounds LibAccSumFold LibAccTopMaj
  LibAccTopOne LibAccSumMaj LibAccSumSym LibAccProdBad LibAccMajShort LibAccTopMajS LibAccGoodSeed LibAccMajFinal
  LibAccPolAnd LibAccSmallBias

/-- the range condition of each layer's seed tuples. -/
def tupQ : GL → List (List (List Nat) → Prop)
  | [] => []
  | (_, k, n, t) :: Gl => TupB (k + 1) n t :: tupQ Gl

theorem inP_perS (v : List Bool) : ∀ (Gl : GL) (σ : List (List (List Nat))), PerS (tupQ Gl) σ → InP (lbs v Gl) σ
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | (_, _, _, _) :: Gl, _ :: σ, ⟨h1, h2⟩ => ⟨h1, inP_perS v Gl σ h2⟩

theorem lenS_cntL {α : Type} : ∀ l : List α, lenS l = cntL l
  | [] => rfl
  | _ :: l => by show lenS l + 1 = 1 + sumS (fun _ => 1) l; rw [lenS_cntL l, Nat.add_comm]; rfl

theorem good_half (v : List Bool) (Gl : GL) (Vs : List (List (List (List Nat)))) (hG : 1 ≤ Gl.length)
    (hL : LayBad v Gl.length Gl Vs) :
    lenS (prodL' Vs) < 2 * goodC (fun σ => decide (badS (lbs v Gl) σ = 0)) (prodL' Vs) := by
  have h1 := good_count (badS (lbs v Gl)) (prodL' Vs)
  have h2 := prod_maj v Gl Vs hG hL
  rw [← lenS_cntL] at h2
  exact half_of h1 h2

/-- **The SYM gate over AND gates for product seeds, mixed primes.** -/
theorem maj_mixed (n : Nat) (x : Nat → Bool) (gs : List LG) (k nn t : Nat) (Gl : GL) (E : Nat)
    (hS : StatOK ((gs, k, nn, t) :: Gl)) (hGS : GLStat E ((gs, k, nn, t) :: Gl)) (w : Nat)
    (Vs : List (List (List (List Nat)))) (hP : PerL (tupQ ((gs, k, nn, t) :: Gl)) Vs)
    (hL : LayBad (varL n x) (Gl.length + 1) ((gs, k, nn, t) :: Gl) Vs) :
    majZ (lenS (prodL' Vs)) (nest (msOf ((gs, k, nn, t) :: Gl) (bdOf E ((gs, k, nn, t) :: Gl)) 1 (lenS (prodL' Vs)))
      (Int.ofNat (cntA (nthB (varL n x)) (symS gs k nn t Gl (bdOf E ((gs, k, nn, t) :: Gl)) w (prodL' Vs))))) =
      nthB (valsG (varL n x) ((gs, k, nn, t) :: Gl)) w := by
  have hA := allP_prod _ Vs hP
  have hB : AllP (fun σ => BdOK (layT ((gs, k, nn, t) :: Gl) σ) (bdOf E ((gs, k, nn, t) :: Gl))) (prodL' Vs) :=
    allP_restrict _ _ hA _ (fun σ h => bdOK_gl (varL n x) E _ σ hGS (inP_perS (varL n x) _ σ h))
  exact sym_mixed n x gs k nn t Gl _ hS w (prodL' Vs) hB
    (good_half (varL n x) ((gs, k, nn, t) :: Gl) Vs (Nat.succ_le_succ (Nat.zero_le _)) hL)

end LibAccMixedMaj

#print axioms LibAccMixedMaj.inP_perS
#print axioms LibAccMixedMaj.lenS_cntL
#print axioms LibAccMixedMaj.good_half
#print axioms LibAccMixedMaj.maj_mixed
