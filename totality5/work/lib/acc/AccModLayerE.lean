/-
  lib/acc/AccModLayerE.lean — T46 shared library, ACC0 groundwork (P vs NP step 3): a SYM∘MOD_(p^e)∘AND circuit evaluated
  on all 2^n inputs by one zeta table (lib/acc/AccModLayer for e = 1). Each MOD p^e gate is its polynomial
  (lib/acc/AccModPeP); the sum is (number of true MOD p^e gates) + T·p^(2^j).
    layerE n k e j gs    Σ over gates of modPeP n ms k j e
    cntE n x k e gs      number of MOD p^e gates true at x
    layerE_value         ∃ T, value at x = cntE + T · p^(2^j)
    layerE_vals          for g with g (B + T·M) = h B (B < M) and cntE < M: entry x of valsP is h (cntE)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccModPeP
import lib.acc.AccModLayer

namespace LibAccModLayerE
open LibMod LibInt LibZp LibAccMultilin LibAccModAmp LibAccFermatInd LibAccLucasB LibAccGatePoly LibAccModPeP
  LibAccZeta LibAccSymAnd LibAccZetaT LibAccPolyZeta LibAccModLayer

def layerE (n k e j : Nat) : List (List Nat) → PolM
  | [] => []
  | ms :: gs => modPeP n ms k j e ++ layerE n k e j gs

def cntE (n x k e : Nat) : List (List Nat) → Nat
  | [] => 0
  | ms :: gs => bI (modB (pp (k + 1) e) (cntN n x ms)) + cntE n x k e gs

/-- **The layer polynomial is the number of true MOD p^e gates plus a multiple of p^(2^j).** -/
theorem layerE_value {k : Nat} (hk : 1 ≤ k) (hq : Prime1 k) (n e j x : Nat) : ∀ gs : List (List Nat),
    ∃ T : Int, evalM n x (layerE n k e j gs) = Int.ofNat (cntE n x k e gs) + T * sqN (Int.ofNat (k + 1)) j
  | [] => ⟨0, by show (0 : Int) = 0 + 0 * _; lib_int⟩
  | ms :: gs =>
    match modPeP_spec hk hq n ms j x e, layerE_value hk hq n e j x gs with
    | ⟨t, ht⟩, ⟨T, hT⟩ => ⟨t + T, by
        show evalM n x (modPeP n ms k j e ++ layerE n k e j gs) = Int.ofNat (bI (modB (pp (k + 1) e) (cntN n x ms)) + cntE n x k e gs) + _
        rw [evalM_app, ht, hT]
        show _ = Int.ofNat (bI (modB (pp (k + 1) e) (cntN n x ms))) + Int.ofNat (cntE n x k e gs) + _
        generalize Int.ofNat (bI (modB (pp (k + 1) e) (cntN n x ms))) = a; generalize Int.ofNat (cntE n x k e gs) = b
        generalize sqN (Int.ofNat (k + 1)) j = M; lib_int⟩

/-- **SYM∘MOD_(p^e)∘AND on all inputs from one table.** -/
theorem layerE_vals {k : Nat} (hk : 1 ≤ k) (hq : Prime1 k) (n e j : Nat) (gs : List (List Nat))
    (hm : AllLtP (p2 n) (layerE n k e j gs)) (m : Nat) (hM : sqN (Int.ofNat (k + 1)) j = Int.ofNat m)
    (g : Int → Bool) (h : Nat → Bool) (hg : ∀ B T, B < m → g (Int.ofNat B + T * Int.ofNat m) = h B)
    (x : Nat) (hx : x < p2 n) (hc : cntE n x k e gs < m) :
    nthB (valsP n (layerE n k e j gs) g) x = h (cntE n x k e gs) := by
  rw [valsP_spec n _ g hm x hx]
  match layerE_value hk hq n e j x gs with
  | ⟨T, hT⟩ => rw [hT, hM]; exact hg _ T hc

end LibAccModLayerE

#print axioms LibAccModLayerE.layerE
#print axioms LibAccModLayerE.cntE
#print axioms LibAccModLayerE.layerE_value
#print axioms LibAccModLayerE.layerE_vals
