/-
  lib/acc/AccModLayer.lean — T46 shared library, ACC0 groundwork (P vs NP step 3): a SYM∘MOD_p∘AND circuit evaluated
  on all 2^n inputs by one zeta table. Each MOD p gate (over AND gates = bit masks) becomes its amplified polynomial
  (lib/acc/AccGatePoly); the sum of these polynomials has value (number of true MOD gates) + T·p^(2^j)
  (lib/acc/AccReadOff); a symmetric gate g that only reads the residue below p^(2^j) then sees the count.
    layerP n gs k j      Σ over gates of gateP n ms k j (concatenation)
    cntG n x gs k        number of MOD (k+1) gates true at x
    layer_value          ∃ T, evalM (layerP) at x = cntG + T · p^(2^j)
    layer_vals           for g with g (B + T·M) = h B (B < M) and cntG < M: entry x of valsP (layerP) g is h (cntG)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccPolyZeta
import lib.acc.AccGatePoly
import lib.acc.AccReadOff

namespace LibAccModLayer
open LibMod LibInt LibAccMultilin LibAccModAmp LibAccFermatInd LibAccGatePoly LibAccReadOff LibAccZeta LibAccSymAnd
  LibAccZetaT LibAccPolyZeta

def layerP (n : Nat) (k j : Nat) : List (List Nat) → PolM
  | [] => []
  | ms :: gs => gateP n ms k j ++ layerP n k j gs

def cntG (n x k : Nat) : List (List Nat) → Nat
  | [] => 0
  | ms :: gs => bI (modB (k + 1) (cntN n x ms)) + cntG n x k gs

/-- **The layer polynomial is the number of true MOD gates plus a multiple of p^(2^j).** -/
theorem layer_value {k : Nat} (hk : 1 ≤ k) (hq : LibZp.Prime1 k) (n j x : Nat) : ∀ gs : List (List Nat),
    ∃ T : Int, evalM n x (layerP n k j gs) = Int.ofNat (cntG n x k gs) + T * sqN (Int.ofNat (k + 1)) j
  | [] => ⟨0, by show (0 : Int) = 0 + 0 * _; lib_int⟩
  | ms :: gs =>
    match gateP_spec hk hq n ms j x, layer_value hk hq n j x gs with
    | ⟨t, ht⟩, ⟨T, hT⟩ => ⟨t + T, by
        show evalM n x (gateP n ms k j ++ layerP n k j gs) = Int.ofNat (bI (modB (k + 1) (cntN n x ms)) + cntG n x k gs) + _
        rw [evalM_app, ht, hT]
        show _ = Int.ofNat (bI (modB (k + 1) (cntN n x ms))) + Int.ofNat (cntG n x k gs) + _
        generalize Int.ofNat (bI (modB (k + 1) (cntN n x ms))) = a; generalize Int.ofNat (cntG n x k gs) = b
        generalize sqN (Int.ofNat (k + 1)) j = M; lib_int⟩

theorem allLtP_app (B : Nat) : ∀ P Q : PolM, AllLtP B P → AllLtP B Q → AllLtP B (P ++ Q)
  | [], _, _, hQ => hQ
  | _ :: P, Q, hP, hQ => ⟨hP.1, allLtP_app B P Q hP.2 hQ⟩

/-- **SYM∘MOD_p∘AND on all inputs from one table.** -/
theorem layer_vals {k : Nat} (hk : 1 ≤ k) (hq : LibZp.Prime1 k) (n j : Nat) (gs : List (List Nat))
    (hm : AllLtP (p2 n) (layerP n k j gs)) (m : Nat) (hM : sqN (Int.ofNat (k + 1)) j = Int.ofNat m)
    (g : Int → Bool) (h : Nat → Bool) (hg : ∀ B T, B < m → g (Int.ofNat B + T * Int.ofNat m) = h B)
    (x : Nat) (hx : x < p2 n) (hc : cntG n x k gs < m) :
    nthB (valsP n (layerP n k j gs) g) x = h (cntG n x k gs) := by
  rw [valsP_spec n _ g hm x hx]
  match layer_value hk hq n j x gs with
  | ⟨T, hT⟩ => rw [hT, hM]; exact hg _ T hc

end LibAccModLayer

#print axioms LibAccModLayer.layerP
#print axioms LibAccModLayer.cntG
#print axioms LibAccModLayer.layer_value
#print axioms LibAccModLayer.allLtP_app
#print axioms LibAccModLayer.layer_vals
