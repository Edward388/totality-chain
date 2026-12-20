/-
  lib/acc/AccMixedField.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, composite m, short seeds): the
  per-layer seed lists from fields. For one prime p = k + 1 and a field of characteristic p with a^(p^(e+1)) = a, the
  list V = vecsT of all t-tuples of field pairs has entries in range (field_tupB) and, for every layer of that prime
  with fan-ins ≤ W ≤ n, at most |gs| · Fw^t bad tuples (field_bad). A circuit with layers of several primes takes
  V_l = F (k_l) from a function F from primes to seed lists (vecsOf), so different fields never sit in one list;
  per-layer conditions on F give PerL and LayBad of AccMixedMaj (perL_vecsOf, layBad_vecsOf).
    field_tupB, field_bad, field_cnt     one prime, one field
    vecsOf, perL_vecsOf, layBad_vecsOf  all layers
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMixedMaj

namespace LibAccMixedField
open DetChain LibRing LibPoly LibDist LibAccSmallBias LibAccFqRounds LibAccFqOr LibAccFqGate LibAccUnion
  LibAccGatePolL LibAccLayerC LibAccTopMajC LibAccUnionL LibAccFqLayer LibAccFqShape LibAccShortSize LibAccGoodSeed
  LibAccProdBad LibAccMixedMaj LibAccSumFold

section
variable {R : Type} [DecidableEq R] (K : CRing R) (k : Nat)
  (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero) (hK : NoZD K) (h10 : K.one ≠ K.zero)

include hp hc hK h10 in
theorem field_tupB (e : Nat) (hF : ∀ a : R, pw K a ((k + 1) ^ (e + 1)) = a) (n t : Nat) (els : List R) :
    AllP (TupB (k + 1) n t) (mapL (vecsT K k (e + 1) n) (tupL (prodL els els) t)) :=
  allP_map _ _ (fun τ => allc (fun _ => true) t τ = true) (fun τ h => tupB_vecsT K k hp hc hK h10 (e + 1) hF n t τ h) _
    (allP_of_sum (allc (fun _ => true) t) _ (fun _ h => h) _ (tup_allc (fun _ => true) (prodL els els) (allc_true _) t))

include hp hc hK h10 in
theorem field_bad (k' : Nat) (hk : k = k' + 1) (e : Nat) (hF : ∀ a : R, pw K a ((k + 1) ^ (e + 1)) = a)
    (vals : List Bool) (W n Fw : Nat) (hWn : W ≤ n) (els : List R) (hd : Dist els) (t : Nat)
    (hFw : W * els.length + els.length * (k + 1) ^ e ≤ Fw + els.length) (gs : List LG) (hg : ∀ g, g ∈ gs → g.2.length ≤ W) :
    sumS (fun τ => anyI (gbadL k vals gs) τ) (mapL (vecsT K k (e + 1) n) (tupL (prodL els els) t)) ≤ gs.length * Fw ^ t := by
  rw [sumS_map]
  exact layer_short_bad K k hp hc hK h10 k' hk e hF vals W n Fw hWn els hd t hFw gs hg

end

theorem field_cnt {R : Type} [DecidableEq R] (K : CRing R) (k E n : Nat) (els : List R) (t : Nat) :
    cntL (mapL (vecsT K k E n) (tupL (prodL els els) t)) = sumS (fun _ => 1) (tupL (prodL els els) t) := by
  show sumS (fun _ => 1) _ = _; rw [sumS_map]

/-- the seed lists of the layers, from a function of the layer prime. -/
def vecsOf (F : Nat → List (List (List Nat))) : GL → List (List (List (List Nat)))
  | [] => []
  | (_, k, _, _) :: Gl => F k :: vecsOf F Gl

/-- every layer's tuples are in range. -/
def RangeOK (F : Nat → List (List (List Nat))) : GL → Prop
  | [] => True
  | (_, k, n, t) :: Gl => AllP (TupB (k + 1) n t) (F k) ∧ RangeOK F Gl

theorem perL_vecsOf (F : Nat → List (List (List Nat))) : ∀ Gl : GL, RangeOK F Gl → PerL (tupQ Gl) (vecsOf F Gl)
  | [], _ => trivial
  | (_, _, _, _) :: Gl, ⟨h1, h2⟩ => ⟨h1, perL_vecsOf F Gl h2⟩

/-- every layer has few bad tuples at the values below it. -/
def FewBad (F : Nat → List (List (List Nat))) (v : List Bool) (G : Nat) : GL → Prop
  | [] => True
  | (gs, k, _, _) :: Gl => (∃ c, sumS (fun τ => anyI (gbadL k (valsG v Gl) gs) τ) (F k) ≤ c ∧ 2 * G * c < cntL (F k)) ∧
      FewBad F v G Gl

theorem layBad_vecsOf (F : Nat → List (List (List Nat))) (v : List Bool) (G : Nat) :
    ∀ Gl : GL, FewBad F v G Gl → LayBad v G Gl (vecsOf F Gl)
  | [], _ => trivial
  | (_, _, _, _) :: Gl, ⟨h1, h2⟩ => ⟨h1, layBad_vecsOf F v G Gl h2⟩

end LibAccMixedField

#print axioms LibAccMixedField.field_tupB
#print axioms LibAccMixedField.field_bad
#print axioms LibAccMixedField.field_cnt
#print axioms LibAccMixedField.perL_vecsOf
#print axioms LibAccMixedField.layBad_vecsOf
