/-
  lib/acc/AccLayerDeg.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, S2 (a) of window 5): the degree
  half of the per-layer bounds BdOK. With seed tuples of length t and every modK gate of exponent at most E, every
  gate polynomial of a layer with prime k + 1 has degree at most Eb k t E = max (t·k, dE k E, 1): OR/AND t·k,
  MOD (k+1)^e dE k e ≤ dE k E, pass 1; substituting the flagged wires keeps the degree.
    dE_mono, tup_len, Eb, gate_deg, gQ_deg
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccToLCGL

namespace LibAccLayerDeg
open LibAccGoodSeed LibAccLucasB LibAccLayerC LibAccWirePol LibAccGatePolL LibAccGateI LibAccSubstI LibAccDegI
  LibAccGateDeg LibAccPrimeList LibAccDepthSeed LibAccOrRS LibAccAndRS

theorem dE_step (k e : Nat) : dE k e ≤ dE k (e + 1) := Nat.le_add_right _ _

theorem dE_mono (k : Nat) {e E : Nat} (h : e ≤ E) : dE k e ≤ dE k E := by
  match Nat.le.dest h with
  | ⟨j, hj⟩ =>
    rw [← hj]
    clear hj h
    induction j with
    | zero => exact Nat.le_refl _
    | succ j ih => exact Nat.le_trans ih (dE_step k (e + j))

theorem tup_len (p n : Nat) : ∀ (t : Nat) (s : List (List Nat)), TupB p n t s → s.length = t
  | 0, s, h => by rw [show s = [] from h]; rfl
  | t + 1, s, h => by
    match s, h with
    | _ :: s, ⟨_, h2⟩ => show s.length + 1 = t + 1; rw [tup_len p n t s h2]

/-- the degree bound of a layer: max (t·k, dE k E, 1). -/
def Eb (k t E : Nat) : Nat := maxN (t * k) (maxN (dE k E) 1)

theorem le_Eb1 (k t E : Nat) : t * k ≤ Eb k t E := le_maxL _ _
theorem le_Eb2 (k t E : Nat) : dE k E ≤ Eb k t E := Nat.le_trans (le_maxL _ _) (le_maxR _ _)
theorem le_Eb3 (k t E : Nat) : 1 ≤ Eb k t E := Nat.le_trans (le_maxR _ _) (le_maxR _ _)

/-- **Degree of one gate polynomial.** -/
theorem gate_deg (k t E : Nat) (g : LG) (s : List (List Nat)) (hs : s.length = t)
    (he : ∀ p e, g.1 = GK.modK p e → e ≤ E) : degLe (Eb k t E) (gatePol k g s) := by
  unfold gatePol
  apply degLe_wireQ
  match g with
  | (.andK, ws) =>
    show degLe _ (andRS k (rangeFrom 0 ws.length) s)
    have h := degLe_andRS k (rangeFrom 0 ws.length) s
    rw [hs] at h
    exact degLe_mono (le_Eb1 k t E) _ h
  | (.orK, ws) =>
    show degLe _ (orRS k (rangeFrom 0 ws.length) s)
    have h := degLe_orRS k (rangeFrom 0 ws.length) s
    rw [hs] at h
    exact degLe_mono (le_Eb1 k t E) _ h
  | (.passK, ws) =>
    match ws with
    | [] => trivial
    | _ :: _ => exact degLe_mono (le_Eb3 k t E) _ (degLe_varI 0)
  | (.modK p e, ws) =>
    show degLe _ (modPeI k e (rangeFrom 0 ws.length))
    exact degLe_mono (Nat.le_trans (dE_mono k (he p e rfl)) (le_Eb2 k t E)) _ (degLe_modPeI k e _)

/-- **Degree of every gate polynomial of a layer.** -/
theorem gQ_deg (k t E : Nat) (gs : List LG) (s : List (List Nat)) (hs : s.length = t)
    (he : ∀ i g, nthL gs i = some g → ∀ p e, g.1 = GK.modK p e → e ≤ E) (i : Nat) :
    degLe (Eb k t E) (gQ k gs s i) := by
  unfold gQ
  cases h : nthL gs i with
  | some g => exact gate_deg k t E g s hs (he i g h)
  | none => trivial

end LibAccLayerDeg

#print axioms LibAccLayerDeg.dE_step
#print axioms LibAccLayerDeg.dE_mono
#print axioms LibAccLayerDeg.tup_len
#print axioms LibAccLayerDeg.le_Eb3
#print axioms LibAccLayerDeg.gate_deg
#print axioms LibAccLayerDeg.gQ_deg

#print axioms LibAccLayerDeg.le_Eb1
#print axioms LibAccLayerDeg.le_Eb2
