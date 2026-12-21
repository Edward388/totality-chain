/-
  lib/acc/AccSatCostB15.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), window 5 request M4 (2026-12-20 09:06),
  fifteenth piece of the counted build (AccSatCostB): uniform bounds for the gate polynomials of every layer, which
  discharge the hypothesis GOK of AccSatCostB12. Primes k ≤ K, fan-in ≤ B, rounds ≤ T, MOD exponents ≤ E:
    gAu, gWu, gA_le, gW_le     gA k n t e ≤ gAu K B T E and gW k n t e ≤ gWu K B T E
    GateOK, LayOK, gQ_le       every gQ k gs s i has at most gAu·2^gWu terms of width ≤ gWu
    gok_of                     LayOK K B T E Ls ⇒ GOK (gAu·2^gWu) gWu Ls
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSatCostB14

namespace LibAccSatCostB15
open LibAccGateI LibAccSubstI LibAccSatCostB7 LibAccSatCostB8 LibAccSatCostB9 LibAccSatCostB12 LibAccSatCostB14
  LibAccGatePolL LibAccLayerC LibAccDepthSeed

theorem pow_both {a b k K : Nat} (ha : 1 ≤ a) (hab : a ≤ b) (hk : k ≤ K) : a ^ k ≤ b ^ K :=
  Nat.le_trans (pow_base hab k) (pow_mono_e (Nat.le_trans ha hab) hk)

def gAu (K B T E : Nat) : Nat :=
  (1 + (2 * B + 1) ^ K) ^ T + (1 + (1 + (B + 1) ^ K) ^ T) + (1 + (1 + (2 ^ B) ^ K) ^ E) + 1
def gWu (K B T E : Nat) : Nat := T * K + E * (K * B) + 1

theorem gA_le (k n t e K B T E : Nat) (hk : k ≤ K) (hn : n ≤ B) (ht : t ≤ T) (he : e ≤ E) :
    gA k n t e ≤ gAu K B T E := by
  have h1 : (1 + (2 * n) ^ k) ^ t ≤ (1 + (2 * B + 1) ^ K) ^ T := by
    have hb : (2 * n) ^ k ≤ (2 * B + 1) ^ K :=
      Nat.le_trans (pow_base (Nat.le_succ_of_le (Nat.mul_le_mul_left 2 hn)) k)
        (pow_mono_e (Nat.le_add_left 1 _) hk)
    exact pow_both (Nat.le_add_right 1 _) (Nat.add_le_add_left hb 1) ht
  have h2 : (1 + n ^ k) ^ t ≤ (1 + (B + 1) ^ K) ^ T := by
    have hb : n ^ k ≤ (B + 1) ^ K :=
      Nat.le_trans (pow_base (Nat.le_succ_of_le hn) k) (pow_mono_e (Nat.le_add_left 1 _) hk)
    exact pow_both (Nat.le_add_right 1 _) (Nat.add_le_add_left hb 1) ht
  have h3 : (1 + (2 ^ n) ^ k) ^ e ≤ (1 + (2 ^ B) ^ K) ^ E := by
    have hb : (2 ^ n) ^ k ≤ (2 ^ B) ^ K :=
      pow_both (pow_ge1 (by decide) n) (pow_mono_e (by decide) hn) hk
    exact pow_both (Nat.le_add_right 1 _) (Nat.add_le_add_left hb 1) he
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add h1 (Nat.add_le_add_left h2 1)) (Nat.add_le_add_left h3 1)) 1

theorem gW_le (k n t e K B T E : Nat) (hk : k ≤ K) (hn : n ≤ B) (ht : t ≤ T) (he : e ≤ E) :
    gW k n t e ≤ gWu K B T E :=
  Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul ht hk) (Nat.mul_le_mul he (Nat.mul_le_mul hk hn))) 1

/-- a gate with fan-in ≤ B and MOD exponents ≤ E. -/
def GateOK (B E : Nat) (g : LG) : Prop := g.2.length ≤ B ∧ ∀ p e', g.1 = GK.modK p e' → e' ≤ E

def AllG (B E : Nat) : List LG → Prop
  | [] => True
  | g :: gs => GateOK B E g ∧ AllG B E gs

theorem allG_nth (B E : Nat) : ∀ (gs : List LG) (i : Nat) (g : LG), AllG B E gs → nthL gs i = some g → GateOK B E g
  | [], _, _, _, h => nomatch h
  | g' :: _, 0, g, h, e => by
    have : g' = g := Option.some.inj e
    subst this; exact h.1
  | _ :: gs, i + 1, g, h, e => allG_nth B E gs i g h.2 e

/-- every layer: prime ≤ K, ≤ T rounds, gates OK. -/
def LayOK (K B T E : Nat) : List Lay → Prop
  | [] => True
  | (gs, k, s) :: Ls => (k ≤ K ∧ s.length ≤ T ∧ AllG B E gs) ∧ LayOK K B T E Ls

theorem gQ_le (K B T E k : Nat) (gs : List LG) (s : List (List Nat)) (hk : k ≤ K) (ht : s.length ≤ T)
    (hg : AllG B E gs) (i : Nat) :
    nT (gQ k gs s i) ≤ gAu K B T E * 2 ^ gWu K B T E ∧ WdLe (gWu K B T E) (gQ k gs s i) := by
  unfold gQ
  cases hn : nthL gs i with
  | none => exact ⟨Nat.zero_le _, trivial⟩
  | some g =>
    have hok := allG_nth B E gs i g hg hn
    have h := gatePol_le k g s E hok.2
    have hA := gA_le k g.2.length s.length E K B T E hk hok.1 ht (Nat.le_refl E)
    have hW := gW_le k g.2.length s.length E K B T E hk hok.1 ht (Nat.le_refl E)
    exact ⟨Nat.le_trans h.1 (Nat.mul_le_mul hA (pow_mono_e (by decide) hW)), wd_mono _ _ _ hW h.2⟩

/-- **GOK from layer statistics.** -/
theorem gok_of (K B T E : Nat) : ∀ Ls : List Lay, LayOK K B T E Ls →
    GOK (gAu K B T E * 2 ^ gWu K B T E) (gWu K B T E) Ls
  | [], _ => trivial
  | (gs, k, s) :: Ls, ⟨⟨hk, ht, hg⟩, hL⟩ => ⟨fun i => gQ_le K B T E k gs s hk ht hg i, gok_of K B T E Ls hL⟩

end LibAccSatCostB15

#print axioms LibAccSatCostB15.pow_both
#print axioms LibAccSatCostB15.gA_le
#print axioms LibAccSatCostB15.gW_le
#print axioms LibAccSatCostB15.allG_nth
#print axioms LibAccSatCostB15.gQ_le
#print axioms LibAccSatCostB15.gok_of
