/-
  lib/Normalize.lean — T46 shared library (G2420, for agent1 T48 (normalized elements, Hecke characters ψ(β) = β)):
  normalization in O = ℤ[θ] (θ² = θ − K, d = 4K − 1) by the residue ρ(β) = β₁ + 2Kβ₂ mod d:
  β is normalized when d ∤ ρ(β) and ρ(β) is a square mod d.
    sq_mul        squares mod d are closed under products
    nz_mul        d prime: d ∤ a, d ∤ b ⇒ d ∤ ab
    nrm_mul       normalized · normalized = normalized
    nrm_prod      a product of normalized elements is normalized (empty product (1, 0) included)
    nrm_one_of    for d among 7, 11, 19, 43, 67, 163 (lib/SignTable) and d ∤ ρ(g): exactly one of g, −g is normalized
    nrm_sign      β and −β are never both normalized
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SignTable
import lib.FactorO

namespace LibNormalize
open LibInt LibGcd LibNormPiA LibPowCover LibResNorm LibSignTable LibFactorO

def Sq (d : Nat) (z : Int) : Prop := ∃ s : Int, IDv (d : Int) (s * s - z)
def Nrm (d : Nat) (K : Int) (β : Int × Int) : Prop := ¬ IDv (d : Int) (rho K β) ∧ Sq d (rho K β)

theorem sq_congr {d : Nat} {z z' : Int} (h : Sq d z) (hz : IDv (d : Int) (z - z')) : Sq d z' := by
  obtain ⟨s, c, hc⟩ := h
  obtain ⟨e, he⟩ := hz
  exact ⟨s, c + e, by
    have : s * s - z' = (s * s - z) + (z - z') := by lib_int
    rw [this, hc, he]; lib_int⟩

theorem sq_mul {d : Nat} {a b : Int} (ha : Sq d a) (hb : Sq d b) : Sq d (a * b) := by
  obtain ⟨s, c, hc⟩ := ha
  obtain ⟨t, e, he⟩ := hb
  refine ⟨s * t, c * (t * t) + a * e, ?_⟩
  have : s * t * (s * t) - a * b = (s * s - a) * (t * t) + a * (t * t - b) := by lib_int
  rw [this, hc, he]; lib_int

theorem nz_mul {d : Nat} (hD : ∀ e, e ∣ d → e = 1 ∨ e = d) {a b : Int} (ha : ¬ IDv (d : Int) a)
    (hb : ¬ IDv (d : Int) b) : ¬ IDv (d : Int) (a * b) := fun h =>
  (euclid_int hD h).elim ha hb

/-- **Normalized times normalized is normalized.** -/
theorem nrm_mul {d : Nat} (hD : ∀ e, e ∣ d → e = 1 ∨ e = d) (K : Int) (hK : 4 * K - 1 = (d : Int))
    (α β : Int × Int) (ha : Nrm d K α) (hb : Nrm d K β) : Nrm d K (mul K α β) := by
  have hm := res_mul' K α β
  have hdiff : IDv (d : Int) (rho K α * rho K β - rho K (mul K α β)) := ⟨K * (α.2 * β.2), by
    have : rho K α * rho K β - rho K (mul K α β) = -(rho K (mul K α β) - rho K α * rho K β) := by lib_int
    rw [this, hm, ← hK]; lib_int⟩
  refine ⟨fun h => ?_, sq_congr (sq_mul ha.2 hb.2) hdiff⟩
  apply nz_mul hD ha.1 hb.1
  obtain ⟨c, hc⟩ := h
  obtain ⟨e, he⟩ := hdiff
  exact ⟨e + c, by
    have : rho K α * rho K β = (rho K α * rho K β - rho K (mul K α β)) + rho K (mul K α β) := by lib_int
    rw [this, he, hc]; lib_int⟩

theorem nrm_one {d : Nat} (hd : 1 < d) (K : Int) : Nrm d K (1, 0) := by
  have e : rho K ((1, 0) : Int × Int) = 1 := by show 1 + 2 * K * 0 = 1; lib_int
  rw [Nrm, e]
  refine ⟨fun h => ?_, ⟨1, 0, by lib_int⟩⟩
  have h1 : d ∣ 1 := idv_natAbs h
  exact Nat.lt_irrefl 1 (Nat.lt_of_lt_of_le hd (le_of_dvd' (Nat.succ_pos 0) h1))

/-- **Products of normalized elements are normalized.** -/
theorem nrm_prod {d : Nat} (hd : 1 < d) (hD : ∀ e, e ∣ d → e = 1 ∨ e = d) (K : Int) (hK : 4 * K - 1 = (d : Int)) :
    ∀ L : List (Int × Int), (∀ g, g ∈ L → Nrm d K g) → Nrm d K (prodL K L)
  | [], _ => nrm_one hd K
  | a :: L, h => nrm_mul hD K hK a (prodL K L) (h a (List.Mem.head L))
      (nrm_prod hd hD K hK L (fun g hg => h g (List.Mem.tail a hg)))

theorem sq_neg_iff {d : Nat} (z : Int) : Sq d (-z) ↔ ∃ s : Int, IDv (d : Int) (s * s + z) :=
  ⟨fun ⟨s, c, hc⟩ => ⟨s, c, by rw [← hc]; lib_int⟩, fun ⟨s, c, hc⟩ => ⟨s, c, by rw [← hc]; lib_int⟩⟩

/-- **Exactly one of ±g is normalized** (d = e + 1 passing the tables of lib/SignTable). -/
theorem nrm_one_of (e : Nat) (h1 : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (K : Int) (g : Int × Int) (hg : ¬ IDv ((e + 1 : Nat) : Int) (rho K g)) :
    (Nrm (e + 1) K g ∨ Nrm (e + 1) K (neg g)) ∧ ¬ (Nrm (e + 1) K g ∧ Nrm (e + 1) K (neg g)) := by
  have hng : ¬ IDv ((e + 1 : Nat) : Int) (rho K (neg g)) := by
    rw [res_neg]; exact fun ⟨c, hc⟩ => hg ⟨-c, by
      have : rho K g = -(-(rho K g)) := by lib_int
      rw [this, hc]; lib_int⟩
  obtain ⟨hor, hnot⟩ := exactly_one e h1 hp hn hpm (rho K g) hg
  refine ⟨?_, fun ⟨h1', h2'⟩ => hnot ⟨h1'.2, ?_⟩⟩
  · cases hor with
    | inl h => exact Or.inl ⟨hg, h⟩
    | inr h =>
      refine Or.inr ⟨hng, ?_⟩
      rw [res_neg]; exact (sq_neg_iff _).2 h
  · have := h2'.2
    rw [res_neg] at this
    exact (sq_neg_iff _).1 this

/-- β and −β are never both normalized. -/
theorem nrm_sign (e : Nat) (h1 : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (K : Int) (β : Int × Int) (h : Nrm (e + 1) K β) (h' : Nrm (e + 1) K (neg β)) : False :=
  (nrm_one_of e h1 hp hn hpm K β h.1).2 ⟨h, h'⟩

end LibNormalize

#print axioms LibNormalize.sq_congr
#print axioms LibNormalize.sq_mul
#print axioms LibNormalize.nz_mul
#print axioms LibNormalize.nrm_mul
#print axioms LibNormalize.nrm_one
#print axioms LibNormalize.nrm_prod
#print axioms LibNormalize.sq_neg_iff
#print axioms LibNormalize.nrm_one_of
#print axioms LibNormalize.nrm_sign
