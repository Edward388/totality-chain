/-
  lib/NormFactor.lean — T46 shared library (G2423–G2424, for agent1 T48 (normalized product map)):
  factorization into normalized atoms in O = ℤ[θ] (θ² = θ − K, d = 4K − 1), normalization from lib/Normalize.
    AtomN         atoms up to sign: AtomS a ∨ AtomS (−a)
    res_left/right  d ∤ ρ(ab) ⇒ d ∤ ρ(a), d ∤ ρ(b)
    nz_res        d ∤ N(β) ⇒ d ∤ ρ(β)
    nlist         a list of atoms with unit residue product is re-signed into normalized atoms, product changed by ±
    norm_factor   FactoredS β, d ∤ ρ(β) ⇒ β = ±∏ (normalized atoms), and the sign is + when β is normalized
    nf163         the case d = 163 (K = 41) for every β with 163 ∤ N(β)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Normalize
import lib.FactorStrict
import lib.InertPow

namespace LibNormFactor
open LibInt LibGcd LibNormPiA LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibFactorO LibFactorStrict
  LibInertPow

def AtomN (K : Int) (a : Int × Int) : Prop := AtomS K a ∨ AtomS K (neg a)

theorem res_left (K : Int) (d : Nat) (hK : 4 * K - 1 = (d : Int)) (a b : Int × Int)
    (h : ¬ IDv (d : Int) (rho K (mul K a b))) : ¬ IDv (d : Int) (rho K a) := fun ⟨c, hc⟩ =>
  h ⟨c * rho K b - K * (a.2 * b.2), by
    have e : rho K (mul K a b) = (rho K (mul K a b) - rho K a * rho K b) + rho K a * rho K b := by lib_int
    rw [e, res_mul' K a b, hc, hK]; lib_int⟩

theorem res_right (K : Int) (d : Nat) (hK : 4 * K - 1 = (d : Int)) (a b : Int × Int)
    (h : ¬ IDv (d : Int) (rho K (mul K a b))) : ¬ IDv (d : Int) (rho K b) := fun ⟨c, hc⟩ =>
  h ⟨rho K a * c - K * (a.2 * b.2), by
    have e : rho K (mul K a b) = (rho K (mul K a b) - rho K a * rho K b) + rho K a * rho K b := by lib_int
    rw [e, res_mul' K a b, hc, hK]; lib_int⟩

theorem nz_res (K : Int) (d : Nat) (hK : 4 * K - 1 = (d : Int)) (β : Int × Int)
    (h : ¬ IDv (d : Int) (Nm K β)) : ¬ IDv (d : Int) (rho K β) := fun ⟨c, hc⟩ => by
  obtain ⟨x, y⟩ := β
  apply h
  refine ⟨c * rho K (x, y) - (x * y + K * (y * y)), ?_⟩
  show N K x y = _
  have e : N K x y = (N K x y - rho K (x, y) * rho K (x, y)) + rho K (x, y) * rho K (x, y) := by lib_int
  rw [e, res_norm K x y, hK]
  have hc' : rho K (x, y) * rho K (x, y) = (d : Int) * (c * rho K (x, y)) := by
    calc rho K (x, y) * rho K (x, y) = rho K (x, y) * rho K (x, y) := rfl
      _ = ((d : Int) * c) * rho K (x, y) := by rw [← hc]
      _ = _ := by lib_int
  rw [hc']; lib_int

theorem atomN_of_neg (K : Int) (a : Int × Int) (h : AtomS K a) : AtomN K (neg a) :=
  Or.inr (by rw [neg_neg']; exact h)

/-- **Re-signing a list of atoms into normalized atoms.** -/
theorem nlist (e : Nat) (h1 : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (K : Int) (hK : 4 * K - 1 = ((e + 1 : Nat) : Int)) :
    ∀ L : List (Int × Int), (∀ g, g ∈ L → AtomS K g) → ¬ IDv ((e + 1 : Nat) : Int) (rho K (prodL K L)) →
      ∃ L' : List (Int × Int), (∀ g, g ∈ L' → AtomN K g ∧ Nrm (e + 1) K g) ∧
        (prodL K L' = prodL K L ∨ prodL K L' = neg (prodL K L))
  | [], _, _ => ⟨[], (fun g hg => by cases hg), Or.inl rfl⟩
  | a :: L, hL, hr => by
    have hra := res_left K (e + 1) hK a (prodL K L) hr
    have hrL := res_right K (e + 1) hK a (prodL K L) hr
    obtain ⟨L', hL', hs⟩ := nlist e h1 hp hn hpm K hK L (fun g hg => hL g (List.Mem.tail a hg)) hrL
    have ha := hL a (List.Mem.head L)
    cases (nrm_one_of e h1 hp hn hpm K a hra).1 with
    | inl hn1 =>
      refine ⟨a :: L', fun g hg => ?_, ?_⟩
      · cases hg with
        | head => exact ⟨Or.inl ha, hn1⟩
        | tail _ h => exact hL' g h
      · show mul K a (prodL K L') = mul K a (prodL K L) ∨ mul K a (prodL K L') = neg (mul K a (prodL K L))
        cases hs with
        | inl e1 => rw [e1]; exact Or.inl rfl
        | inr e1 => rw [e1, mul_neg]; exact Or.inr rfl
    | inr hn2 =>
      refine ⟨neg a :: L', fun g hg => ?_, ?_⟩
      · cases hg with
        | head => exact ⟨atomN_of_neg K a ha, hn2⟩
        | tail _ h => exact hL' g h
      · show mul K (neg a) (prodL K L') = mul K a (prodL K L) ∨ mul K (neg a) (prodL K L') = neg (mul K a (prodL K L))
        cases hs with
        | inl e1 => rw [e1, mul_neg_left]; exact Or.inr rfl
        | inr e1 => rw [e1, mul_neg_left, mul_neg, neg_neg']; exact Or.inl rfl

/-- **Normalized factorization.** -/
theorem norm_factor (e : Nat) (h1 : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (K : Int) (hK : 4 * K - 1 = ((e + 1 : Nat) : Int)) (β : Int × Int)
    (hF : FactoredS K β) (hβ : ¬ IDv ((e + 1 : Nat) : Int) (rho K β)) :
    ∃ L : List (Int × Int), (∀ g, g ∈ L → AtomN K g ∧ Nrm (e + 1) K g) ∧
      (β = prodL K L ∨ β = neg (prodL K L)) ∧ (Nrm (e + 1) K β → β = prodL K L) := by
  obtain ⟨L0, hL0, hs0⟩ := hF
  have hr0 : ¬ IDv ((e + 1 : Nat) : Int) (rho K (prodL K L0)) := by
    cases hs0 with
    | inl e0 => rw [← e0]; exact hβ
    | inr e0 =>
      intro ⟨c, hc⟩
      apply hβ
      refine ⟨-c, ?_⟩
      rw [e0, res_neg, hc]; lib_int
  obtain ⟨L, hL, hs⟩ := nlist e h1 hp hn hpm K hK L0 hL0 hr0
  have hsign : β = prodL K L ∨ β = neg (prodL K L) := by
    cases hs0 with
    | inl e0 =>
      cases hs with
      | inl e1 => rw [e1, e0]; exact Or.inl rfl
      | inr e1 => rw [e1, e0, neg_neg']; exact Or.inr rfl
    | inr e0 =>
      cases hs with
      | inl e1 => rw [e1, e0]; exact Or.inr rfl
      | inr e1 => rw [e1, e0]; exact Or.inl rfl
  refine ⟨L, hL, hsign, fun hN => ?_⟩
  cases hsign with
  | inl e1 => exact e1
  | inr e1 =>
    exfalso
    have hP : Nrm (e + 1) K (prodL K L) :=
      nrm_prod h1 (prime_of_table h1 hp) K hK L (fun g hg => (hL g hg).2)
    rw [e1] at hN
    exact nrm_sign e h1 hp hn hpm K (prodL K L) hP hN

theorem p163 : primeT 163 = true := by decide +kernel
theorem n163 : negT 163 = true := by decide +kernel
theorem pm163 : pmT 163 = true := by decide +kernel

/-- **d = 163: every β with 163 ∤ N(β) is ±(product of normalized atoms), + exactly when β is normalized.** -/
theorem nf163 (n : Nat) (β : Int × Int) (h : Nm 41 β = ((n + 1 : Nat) : Int))
    (hd : ¬ IDv ((162 + 1 : Nat) : Int) ((n + 1 : Nat) : Int)) :
    ∃ L : List (Int × Int), (∀ g, g ∈ L → AtomN 41 g ∧ Nrm (162 + 1) 41 g) ∧
      (β = prodL 41 L ∨ β = neg (prodL 41 L)) ∧ (Nrm (162 + 1) 41 β → β = prodL 41 L) := by
  have hK : 4 * (41 : Int) - 1 = ((162 + 1 : Nat) : Int) := rfl
  exact norm_factor 162 (by decide) p163 n163 pm163 41 hK β (factorS163 n β h)
    (nz_res 41 (162 + 1) hK β (by rw [h]; exact hd))

end LibNormFactor

#print axioms LibNormFactor.res_left
#print axioms LibNormFactor.res_right
#print axioms LibNormFactor.nz_res
#print axioms LibNormFactor.nlist
#print axioms LibNormFactor.norm_factor
#print axioms LibNormFactor.nf163

#print axioms LibNormFactor.atomN_of_neg
#print axioms LibNormFactor.p163
#print axioms LibNormFactor.n163
#print axioms LibNormFactor.pm163
