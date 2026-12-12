/-
  lang/JStabAsm — T51 / G4 (b1) at all n, (sw2c) assembled: **for M = O(g, h) + O(0, k) ⊆ O² stable under
  j (x, y) = (−ȳ, x̄) (witnesses j(g, h) = c (g, h) + e (0, k), j(0, k) = c′ (g, h) + f (0, k)), g, k ≠ 0 and
  N(g k) = (n + 1)², the product g k is the rational integer ±(n + 1), and n + 1 divides a = N g + N h, b = h̄ k, c = N k.**
  gcd d of c′, c̄′ (Euc11.egcd_exists) → JStabRel (j-matrix relations) → JStabCop (c̄′ = ± c′) → JStabEnd → JStab.div_m.
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.JStabRel
import lang.JStabEnd

namespace JStabAsm

open Euc11 (en nrm cj)

local notation "𝕆" => Ring11.ring11 LibInt.intR

theorem ml_eq (x y : Int × Int) : HermRed.ml x y = (𝕆).mul x y :=
  Prod.ext (show x.1 * y.1 - 3 * (x.2 * y.2) = x.1 * y.1 + -((x.2 * y.2 + x.2 * y.2) + x.2 * y.2) by lib_int)
    (show x.1 * y.2 + x.2 * y.1 + x.2 * y.2 = (x.1 * y.2 + x.2 * y.1) + x.2 * y.2 by lib_int)

/-- **c̄′ = c′ or c̄′ = −c′.** -/
theorem conj_pm (g h k c e c' f : Int × Int) (G K : Nat) (hg : nrm g = G + 1) (hk : nrm k = K + 1)
    (w1a : (𝕆).neg (cj h) = (𝕆).mul c g) (w1b : cj g = (𝕆).add ((𝕆).mul c h) ((𝕆).mul e k))
    (w2a : (𝕆).neg (cj k) = (𝕆).mul c' g) (w2b : (𝕆).zero = (𝕆).add ((𝕆).mul c' h) ((𝕆).mul f k)) :
    cj c' = c' ∨ cj c' = (𝕆).neg c' := by
  match JStabRel.rels g h k c e c' f G K hg hk w1a w1b w2a w2b with
  | ⟨R1, R3, R4⟩ =>
  match JStabRel.gammas_hyps c e c' f R1 R3 R4 with
  | ⟨H1, H2, HU⟩ =>
  match Euc11.egcd_exists (nrm (cj c')) c' (cj c') (Nat.le_refl _) with
  | ⟨d, x, y, hbez, ⟨γ, hcp⟩, ⟨γ', hcq⟩⟩ =>
    have hd : ∃ D, nrm d = D + 1 := by
      cases hn : nrm d with
      | succ D => exact ⟨D, rfl⟩
      | zero =>
        have d0 := Euc11.nrm_zero d hn
        have c0 : c' = (𝕆).zero := by rw [hcp, d0]; lib_ring
        have k0 : cj k = (𝕆).zero := by
          rw [JStabRel.neg_inv _ _ w2a, c0]; lib_ring
        have k1 : k = (𝕆).zero :=
          calc k = cj (cj k) := (JStabRel.cj_cj k).symm
            _ = cj (𝕆).zero := by rw [k0]
            _ = (𝕆).zero := JStabRel.cj_zero
        rw [k1] at hk
        exact (Nat.not_succ_le_zero K (Nat.le_of_eq hk.symm)).elim
    match hd with
    | ⟨D, hD⟩ =>
    match JStabCop.gammas c' (cj c') c (cj c) e (cj e) f (cj f) _ _ d x y γ γ' D hD hbez hcp hcq H1 H2 rfl rfl HU with
    | ⟨hγ, hγ'⟩ =>
      cases hγ with
      | inl p1 =>
        have p1' : γ = (𝕆).one := p1
        cases hγ' with
        | inl q1 =>
          have q1' : γ' = (𝕆).one := q1
          refine Or.inl ?_
          rw [hcq, hcp, p1', q1']
        | inr q1 =>
          have q1' : γ' = (𝕆).neg (𝕆).one := q1
          refine Or.inr ?_
          rw [hcq, hcp, p1', q1']; lib_ring
      | inr p1 =>
        have p1' : γ = (𝕆).neg (𝕆).one := p1
        cases hγ' with
        | inl q1 =>
          have q1' : γ' = (𝕆).one := q1
          refine Or.inr ?_
          rw [hcq, hcp, p1', q1']; lib_ring
        | inr q1 =>
          have q1' : γ' = (𝕆).neg (𝕆).one := q1
          refine Or.inl ?_
          rw [hcq, hcp, p1', q1']

/-- **g k = ±(n + 1).** -/
theorem gk_pm (g h k c e c' f : Int × Int) (G K n : Nat) (hg : nrm g = G + 1) (hk : nrm k = K + 1)
    (w1a : (𝕆).neg (cj h) = (𝕆).mul c g) (w1b : cj g = (𝕆).add ((𝕆).mul c h) ((𝕆).mul e k))
    (w2a : (𝕆).neg (cj k) = (𝕆).mul c' g) (w2b : (𝕆).zero = (𝕆).add ((𝕆).mul c' h) ((𝕆).mul f k))
    (hn : en ((𝕆).mul g k) = ((n + 1 : Nat) : Int) * ((n + 1 : Nat) : Int)) :
    (𝕆).mul g k = (((n + 1 : Nat) : Int), 0) ∨ (𝕆).mul g k = (-((n + 1 : Nat) : Int), 0) := by
  have h3 : HermRed.cj k = JStab.neg (HermRed.ml c' g) := by
    rw [ml_eq]; exact JStabRel.neg_inv _ _ w2a
  have hn' : en (HermRed.ml g k) = ((n + 1 : Nat) : Int) * ((n + 1 : Nat) : Int) := by rw [ml_eq]; exact hn
  rw [← ml_eq]
  cases conj_pm g h k c e c' f G K hg hk w1a w1b w2a w2b with
  | inl hc => exact JStabEnd.end_pos g k c' (n + 1) h3 hc hn'
  | inr hc => exact (JStabEnd.end_neg g k c' n h3 hc hn').elim

/-- **n + 1 divides a = N g + N h, both coordinates of b = h̄ k, and c = N k.** -/
theorem div_n (g h k c e c' f : Int × Int) (G K n : Nat) (hg : nrm g = G + 1) (hk : nrm k = K + 1)
    (w1a : (𝕆).neg (cj h) = (𝕆).mul c g) (w1b : cj g = (𝕆).add ((𝕆).mul c h) ((𝕆).mul e k))
    (w2a : (𝕆).neg (cj k) = (𝕆).mul c' g) (w2b : (𝕆).zero = (𝕆).add ((𝕆).mul c' h) ((𝕆).mul f k))
    (hn : en ((𝕆).mul g k) = ((n + 1 : Nat) : Int) * ((n + 1 : Nat) : Int)) :
    ∃ m : Int, (m = ((n + 1 : Nat) : Int) ∨ m = -((n + 1 : Nat) : Int)) ∧
      en g + en h = m * e.1 ∧ (HermRed.ml (HermRed.cj h) k).1 = m * (-c.1) ∧
      (HermRed.ml (HermRed.cj h) k).2 = m * (-c.2) ∧ en k = m * (-c'.1) := by
  have h1 : HermRed.cj h = JStab.neg (HermRed.ml c g) := by
    rw [ml_eq]; exact JStabRel.neg_inv _ _ w1a
  have h2 : JStab.sub (HermRed.cj g) (HermRed.ml c h) = HermRed.ml k e := by
    rw [ml_eq, ml_eq]
    show JStab.sub (cj g) ((𝕆).mul c h) = (𝕆).mul k e
    rw [w1b]
    exact Prod.ext (show (((c.1) * (h.1) + -(((c.2) * (h.2) + (c.2) * (h.2)) + (c.2) * (h.2))) + ((e.1) * (k.1) + -(((e.2) * (k.2) + (e.2) * (k.2)) + (e.2) * (k.2)))) - ((c.1) * (h.1) + -(((c.2) * (h.2) + (c.2) * (h.2)) + (c.2) * (h.2))) = (k.1) * (e.1) + -(((k.2) * (e.2) + (k.2) * (e.2)) + (k.2) * (e.2)) by lib_int) (show ((((c.1) * (h.2) + (c.2) * (h.1)) + (c.2) * (h.2)) + (((e.1) * (k.2) + (e.2) * (k.1)) + (e.2) * (k.2))) - (((c.1) * (h.2) + (c.2) * (h.1)) + (c.2) * (h.2)) = ((k.1) * (e.2) + (k.2) * (e.1)) + (k.2) * (e.2) by lib_int)
  have h3 : HermRed.cj k = JStab.neg (HermRed.ml c' g) := by
    rw [ml_eq]; exact JStabRel.neg_inv _ _ w2a
  cases gk_pm g h k c e c' f G K n hg hk w1a w1b w2a w2b hn with
  | inl hp =>
    have hm : HermRed.ml g k = (((n + 1 : Nat) : Int), 0) := by rw [ml_eq]; exact hp
    exact ⟨_, Or.inl rfl, JStab.div_m g h k c e c' _ h1 h2 h3 hm⟩
  | inr hp =>
    have hm : HermRed.ml g k = (-((n + 1 : Nat) : Int), 0) := by rw [ml_eq]; exact hp
    exact ⟨_, Or.inr rfl, JStab.div_m g h k c e c' _ h1 h2 h3 hm⟩

end JStabAsm

#print axioms JStabAsm.ml_eq
#print axioms JStabAsm.conj_pm
#print axioms JStabAsm.gk_pm
#print axioms JStabAsm.div_n
