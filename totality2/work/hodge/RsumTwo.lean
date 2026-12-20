/-
  hodge/RsumTwo.lean — HODGE goal HC-T3c-3g4e8 (two fine grids give close Riemann sums): with the constants L, K >= 0
  of hodge/RsumSmall, for every e > 0 there is delta > 0 such that any two grids k1, k2 with 1/k1, 1/k2 <= delta
  have, from some index on,
      |rsum_{k1} - rsum_{k2}| <= (e K + C (1/k2) 2L) + (e K + C (1/k1) 2L)      (each real coordinate),
  C = (e' + 1) (e' + 2)^e', by comparing both with the common refinement k1 k2 = k2 k1.
    mul_comm'   k1 k2 = k2 k1 (by hand)
    gsub_tri    (P - Y) - (P - X) = X - Y in GQ
    rsum_two    the statement
  Lean 4 core plus hodge/RsumSmall, hodge/CellDiff. Proofs by hand.
-/
import hodge.RsumSmall
import hodge.CellDiff

namespace RsumTwo
open Open.HodgeF LibRat Open.RQ LibRing NSChain RatModel BdLip CornerCnt GBd RsumScale BandQ

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem zero_mul' : ∀ b : Nat, 0 * b = 0
  | 0 => rfl
  | b + 1 => zero_mul' b

theorem succ_mul' (a : Nat) : ∀ b, Nat.succ a * b = a * b + b
  | 0 => rfl
  | b + 1 => by
    show Nat.succ a * b + Nat.succ a = (a * b + a) + (b + 1)
    rw [succ_mul' a b]
    show Nat.succ (a * b + b + a) = Nat.succ (a * b + a + b)
    rw [Nat.add_assoc (a * b) b a, Nat.add_comm b a, ← Nat.add_assoc]

/-- **k1 k2 = k2 k1.** -/
theorem mul_comm' : ∀ a b : Nat, a * b = b * a
  | 0, b => (zero_mul' b)
  | a + 1, b => by
    show Nat.succ a * b = b * a + b
    rw [succ_mul' a b, mul_comm' a b]

/-- **(P - Y) - (P - X) = X - Y.** -/
theorem gsub_tri (P X Y : GQ) : gsub (gsub P Y) (gsub P X) = gsub X Y := by
  show ((A (A P.1 (N Y.1)) (N (A P.1 (N X.1))), A (A P.2 (N Y.2)) (N (A P.2 (N X.2)))) : GQ)
    = (A X.1 (N Y.1), A X.2 (N Y.2))
  have e1 : A (A P.1 (N Y.1)) (N (A P.1 (N X.1))) = A X.1 (N Y.1) := by
    generalize P.1 = p
    generalize X.1 = x
    generalize Y.1 = y
    lib_ring
  have e2 : A (A P.2 (N Y.2)) (N (A P.2 (N X.2))) = A X.2 (N Y.2) := by
    generalize P.2 = p
    generalize X.2 = x
    generalize Y.2 = y
    lib_ring
  rw [e1, e2]

/-- **Two fine grids give close Riemann sums.** -/
theorem rsum_two (σ : SSimplex) (ω : Form) (Nn e' : Nat) (hdim : σ.d = e' + 1)
    (hd : ∀ τ, τ ∈ ω → τ.I.length + τ.J.length = σ.d)
    (hm : UnifCont σ.d Nn σ.map) (hder : ∀ b, b < σ.d → UnifCont σ.d Nn (σ.der b))
    (hco : ∀ τ, τ ∈ ω → ∀ R e, PosQ R → PosQ e → ∃ δ, PosQ δ ∧ ∀ z w : List GQ, z.length = Nn + 1 →
      w.length = Nn + 1 →
      (∀ i, i ≤ Nn → leQ (gnorm2 (nthD z i gzero)) (mulQ R R)) →
      (∀ i, i ≤ Nn → leQ (gnorm2 (gsub (nthD z i gzero) (nthD w i gzero))) (mulQ δ δ)) →
      leQ (gnorm2 (gsub (τ.coef z) (τ.coef w))) (mulQ e e)) :
    ∃ L K : Q, ratPos.nn L ∧ ratPos.nn K ∧ ∀ e, PosQ e → ∃ δ, PosQ δ ∧ ∀ k1 k2 : Nat, 0 < k1 → 0 < k2 →
      ratPos.nn (A δ (N (invQ (qN k1)))) → ratPos.nn (A δ (N (invQ (qN k2)))) →
      ∃ n0, ∀ n, n0 ≤ n →
        GBd (gsub (rsumS σ ω k1 n) (rsumS σ ω k2 n))
          (A (A (M e K) (M (M (castN ratR ((e' + 1) * (e' + 2) ^ e')) (invQ (qN k2))) (A L L)))
            (A (M e K) (M (M (castN ratR ((e' + 1) * (e' + 2) ^ e')) (invQ (qN k1))) (A L L)))) := by
  obtain ⟨L, K, hL, hK, hS⟩ := RsumSmall.rsum_small σ ω Nn e' hdim hd hm hder hco
  refine ⟨L, K, hL, hK, fun e he => ?_⟩
  obtain ⟨δ, hδ, h⟩ := hS e he
  refine ⟨δ, hδ, fun k1 k2 h1 h2 hk1 hk2 => ?_⟩
  have h12 : 0 < k1 * k2 := by
    cases k1 with
    | zero => exact absurd h1 (Nat.lt_irrefl 0)
    | succ a =>
      cases k2 with
      | zero => exact absurd h2 (Nat.lt_irrefl 0)
      | succ b =>
        show 0 < Nat.succ a * b + Nat.succ a
        exact Nat.lt_of_lt_of_le (Nat.zero_lt_succ a) (Nat.le_add_left _ _)
  have h21 : 0 < k2 * k1 := by
    rw [mul_comm' k2 k1]
    exact h12
  obtain ⟨n1, g1⟩ := h k1 k2 h1 h2 h12 hk1
  obtain ⟨n2, g2⟩ := h k2 k1 h2 h1 h21 hk2
  refine ⟨n1 + n2, fun n hn => ?_⟩
  have t1 := g1 n (Nat.le_trans (Nat.le_add_right n1 n2) hn)
  have t2 := g2 n (Nat.le_trans (Nat.le_add_left n2 n1) hn)
  rw [mul_comm' k2 k1] at t2
  have t := CellDiff.gbd_sub _ _ _ _ t2 t1
  rw [gsub_tri] at t
  exact t

end RsumTwo

#print axioms RsumTwo.zero_mul'
#print axioms RsumTwo.succ_mul'
#print axioms RsumTwo.mul_comm'
#print axioms RsumTwo.gsub_tri
#print axioms RsumTwo.rsum_two
