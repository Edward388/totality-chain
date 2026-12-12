/-
  bsd/HalfDesc2.lean — T39 goal G906a4-3d2f-1: the descent with a torsion translation before each halving. If every
  NT point P has an NT point P′ (in practice P + T, T ∈ E[2]) with μ(P′) ≤ L·μ(P) and trivial 2-descent image, and
  no NT point has μ ≤ B, where (2c)²·L ≤ B, c = 8n⁴, then there is no NT point.
    mul_le_l, mul_assoc', half_mu, no_point2
  Lean 4 core plus bsd/HalfDesc, hodge/NegKernel.
-/
import bsd.HalfDesc
import hodge.NegKernel

namespace HalfDesc2
open DetChain NSChain LibGcd LibInt IntOrd DyadicLarge HalfDesc

theorem mul_le_l (k a b : Nat) (h : a ≤ b) : k * a ≤ k * b :=
  match NegKernel.le_ex h with
  | ⟨e, he⟩ => by
    rw [he, Nat.left_distrib]
    exact Nat.le_add_right (k * a) (k * e)

theorem mul_assoc' (a b : Nat) : ∀ c : Nat, a * b * c = a * (b * c)
  | 0 => rfl
  | c + 1 => by
    show a * b * c + a * b = a * (b * c + b)
    rw [Nat.left_distrib, mul_assoc' a b c]

/-- One halving with the measure bound. -/
theorem half_mu (n : Int) (c : Nat) (hc : 8 * (n * n * (n * n)) = Int.ofNat c) (hc0 : 0 < c)
    (hn : Le intR intCone intR.one (intR.mul n n)) (P : Pt) (hP : NT n P) (α β γ : Int) (hα : α * α = P.u)
    (hα0 : α ≠ 0) (hβ : β * β = α * α - n * (Int.ofNat P.d * Int.ofNat P.d))
    (hγ : γ * γ = α * α + n * (Int.ofNat P.d * Int.ofNat P.d)) :
    ∃ R, NT n R ∧ mu R * mu R ≤ (c + c) * (c + c) * mu P :=
  match hP with
  | ⟨hd, ⟨s, t, hb⟩, _, _⟩ =>
    match half_step2 P.u α β γ n s t P.d c hd hb hα hα0 hβ hγ hc hc0 hn with
    | ⟨p, r, D, s', t', A, hD, hb', hcur, nA, hA, hp, hDb, hr0⟩ => by
      have hA0 : A ≠ 0 := fun e => hα0 (by
        have h1 : α * α = 0 := by rw [hα, ← hA, e]; rfl
        exact match int_noZD _ _ h1 with
          | Or.inl h => h
          | Or.inr h => h)
      rw [hc] at hp hDb
      exact ⟨⟨p, D, r⟩, ⟨hD, ⟨s', t', hb'⟩, hcur, hr0⟩, mu_half p P.u A D P.d c hp hDb hA nA hA0⟩

/-- **Descent with torsion translation.** -/
theorem no_point2 (n : Int) (c B L : Nat) (hc : 8 * (n * n * (n * n)) = Int.ofNat c) (hc0 : 0 < c)
    (hn : Le intR intCone intR.one (intR.mul n n)) (hKB : (c + c) * (c + c) * L ≤ B)
    (tr : ∀ P, NT n P → ∃ P', NT n P' ∧ mu P' ≤ L * mu P ∧ ∃ α β γ : Int, α * α = P'.u ∧ α ≠ 0 ∧
      β * β = α * α - n * (Int.ofNat P'.d * Int.ofNat P'.d) ∧ γ * γ = α * α + n * (Int.ofNat P'.d * Int.ofNat P'.d))
    (box : ∀ Q, NT n Q → mu Q ≤ B → False) (P : Pt) : ¬ NT n P :=
  DescNat.descent mu (NT n) ((c + c) * (c + c) * L) B hKB (fun P hP _ =>
    match tr P hP with
    | ⟨P', hP', hle, α, β, γ, hα, hα0, hβ, hγ⟩ =>
      match half_mu n c hc hc0 hn P' hP' α β γ hα hα0 hβ hγ with
      | ⟨R, hR, hm⟩ => ⟨R, hR, by
          have h2 := mul_le_l ((c + c) * (c + c)) _ _ hle
          rw [← mul_assoc'] at h2
          exact Nat.le_trans hm h2⟩) box P

end HalfDesc2

#print axioms HalfDesc2.mul_le_l
#print axioms HalfDesc2.mul_assoc'
#print axioms HalfDesc2.half_mu
#print axioms HalfDesc2.no_point2
