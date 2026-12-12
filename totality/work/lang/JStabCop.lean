/-
  lang/JStabCop — T51 / G4 (b1) at all n, (sw2c) coprimality step, in the ring O = ℤ[ω] (Ring11, atoms only):
  with d = x c′ + y c̄′ a gcd (c′ = d γ, c̄′ = d γ′, d ≠ 0) and the relations of the j-matrix
    c′ ē = c̄′ e,   c′ c̄ + f c̄′ = 0,   u = c f − e c′,  ū = c̄ f̄ − ē c̄′,  u ū = 1,
  **γ and γ′ divide units, so γ, γ′ ∈ {±1} and c̄′ = ± c′.**
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.Unit11

namespace JStabCop

open Euc11 (en nrm)

local notation "𝕆" => Ring11.ring11 LibInt.intR

theorem nrm_mul (x y : Int × Int) : nrm ((𝕆).mul x y) = nrm x * nrm y := by
  apply Int.ofNat.inj
  show Int.ofNat (nrm ((𝕆).mul x y)) = Int.ofNat (nrm x) * Int.ofNat (nrm y)
  rw [Euc11.nrm_cast, Euc11.nrm_cast, Euc11.nrm_cast]
  exact Euc11.en_mul x y

/-- cancellation by a nonzero d. -/
theorem cancel (d z w : Int × Int) (D : Nat) (hd : nrm d = D + 1) (h : (𝕆).mul d z = (𝕆).mul d w) : z = w := by
  have h0 : (𝕆).mul d ((𝕆).add z ((𝕆).neg w)) = (𝕆).zero :=
    calc (𝕆).mul d ((𝕆).add z ((𝕆).neg w)) = (𝕆).add ((𝕆).mul d z) ((𝕆).neg ((𝕆).mul d w)) := by lib_ring
      _ = (𝕆).add ((𝕆).mul d w) ((𝕆).neg ((𝕆).mul d w)) := by rw [h]
      _ = (𝕆).zero := by lib_ring
  have hn : nrm ((𝕆).mul d ((𝕆).add z ((𝕆).neg w))) = 0 := by rw [h0]; rfl
  rw [nrm_mul, hd] at hn
  have hz : nrm ((𝕆).add z ((𝕆).neg w)) = 0 := by
    generalize nrm ((𝕆).add z ((𝕆).neg w)) = m at hn ⊢
    match m, hn with
    | 0, _ => rfl
    | m + 1, hn =>
      have e : (D + 1) * (m + 1) = (D * m + D + m) + 1 := by lib_nat
      rw [e] at hn
      exact (Nat.not_succ_le_zero _ (Nat.le_of_eq hn)).elim
  have h1 := Euc11.nrm_zero _ hz
  calc z = (𝕆).add ((𝕆).add z ((𝕆).neg w)) w := by lib_ring
    _ = (𝕆).add (𝕆).zero w := by rw [h1]
    _ = w := by lib_ring

/-- a b = 1 in ℕ ⇒ a = 1. -/
theorem nat_one (a b : Nat) (h : a * b = 1) : a = 1 := by
  match a, b, h with
  | 0, b, h =>
    have e : 0 * b = 0 := Nat.zero_mul b
    rw [e] at h
    exact (Nat.not_succ_le_zero 0 (Nat.le_of_eq h.symm)).elim
  | 1, _, _ => rfl
  | a + 2, 0, h => exact (Nat.not_succ_le_zero 0 (Nat.le_of_eq h.symm)).elim
  | a + 2, b + 1, h =>
    have e : (a + 2) * (b + 1) = (a * b + a + 2 * b) + 1 + 1 := by lib_nat
    rw [e] at h
    exact (Nat.not_succ_le_zero _ (Nat.le_of_eq (Nat.succ.inj h))).elim

/-- **a divisor of 1 is ±1.** -/
theorem unit_of (γ w : Int × Int) (h : (𝕆).mul γ w = (𝕆).one) : γ = (1, 0) ∨ γ = (-1, 0) := by
  have hn : nrm ((𝕆).mul γ w) = 1 := by rw [h]; rfl
  rw [nrm_mul] at hn
  have h1 : nrm γ = 1 := nat_one _ _ hn
  have he : en γ = 1 := (Euc11.nrm_cast γ).symm.trans (congrArg Int.ofNat h1)
  exact Unit11.unit γ he

/-- **the coprimality step.** -/
theorem gammas (cp cq c cb e eb f fb u ub d x y γ γ' : Int × Int) (D : Nat) (hd0 : nrm d = D + 1)
    (hbez : d = (𝕆).add ((𝕆).mul x cp) ((𝕆).mul y cq))
    (hcp : cp = (𝕆).mul d γ) (hcq : cq = (𝕆).mul d γ')
    (H1 : (𝕆).mul cp eb = (𝕆).mul cq e)
    (H2 : (𝕆).add ((𝕆).mul cp cb) ((𝕆).mul f cq) = (𝕆).zero)
    (hu : u = (𝕆).add ((𝕆).mul c f) ((𝕆).neg ((𝕆).mul e cp)))
    (hub : ub = (𝕆).add ((𝕆).mul cb fb) ((𝕆).neg ((𝕆).mul eb cq)))
    (huu : (𝕆).mul u ub = (𝕆).one) :
    (γ = (1, 0) ∨ γ = (-1, 0)) ∧ (γ' = (1, 0) ∨ γ' = (-1, 0)) := by
  -- (a) γ′ e = γ ē
  have ha : (𝕆).mul γ' e = (𝕆).mul γ eb := by
    refine cancel d _ _ D hd0 ?_
    calc (𝕆).mul d ((𝕆).mul γ' e) = (𝕆).mul ((𝕆).mul d γ') e := by lib_ring
      _ = (𝕆).mul cp eb := by rw [← hcq, H1]
      _ = (𝕆).mul d ((𝕆).mul γ eb) := by rw [hcp]; lib_ring
  -- (b) γ c̄ = −f γ′
  have hb : (𝕆).mul γ cb = (𝕆).neg ((𝕆).mul f γ') := by
    refine cancel d _ _ D hd0 ?_
    calc (𝕆).mul d ((𝕆).mul γ cb) = (𝕆).add ((𝕆).add ((𝕆).mul cp cb) ((𝕆).mul f cq)) ((𝕆).neg ((𝕆).mul f cq)) := by
          rw [hcp]; lib_ring
      _ = (𝕆).add (𝕆).zero ((𝕆).neg ((𝕆).mul f cq)) := by rw [H2]
      _ = (𝕆).mul d ((𝕆).neg ((𝕆).mul f γ')) := by rw [hcq]; lib_ring
  -- (c) x γ + y γ′ = 1
  have hc : (𝕆).add ((𝕆).mul x γ) ((𝕆).mul y γ') = (𝕆).one := by
    refine cancel d _ _ D hd0 ?_
    calc (𝕆).mul d ((𝕆).add ((𝕆).mul x γ) ((𝕆).mul y γ')) = (𝕆).add ((𝕆).mul x ((𝕆).mul d γ)) ((𝕆).mul y ((𝕆).mul d γ')) := by lib_ring
      _ = d := by rw [← hcp, ← hcq, ← hbez]
      _ = (𝕆).mul d (𝕆).one := by lib_ring
  -- divisibility by γ
  have hE : e = (𝕆).mul γ ((𝕆).add ((𝕆).mul x e) ((𝕆).mul y eb)) :=
    calc e = (𝕆).mul e (𝕆).one := by lib_ring
      _ = (𝕆).mul e ((𝕆).add ((𝕆).mul x γ) ((𝕆).mul y γ')) := by rw [hc]
      _ = (𝕆).add ((𝕆).mul γ ((𝕆).mul x e)) ((𝕆).mul y ((𝕆).mul γ' e)) := by lib_ring
      _ = (𝕆).add ((𝕆).mul γ ((𝕆).mul x e)) ((𝕆).mul y ((𝕆).mul γ eb)) := by rw [ha]
      _ = (𝕆).mul γ ((𝕆).add ((𝕆).mul x e) ((𝕆).mul y eb)) := by lib_ring
  have hF : f = (𝕆).mul γ ((𝕆).add ((𝕆).mul x f) ((𝕆).neg ((𝕆).mul y cb))) :=
    calc f = (𝕆).mul f (𝕆).one := by lib_ring
      _ = (𝕆).mul f ((𝕆).add ((𝕆).mul x γ) ((𝕆).mul y γ')) := by rw [hc]
      _ = (𝕆).add ((𝕆).mul γ ((𝕆).mul x f)) ((𝕆).neg ((𝕆).mul y ((𝕆).neg ((𝕆).mul f γ')))) := by lib_ring
      _ = (𝕆).add ((𝕆).mul γ ((𝕆).mul x f)) ((𝕆).neg ((𝕆).mul y ((𝕆).mul γ cb))) := by rw [← hb]
      _ = (𝕆).mul γ ((𝕆).add ((𝕆).mul x f) ((𝕆).neg ((𝕆).mul y cb))) := by lib_ring
  -- divisibility by γ′
  have hEb : eb = (𝕆).mul γ' ((𝕆).add ((𝕆).mul x e) ((𝕆).mul y eb)) :=
    calc eb = (𝕆).mul eb (𝕆).one := by lib_ring
      _ = (𝕆).mul eb ((𝕆).add ((𝕆).mul x γ) ((𝕆).mul y γ')) := by rw [hc]
      _ = (𝕆).add ((𝕆).mul x ((𝕆).mul γ eb)) ((𝕆).mul γ' ((𝕆).mul y eb)) := by lib_ring
      _ = (𝕆).add ((𝕆).mul x ((𝕆).mul γ' e)) ((𝕆).mul γ' ((𝕆).mul y eb)) := by rw [← ha]
      _ = (𝕆).mul γ' ((𝕆).add ((𝕆).mul x e) ((𝕆).mul y eb)) := by lib_ring
  have hCb : cb = (𝕆).mul γ' ((𝕆).add ((𝕆).mul y cb) ((𝕆).neg ((𝕆).mul x f))) :=
    calc cb = (𝕆).mul cb (𝕆).one := by lib_ring
      _ = (𝕆).mul cb ((𝕆).add ((𝕆).mul x γ) ((𝕆).mul y γ')) := by rw [hc]
      _ = (𝕆).add ((𝕆).mul x ((𝕆).mul γ cb)) ((𝕆).mul γ' ((𝕆).mul y cb)) := by lib_ring
      _ = (𝕆).add ((𝕆).mul x ((𝕆).neg ((𝕆).mul f γ'))) ((𝕆).mul γ' ((𝕆).mul y cb)) := by rw [hb]
      _ = (𝕆).mul γ' ((𝕆).add ((𝕆).mul y cb) ((𝕆).neg ((𝕆).mul x f))) := by lib_ring
  -- γ | u, γ′ | ū
  generalize (𝕆).add ((𝕆).mul x e) ((𝕆).mul y eb) = E at hE hEb
  generalize (𝕆).add ((𝕆).mul x f) ((𝕆).neg ((𝕆).mul y cb)) = F at hF
  generalize (𝕆).add ((𝕆).mul y cb) ((𝕆).neg ((𝕆).mul x f)) = C at hCb
  have hU : u = (𝕆).mul γ ((𝕆).add ((𝕆).mul c F) ((𝕆).neg ((𝕆).mul E cp))) := by
    rw [hu, hF, hE]; lib_ring
  have hUb : ub = (𝕆).mul γ' ((𝕆).add ((𝕆).mul C fb) ((𝕆).neg ((𝕆).mul E cq))) := by
    rw [hub, hCb, hEb]; lib_ring
  refine ⟨unit_of γ ((𝕆).mul ((𝕆).add ((𝕆).mul c F) ((𝕆).neg ((𝕆).mul E cp))) ub) ?_,
    unit_of γ' ((𝕆).mul ((𝕆).add ((𝕆).mul C fb) ((𝕆).neg ((𝕆).mul E cq))) u) ?_⟩
  · rw [← huu, hU]; lib_ring
  · rw [← huu, hUb]; lib_ring

end JStabCop

#print axioms JStabCop.nrm_mul
#print axioms JStabCop.cancel
#print axioms JStabCop.nat_one
#print axioms JStabCop.unit_of
#print axioms JStabCop.gammas
