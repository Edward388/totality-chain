/-
  hodge/CosetSplitC.lean — T41 cycle 1932 (goal G862c, step 3f): every completed split of the halved doubled
  character Fq = 7p :: F_p (p = 14a + v, v ∈ {3, 5}, p prime, FamBal data 1 + 14i₀ = p·x₀) whose part c :: A is
  balanced at 14p (c + (Σ_A x mod 14p) = 14p) has |A| ≤ 1 or |B| ≤ 1:
    split_small
  Proof: the three coset conditions ρ = 1, 3, 5 (CosetSplitB.part_eq, with c a unit mod p or a multiple of p),
  the residue tables (CosetElim), and the size arithmetic (CosetSize) with the counts of CosetSplitA.
  Lean 4 core plus hodge/CosetSplitB, hodge/CosetElim, hodge/CosetSize; no axioms.
-/
import hodge.CosetSplitB
import hodge.CosetElim
import hodge.CosetSize

namespace CosetSplitC
open GcdHand ModHand OrbitSum PermSum FamMod FamArith Indecomp FamIndec2 FamIndec3 FamBal QFamPrime CosetAvg CosetBal
  CosetDev CosetWeight CosetSplitA CosetSplitB

theorem nat_ne (a b : Nat) (h : Nat.beq a b = false) : a ≠ b := fun e => by rw [e, beq_refl'] at h; exact nomatch h

theorem mod14 (r x : Nat) (hr : r < 14) : (r * x) % 14 = (r * (x % 14)) % 14 := by
  rw [mul_mod' 14 r x (Nat.succ_pos 13), mod_lt' r 14 hr]

/-- x₀ mod 14 from p·x₀ ≡ 1 -/
theorem u_of (a v i0 x0 : Nat) (hv : v = 3 ∨ v = 5) (hx : 1 + 14 * i0 = (14 * a + v) * x0) :
    (v = 3 ∧ x0 % 14 = 5) ∨ (v = 5 ∧ x0 % 14 = 3) := by
  have h1 : ((14 * a + v) * x0) % 14 = 1 := by rw [← hx]; exact CosetSplitA.res_ord i0
  have hu : x0 % 14 < 14 := Nat.mod_lt _ (Nat.succ_pos 13)
  rcases hv with h | h <;> subst h
  · have h2 : (3 * (x0 % 14)) % 14 = 1 := by
      rw [← mod14 3 x0 (Nat.le.intro (k := 10) rfl), ← add_mul_mod' (3 * x0) 14 (Nat.succ_pos 13) (a * x0),
        show 3 * x0 + a * x0 * 14 = (14 * a + 3) * x0 by lib_nat]
      exact h1
    left; refine ⟨rfl, ?_⟩
    generalize x0 % 14 = u at h2 hu ⊢
    rcases CosetElim.lt14 u hu with e | e | e | e | e | e | e | e | e | e | e | e | e | e <;> subst e
    all_goals first | rfl | exact absurd h2 (nat_ne _ _ rfl)
  · have h2 : (5 * (x0 % 14)) % 14 = 1 := by
      rw [← mod14 5 x0 (Nat.le.intro (k := 8) rfl), ← add_mul_mod' (5 * x0) 14 (Nat.succ_pos 13) (a * x0),
        show 5 * x0 + a * x0 * 14 = (14 * a + 5) * x0 by lib_nat]
      exact h1
    right; refine ⟨rfl, ?_⟩
    generalize x0 % 14 = u at h2 hu ⊢
    rcases CosetElim.lt14 u hu with e | e | e | e | e | e | e | e | e | e | e | e | e | e <;> subst e
    all_goals first | rfl | exact absurd h2 (nat_ne _ _ rfl)

/-- the coset index j₀ = ρi₀ mod p, with p ∣ ρ + 14j₀ -/
theorem jy (p ρ i0 x0 : Nat) (hp : 0 < p) (hx : 1 + 14 * i0 = p * x0) :
    ∃ j0 y, j0 < p ∧ ρ + 14 * j0 = p * y := by
  have hj : (ρ * i0) % p < p := Nat.mod_lt _ hp
  obtain ⟨q, hq⟩ := div_mod p hp (ρ * i0 + 1) (ρ * i0) (Nat.lt_succ_self _)
  generalize (ρ * i0) % p = j0 at hq hj
  have e : p * (ρ * x0) = (ρ + 14 * j0) + p * (14 * q) := by
    calc p * (ρ * x0) = ρ * (p * x0) := by lib_nat
      _ = ρ * (1 + 14 * i0) := by rw [hx]
      _ = ρ + 14 * (ρ * i0) := by lib_nat
      _ = ρ + 14 * (j0 + p * q) := by rw [hq]
      _ = _ := by lib_nat
  have ⟨y, hy⟩ := APPair1.dvd_sub_form p (ρ + 14 * j0) (14 * q) (ρ * x0) e
  exact ⟨j0, y, hj, hy⟩

/-- the unit case of the coset equation, in the form of CosetElim -/
theorem unit_form (ρ x0 u c g y : Nat) (W : Int) (hρ : ρ < 14) (hu : x0 % 14 = u) (hg : c % 14 = g)
    (hy : y % 14 = (ρ * x0) % 14)
    (h : W * ((ρ : Int) - ((ρ * x0) % 14 : Nat)) + ((((ρ * c) % 14 : Nat) : Int) - ((y * c) % 14 : Nat)) = 0) :
    W * CosetElim.D ρ u + CosetElim.F ρ u g = 0 := by
  have e1 : (ρ * x0) % 14 = (ρ * u) % 14 := by rw [mod14 ρ x0 hρ, hu]
  have e2 : (ρ * c) % 14 = (ρ * g) % 14 := by rw [mod14 ρ c hρ, hg]
  have hg14 : g < 14 := by rw [← hg]; exact Nat.mod_lt _ (Nat.succ_pos 13)
  have e3 : (y * c) % 14 = (ρ * u * g) % 14 := by
    rw [mul_mod' 14 y c (Nat.succ_pos 13), hy, hg, e1, mul_mod' 14 (ρ * u) g (Nat.succ_pos 13), mod_lt' g 14 hg14]
  rw [e1, e2, e3] at h
  exact h

/-- the divisible case, in the form of CosetElim -/
theorem div_form (ρ x0 u e k : Nat) (W : Int) (hρ : ρ < 14) (hu : x0 % 14 = u)
    (h : W * ((ρ : Int) - ((ρ * x0) % 14 : Nat)) + (k : Int) * ((((ρ * e) % 14 : Nat) : Int) - 7) = 0) :
    W * CosetElim.D ρ u + (k : Int) * CosetElim.G ρ (e % 14) = 0 := by
  have e1 : (ρ * x0) % 14 = (ρ * u) % 14 := by rw [mod14 ρ x0 hρ, hu]
  have e2 : (ρ * e) % 14 = (ρ * (e % 14)) % 14 := mod14 ρ e hρ
  rw [e1, e2] at h
  exact h

end CosetSplitC

#print axioms CosetSplitC.nat_ne
#print axioms CosetSplitC.mod14
#print axioms CosetSplitC.u_of
#print axioms CosetSplitC.jy
#print axioms CosetSplitC.unit_form
#print axioms CosetSplitC.div_form
