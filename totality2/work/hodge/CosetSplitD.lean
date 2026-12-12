/-
  hodge/CosetSplitD.lean — T41 cycle 1934 (goal G862c, step 3g): a completed part c :: A of the halved doubled
  character Fq = 7p :: F_p (p = 14a + v, v ∈ {3, 5}, p prime, FamBal data 1 + 14i₀ = p·x₀), balanced at 14p with
  c + Σ_A x ≡ 0 (mod 14), has |A| ≤ 1 or |A| ≥ p:
    part_small
  Proof: the coset conditions ρ = 1, 3, 5 (CosetSplitB.part_eq, c a unit mod p or c = p·e), the residue
  tables (CosetElim), and the size arithmetic (CosetSize) with the counts of CosetSplitA.
  Lean 4 core plus hodge/CosetSplitC, hodge/CosetSize; no axioms.
-/
import hodge.CosetSplitC
import hodge.CosetSize

namespace CosetSplitD
open GcdHand ModHand OrbitSum PermSum FamMod FamArith Indecomp FamIndec2 FamIndec3 FamBal QFamPrime CosetAvg CosetBal
  CosetDev CosetWeight CosetSplitA CosetSplitB CosetSplitC CosetSize

theorem add6 (x : Nat) : (x + 6) % 14 = (x % 14 + 6) % 14 := by
  have ⟨q, hq⟩ := div_mod 14 (Nat.succ_pos 13) (x + 1) x (Nat.lt_succ_self x)
  generalize x % 14 = r at hq ⊢
  rw [hq, show r + 14 * q + 6 = (r + 6) + q * 14 by lib_nat, add_mul_mod' (r + 6) 14 (Nat.succ_pos 13) q]

theorem hT_of (ρ x0 u : Nat) (hρ : ρ < 14) (hu : x0 % 14 = u)
    (hchk : ((((ρ * (u + 6)) % 14 : Nat) : Int) - 7 = (((ρ * u) % 14 : Nat) : Int) - ρ)) :
    ((((ρ * (x0 + 6)) % 14 : Nat) : Int) - 7 = (((ρ * x0) % 14 : Nat) : Int) - ρ) := by
  rw [mod14 ρ (x0 + 6) hρ, add6, hu, ← mod14 ρ (u + 6) hρ, mod14 ρ x0 hρ, hu]
  exact hchk

theorem y_res (p ρ i0 x0 j0 y : Nat) (hx : 1 + 14 * i0 = p * x0) (ht : ρ + 14 * j0 = p * y) :
    y % 14 = (ρ * x0) % 14 := by
  have e : ρ * x0 + (j0 * x0) * 14 = y + (y * i0) * 14 :=
    calc ρ * x0 + (j0 * x0) * 14 = (ρ + 14 * j0) * x0 := by lib_nat
      _ = (p * y) * x0 := by rw [ht]
      _ = y * (p * x0) := by lib_nat
      _ = y * (1 + 14 * i0) := by rw [hx]
      _ = y + (y * i0) * 14 := by lib_nat
  rw [← add_mul_mod' (ρ * x0) 14 (Nat.succ_pos 13) (j0 * x0), e, add_mul_mod' y 14 (Nat.succ_pos 13) (y * i0)]

theorem mod_cond (c n1 δ η K P Q : Nat) (hs : (c + (n1 + δ * P + η * Q + 14 * K)) % 14 = 0) :
    (c % 14 + n1 + δ * P + η * Q) % 14 = 0 := by
  have ⟨q, hq⟩ := div_mod 14 (Nat.succ_pos 13) (c + 1) c (Nat.lt_succ_self c)
  have e : c + (n1 + δ * P + η * Q + 14 * K) = (c % 14 + n1 + δ * P + η * Q) + (q + K) * 14 := by
    generalize c % 14 = r at hq ⊢
    rw [hq]; lib_nat
  rw [e, add_mul_mod' _ 14 (Nat.succ_pos 13) (q + K)] at hs
  exact hs

/-- the coset ρ condition for a completion c prime to p, in the form of CosetElim -/
theorem unit_cond (a v i0 x0 u ρ : Nat) (hv : v = 3 ∨ v = 5) (hpr : ∀ d, d ∣ (14 * a + v) → d = 1 ∨ d = 14 * a + v)
    (h14 : Nat.gcd 14 (14 * a + v) = 1) (hi : i0 < 14 * a + v) (hx : 1 + 14 * i0 = (14 * a + v) * x0)
    (hu : x0 % 14 = u) (hρ14 : Nat.gcd ρ 14 = 1) (hρ : ρ < 14)
    (hchk : ((((ρ * (u + 6)) % 14 : Nat) : Int) - 7 = (((ρ * u) % 14 : Nat) : Int) - ρ)) (hT7 : (ρ * 7) % 14 = 7)
    (A : List Nat) (hA : ∀ x, x ∈ A → x ∈ Fq (14 * a + v) i0) (c g : Nat) (hcop : Nat.gcd c (14 * a + v) = 1)
    (hg : c % 14 = g) (hb : bal (14 * (14 * a + v)) (c :: A) = true) :
    ((gs (io (14 * a + v) i0) A : Int) - (gs (isp (14 * a + v) i0) A : Int) * (((14 * a + v : Nat) : Int) - 1))
      * CosetElim.D ρ u + CosetElim.F ρ u g = 0 := by
  have hp : 0 < 14 * a + v := Nat.lt_of_le_of_lt (Nat.zero_le _) hi
  have ⟨j0, y, hj, ht⟩ := jy (14 * a + v) ρ i0 x0 hp hx
  have h := part_eq a v i0 x0 ρ j0 y hv hpr h14 hi hx hρ14 hρ hj ht (hT_of ρ x0 u hρ hu hchk) hT7 A hA c _
    (dev_unit (14 * a + v) ρ j0 y c hj ht hcop) hb
  exact unit_form ρ x0 u c g y _ hρ hu hg (y_res _ ρ i0 x0 j0 y hx ht) h

/-- the coset ρ condition for a completion c = p·e, in the form of CosetElim -/
theorem div_cond (a v i0 x0 u ρ : Nat) (hv : v = 3 ∨ v = 5) (hpr : ∀ d, d ∣ (14 * a + v) → d = 1 ∨ d = 14 * a + v)
    (h14 : Nat.gcd 14 (14 * a + v) = 1) (hi : i0 < 14 * a + v) (hx : 1 + 14 * i0 = (14 * a + v) * x0)
    (hu : x0 % 14 = u) (hρ14 : Nat.gcd ρ 14 = 1) (hρ : ρ < 14)
    (hchk : ((((ρ * (u + 6)) % 14 : Nat) : Int) - 7 = (((ρ * u) % 14 : Nat) : Int) - ρ)) (hT7 : (ρ * 7) % 14 = 7)
    (A : List Nat) (hA : ∀ x, x ∈ A → x ∈ Fq (14 * a + v) i0) (e k : Nat)
    (hk : (k : Int) = ((14 * a + v : Nat) : Int) - 1)
    (hb : bal (14 * (14 * a + v)) ((14 * a + v) * e :: A) = true) :
    ((gs (io (14 * a + v) i0) A : Int) - (gs (isp (14 * a + v) i0) A : Int) * (((14 * a + v : Nat) : Int) - 1))
      * CosetElim.D ρ u + (k : Int) * CosetElim.G ρ (e % 14) = 0 := by
  have hp : 0 < 14 * a + v := Nat.lt_of_le_of_lt (Nat.zero_le _) hi
  have ⟨j0, y, hj, ht⟩ := jy (14 * a + v) ρ i0 x0 hp hx
  have h := part_eq a v i0 x0 ρ j0 y hv hpr h14 hi hx hρ14 hρ hj ht (hT_of ρ x0 u hρ hu hchk) hT7 A hA
    ((14 * a + v) * e) _ (dev_div (14 * a + v) ρ j0 e hj) hb
  apply div_form ρ x0 u e k _ hρ hu
  rw [hk]
  exact h

/-- p = 14a + 5 (x₀ ≡ 3 mod 14) -/
theorem part_small5 (a i0 x0 : Nat) (hpr : ∀ d, d ∣ (14 * a + 5) → d = 1 ∨ d = 14 * a + 5)
    (h14 : Nat.gcd 14 (14 * a + 5) = 1) (hi : i0 < 14 * a + 5) (hx : 1 + 14 * i0 = (14 * a + 5) * x0)
    (hu : x0 % 14 = 3) (A : List Nat) (hA : ∀ x, x ∈ A → x ∈ Fq (14 * a + 5) i0)
    (hδ : gs (isp (14 * a + 5) i0) A ≤ 1) (hη : gs (ih (14 * a + 5)) A ≤ 1)
    (hn : gs (io (14 * a + 5) i0) A + 1 ≤ 14 * a + 5)
    (c : Nat) (hs : (c + gs (fun x => x) A) % 14 = 0) (hb : bal (14 * (14 * a + 5)) (c :: A) = true) :
    A.length ≤ 1 ∨ 14 * a + 5 ≤ A.length := by
  have hv : ((5 : Nat) = 3 ∨ (5 : Nat) = 5) := Or.inr rfl
  rw [← len_counts (14 * a + 5) i0 A]
  have ⟨K, hK⟩ := sum_decomp a 5 i0 hv A hA
  rw [hK] at hs
  have hgm := mod_cond c _ _ _ K _ _ hs
  have hW : ((gs (io (14 * a + 5) i0) A : Int) - (gs (isp (14 * a + 5) i0) A : Int) * (((14 * a + 5 : Nat) : Int) - 1))
      = (gs (io (14 * a + 5) i0) A : Int) - (gs (isp (14 * a + 5) i0) A : Int) * (14 * (a : Int) + 4) := by
    rw [show ((14 * a + 5 : Nat) : Int) = 14 * (a : Int) + 5 from rfl]
    lib_int
  have ⟨⟨i, hci⟩, ⟨j, hpj⟩⟩ := UnitMul.gcd_dvd c (14 * a + 5)
  rcases hpr _ ⟨j, hpj⟩ with h1 | h1
  · have hg14 : c % 14 < 14 := Nat.mod_lt _ (Nat.succ_pos 13)
    have e1 := unit_cond a 5 i0 x0 3 1 hv hpr h14 hi hx hu rfl (Nat.le.intro (k := 12) rfl) rfl rfl A hA c (c % 14) h1 rfl hb
    have e3 := unit_cond a 5 i0 x0 3 3 hv hpr h14 hi hx hu rfl (Nat.le.intro (k := 10) rfl) rfl rfl A hA c (c % 14) h1 rfl hb
    have e5 := unit_cond a 5 i0 x0 3 5 hv hpr h14 hi hx hu rfl (Nat.le.intro (k := 8) rfl) rfl rfl A hA c (c % 14) h1 rfl hb
    rcases CosetElim.elim_unit3 (c % 14) hg14 _ e1 e3 e5 with ⟨hw, hg⟩ | ⟨hw, _⟩ | ⟨hw, hg⟩
    · exact size5 a _ _ _ (c % 14) _ hδ hη hn hW hgm (Or.inl ⟨hw, hg⟩)
    · exact size5 a _ _ _ (c % 14) _ hδ hη hn hW hgm (Or.inr (Or.inl hw))
    · exact size5 a _ _ _ (c % 14) _ hδ hη hn hW hgm (Or.inr (Or.inr (Or.inl ⟨hw, hg⟩)))
  · rw [h1] at hci
    subst hci
    have hk : ((14 * a + 4 : Nat) : Int) = ((14 * a + 5 : Nat) : Int) - 1 := by
      rw [show ((14 * a + 4 : Nat) : Int) = 14 * (a : Int) + 4 from rfl,
        show ((14 * a + 5 : Nat) : Int) = 14 * (a : Int) + 5 from rfl]
      lib_int
    have hk0 : 0 < 14 * a + 4 := Nat.succ_pos _
    have he14 : i % 14 < 14 := Nat.mod_lt _ (Nat.succ_pos 13)
    have e1 := div_cond a 5 i0 x0 3 1 hv hpr h14 hi hx hu rfl (Nat.le.intro (k := 12) rfl) rfl rfl A hA i _ hk hb
    have e3 := div_cond a 5 i0 x0 3 3 hv hpr h14 hi hx hu rfl (Nat.le.intro (k := 10) rfl) rfl rfl A hA i _ hk hb
    have e5 := div_cond a 5 i0 x0 3 5 hv hpr h14 hi hx hu rfl (Nat.le.intro (k := 8) rfl) rfl rfl A hA i _ hk hb
    have hgc : ((14 * a + 5) * i) % 14 = (5 * (i % 14)) % 14 := by
      rw [show (14 * a + 5) * i = 5 * i + (a * i) * 14 by lib_nat, add_mul_mod' _ 14 (Nat.succ_pos 13),
        mod14 5 i (Nat.le.intro (k := 8) rfl)]
    rcases CosetElim.elim_div3 (i % 14) he14 _ _ hk0 e1 e3 e5 with ⟨hw, _⟩ | ⟨hw, he⟩ | ⟨hw, he⟩
    · exact size5 a _ _ _ _ _ hδ hη hn hW hgm (Or.inr (Or.inl hw))
    · exact size5 a _ _ _ _ _ hδ hη hn hW hgm
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hw] <;> rfl, by rw [hgc, he] <;> rfl⟩))))
    · exact size5 a _ _ _ _ _ hδ hη hn hW hgm
        (Or.inr (Or.inr (Or.inr (Or.inr ⟨by rw [hw] <;> rfl, by rw [hgc, he] <;> rfl⟩))))

/-- p = 14a + 3 (x₀ ≡ 5 mod 14) -/
theorem part_small3 (a i0 x0 : Nat) (hpr : ∀ d, d ∣ (14 * a + 3) → d = 1 ∨ d = 14 * a + 3)
    (h14 : Nat.gcd 14 (14 * a + 3) = 1) (hi : i0 < 14 * a + 3) (hx : 1 + 14 * i0 = (14 * a + 3) * x0)
    (hu : x0 % 14 = 5) (A : List Nat) (hA : ∀ x, x ∈ A → x ∈ Fq (14 * a + 3) i0)
    (hδ : gs (isp (14 * a + 3) i0) A ≤ 1) (hη : gs (ih (14 * a + 3)) A ≤ 1)
    (hn : gs (io (14 * a + 3) i0) A + 1 ≤ 14 * a + 3)
    (c : Nat) (hs : (c + gs (fun x => x) A) % 14 = 0) (hb : bal (14 * (14 * a + 3)) (c :: A) = true) :
    A.length ≤ 1 ∨ 14 * a + 3 ≤ A.length := by
  have hv : ((3 : Nat) = 3 ∨ (3 : Nat) = 5) := Or.inl rfl
  rw [← len_counts (14 * a + 3) i0 A]
  have ⟨K, hK⟩ := sum_decomp a 3 i0 hv A hA
  rw [hK] at hs
  have hgm := mod_cond c _ _ _ K _ _ hs
  have hW : ((gs (io (14 * a + 3) i0) A : Int) - (gs (isp (14 * a + 3) i0) A : Int) * (((14 * a + 3 : Nat) : Int) - 1))
      = (gs (io (14 * a + 3) i0) A : Int) - (gs (isp (14 * a + 3) i0) A : Int) * (14 * (a : Int) + 2) := by
    rw [show ((14 * a + 3 : Nat) : Int) = 14 * (a : Int) + 3 from rfl]
    lib_int
  have ⟨⟨i, hci⟩, ⟨j, hpj⟩⟩ := UnitMul.gcd_dvd c (14 * a + 3)
  rcases hpr _ ⟨j, hpj⟩ with h1 | h1
  · have hg14 : c % 14 < 14 := Nat.mod_lt _ (Nat.succ_pos 13)
    have e1 := unit_cond a 3 i0 x0 5 1 hv hpr h14 hi hx hu rfl (Nat.le.intro (k := 12) rfl) rfl rfl A hA c (c % 14) h1 rfl hb
    have e3 := unit_cond a 3 i0 x0 5 3 hv hpr h14 hi hx hu rfl (Nat.le.intro (k := 10) rfl) rfl rfl A hA c (c % 14) h1 rfl hb
    have e5 := unit_cond a 3 i0 x0 5 5 hv hpr h14 hi hx hu rfl (Nat.le.intro (k := 8) rfl) rfl rfl A hA c (c % 14) h1 rfl hb
    rcases CosetElim.elim_unit5 (c % 14) hg14 _ e1 e3 e5 with ⟨hw, hg⟩ | ⟨hw, _⟩ | ⟨hw, hg⟩
    · exact size3 a _ _ _ (c % 14) _ hδ hη hn hW hgm (Or.inl ⟨hw, hg⟩)
    · exact size3 a _ _ _ (c % 14) _ hδ hη hn hW hgm (Or.inr (Or.inl hw))
    · exact size3 a _ _ _ (c % 14) _ hδ hη hn hW hgm (Or.inr (Or.inr (Or.inl ⟨hw, hg⟩)))
  · rw [h1] at hci
    subst hci
    have hk : ((14 * a + 2 : Nat) : Int) = ((14 * a + 3 : Nat) : Int) - 1 := by
      rw [show ((14 * a + 2 : Nat) : Int) = 14 * (a : Int) + 2 from rfl,
        show ((14 * a + 3 : Nat) : Int) = 14 * (a : Int) + 3 from rfl]
      lib_int
    have hk0 : 0 < 14 * a + 2 := Nat.succ_pos _
    have he14 : i % 14 < 14 := Nat.mod_lt _ (Nat.succ_pos 13)
    have e1 := div_cond a 3 i0 x0 5 1 hv hpr h14 hi hx hu rfl (Nat.le.intro (k := 12) rfl) rfl rfl A hA i _ hk hb
    have e3 := div_cond a 3 i0 x0 5 3 hv hpr h14 hi hx hu rfl (Nat.le.intro (k := 10) rfl) rfl rfl A hA i _ hk hb
    have e5 := div_cond a 3 i0 x0 5 5 hv hpr h14 hi hx hu rfl (Nat.le.intro (k := 8) rfl) rfl rfl A hA i _ hk hb
    have hgc : ((14 * a + 3) * i) % 14 = (3 * (i % 14)) % 14 := by
      rw [show (14 * a + 3) * i = 3 * i + (a * i) * 14 by lib_nat, add_mul_mod' _ 14 (Nat.succ_pos 13),
        mod14 3 i (Nat.le.intro (k := 10) rfl)]
    rcases CosetElim.elim_div5 (i % 14) he14 _ _ hk0 e1 e3 e5 with ⟨hw, _⟩ | ⟨hw, he⟩ | ⟨hw, he⟩
    · exact size3 a _ _ _ _ _ hδ hη hn hW hgm (Or.inr (Or.inl hw))
    · exact size3 a _ _ _ _ _ hδ hη hn hW hgm
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hw] <;> rfl, by rw [hgc, he] <;> rfl⟩))))
    · exact size3 a _ _ _ _ _ hδ hη hn hW hgm
        (Or.inr (Or.inr (Or.inr (Or.inr ⟨by rw [hw] <;> rfl, by rw [hgc, he] <;> rfl⟩))))

/-- **A completed part of Fq has at most one element or at least p elements.** -/
theorem part_small (a v i0 x0 : Nat) (hv : v = 3 ∨ v = 5) (hpr : ∀ d, d ∣ (14 * a + v) → d = 1 ∨ d = 14 * a + v)
    (h14 : Nat.gcd 14 (14 * a + v) = 1) (hi : i0 < 14 * a + v) (hx : 1 + 14 * i0 = (14 * a + v) * x0)
    (A : List Nat) (hA : ∀ x, x ∈ A → x ∈ Fq (14 * a + v) i0)
    (hδ : gs (isp (14 * a + v) i0) A ≤ 1) (hη : gs (ih (14 * a + v)) A ≤ 1)
    (hn : gs (io (14 * a + v) i0) A + 1 ≤ 14 * a + v)
    (c : Nat) (hs : (c + gs (fun x => x) A) % 14 = 0) (hb : bal (14 * (14 * a + v)) (c :: A) = true) :
    A.length ≤ 1 ∨ 14 * a + v ≤ A.length := by
  rcases u_of a v i0 x0 hv hx with ⟨h3, hu⟩ | ⟨h5, hu⟩
  · subst h3; exact part_small3 a i0 x0 hpr h14 hi hx hu A hA hδ hη hn c hs hb
  · subst h5; exact part_small5 a i0 x0 hpr h14 hi hx hu A hA hδ hη hn c hs hb

end CosetSplitD

#print axioms CosetSplitD.add6
#print axioms CosetSplitD.hT_of
#print axioms CosetSplitD.y_res
#print axioms CosetSplitD.mod_cond
#print axioms CosetSplitD.unit_cond
#print axioms CosetSplitD.div_cond
#print axioms CosetSplitD.part_small5
#print axioms CosetSplitD.part_small3
#print axioms CosetSplitD.part_small
