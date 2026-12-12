/-
  lang/RamS — T50: **the theta series of ℚ(i), ℚ(√−3), ℚ(√−2) vanish at the ramified prime**:
    no_primG, cwG_ram   primary Gaussian integers have odd norm, so c_W(2n) = 0          (32a)
    no_prim3, cw3_ram   primary elements of ℤ[ω] have norm prime to 3, so c_W(3n) = 0   (27a, 36a)
    no_prim8, cw8_ram   primary elements of ℤ[√−2] have odd first coordinate, so c_W(2n) = 0 (256a)
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.HeckeMultW
import lang.HeckeMult3
import lang.HeckeMult8
import lang.HeckeEig

namespace RamS

open FTAChain DetChain LibInt YMChain FiniteRecChain

/-- a = 2g + 1 and a² + k b² = 2n (k ∈ {1, 2} via k b² = 2 h) is impossible. -/
theorem odd_sq (a g h n : Int) (ha : a = 2 * g + 1) (hn : a * a + 2 * h = 2 * n) : False :=
  HeckeEig.nd 2 1 (n + -(2 * (g * g)) + -(2 * g) + -h) (by
    calc (2 : Int) * (n + -(2 * (g * g)) + -(2 * g) + -h) = 2 * n + -(a * a + 2 * h) + 1 := by rw [ha]; lib_int
      _ = 1 := by rw [hn]; lib_int) (Nat.zero_lt_succ 0) (Nat.le_refl 2)

/-- Primary Gaussian integers have odd norm. -/
theorem no_primG (z : Int × Int) (n : Nat) (h : GaussEuclid.gn z = 2 * Int.ofNat n) (hp : GaussUnique.Prim z) : False := by
  obtain ⟨⟨f, hf⟩, ⟨k, hk⟩⟩ := hp
  have hf' : z.2 = 2 * f := hf
  have hk' : z.1 + z.2 - 1 = 4 * k := hk
  have ha : z.1 = 2 * (2 * k + -f) + 1 := by
    calc z.1 = (z.1 + z.2 - 1) + -z.2 + 1 := by show z.1 = (z.1 + z.2 + -1) + -z.2 + 1; lib_int
      _ = 2 * (2 * k + -f) + 1 := by rw [hk', hf']; lib_int
  exact odd_sq z.1 _ (2 * (f * f)) (Int.ofNat n) ha (by
    calc z.1 * z.1 + 2 * (2 * (f * f)) = z.1 * z.1 + (2 * f) * (2 * f) := by lib_int
      _ = 2 * Int.ofNat n := by rw [← hf']; exact h)

/-- **32a: c_W(2n) = 0.** -/
theorem cwG_ram (W : Int × Int → Int × Int) (n : Nat) : HeckeMult.cw W (2 * n) = (Cyclo4.cyc4 LibInt.intR).zero := by
  unfold HeckeMult.cw
  rw [sumK_ext (Cyclo4.cyc4 LibInt.intR) _ (fun _ => (Cyclo4.cyc4 LibInt.intR).zero) (fun z => by
    rw [HeckeMult.I_neg _ _ (fun h => no_primG z n h.1 h.2)]; lib_ring)]
  exact HeckeMult.zsum _

/-- Primary elements of ℤ[ω] have norm prime to 3. -/
theorem no_prim3 (z : Int × Int) (n : Nat) (h : EisEuclid.en z = 3 * Int.ofNat n) (hp : EisPrim.Prim3 z) : False :=
  EisPrim.c3_ne _ _ (EisPrim.prim3_c3 z hp) h

/-- **27a, 36a: c_W(3n) = 0.** -/
theorem cw3_ram (W : Int × Int → Int × Int) (n : Nat) : HeckeMult3.cw3 W (3 * n) = (Cyclo3.cyc3 LibInt.intR).zero := by
  unfold HeckeMult3.cw3
  rw [sumK_ext (Cyclo3.cyc3 LibInt.intR) _ (fun _ => (Cyclo3.cyc3 LibInt.intR).zero) (fun z => by
    rw [HeckeMult3.I3_neg _ _ (fun h => no_prim3 z n h.1 h.2)]; lib_ring)]
  exact HeckeMult3.zsum3 _

/-- Primary elements of ℤ[√−2] have odd norm. -/
theorem no_prim8 (z : Int × Int) (n : Nat) (h : Sq2Euclid.en z = 2 * Int.ofNat n) (hp : Sq2Prim8.Prim8 z) : False := by
  have hodd : ∃ g : Int, z.1 = 2 * g + 1 := by
    rcases hp with ⟨e, f, h1, _⟩ | ⟨e, f, h1, _⟩ | ⟨e, f, h1, _⟩ | ⟨e, f, h1, _⟩ | ⟨e, f, h1, _⟩ | ⟨e, f, h1, _⟩ | ⟨e, f, h1, _⟩ | ⟨e, f, h1, _⟩
    · exact ⟨4 * e, by rw [h1]; lib_int⟩
    · exact ⟨4 * e + 1, by rw [h1]; lib_int⟩
    · exact ⟨4 * e + 2, by rw [h1]; lib_int⟩
    · exact ⟨4 * e + 2, by rw [h1]; lib_int⟩
    · exact ⟨4 * e + 2, by rw [h1]; lib_int⟩
    · exact ⟨4 * e + 3, by rw [h1]; lib_int⟩
    · exact ⟨4 * e + 3, by rw [h1]; lib_int⟩
    · exact ⟨4 * e + 3, by rw [h1]; lib_int⟩
  obtain ⟨g, hg⟩ := hodd
  exact odd_sq z.1 g (z.2 * z.2) (Int.ofNat n) hg h

/-- **256a: c_W(2n) = 0.** -/
theorem cw8_ram (W : Int × Int → Int × Int) (n : Nat) : HeckeMult8.cw8 W (2 * n) = (Quad.quad LibInt.intR (-2)).zero := by
  unfold HeckeMult8.cw8
  rw [sumK_ext (Quad.quad LibInt.intR (-2)) _ (fun _ => (Quad.quad LibInt.intR (-2)).zero) (fun z => by
    rw [HeckeMult8.I8_neg _ _ (fun h => no_prim8 z n h.1 h.2)]; lib_ring)]
  exact HeckeMult8.zsum8 _

end RamS

#print axioms RamS.odd_sq
#print axioms RamS.no_primG
#print axioms RamS.cwG_ram
#print axioms RamS.no_prim3
#print axioms RamS.cw3_ram
#print axioms RamS.no_prim8
#print axioms RamS.cw8_ram
