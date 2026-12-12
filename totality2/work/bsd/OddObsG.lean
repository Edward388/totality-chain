/-
  bsd/OddObsG.lean — T39 (goal G289f-4h-6, tool): the odd-prime local obstructions of bsd/OddObs for a class (d₁, d)
  with any first coordinate a = d₁. For integers U, V, W, Z with
      e1 : a·U² − n·Z² = d·V²,        e2 : a²d·U² + a·d·n·Z² = W²,
  each lemma concludes p ∣ a·U² and p ∣ Z (against gcd(X, T) = 1, X = aU², T = Z, fin_gen1x). Tables by rfl.
    dvd_aU            p ∣ U ⇒ p ∣ a·U²
    fin_gen1x         FinObs1.fin_gen1 with the conclusion p ∣ d₁U² ∧ p ∣ T
    case_aG           p ∣ n = p·n₁, p ∤ n₁, a·u² − d·v² anisotropic mod p
    case_cG           p ∤ n, d = p·d₁ (tables 2a²d₁·u², 2ad₁n·z²)
    case_b0G, case_b1G, case_b2G   n = p·n₁, d = p·d₁, p ∤ a
    case_pa           p ∣ a, n·z² + d·v² anisotropic mod p
  Lean 4 core plus bsd/OddObs, bsd/FinObs1.
-/
import bsd.OddObs
import bsd.FinObs1

namespace OddObsG
open LibGcd LibInt SqRes Res97b Adic2 OddObs FinObs Assemble3

theorem dvd_aU (p a U : Int) (h : IDv p U) : IDv p (a * (U * U)) := by
  obtain ⟨u, hu⟩ := h
  exact ⟨a * u * U, by rw [hu]; lib_int⟩

theorem p_ndvd_x (p : Nat) (hp : 2 ≤ p) (X T u v : Int) (huv : u * X + v * T = 1)
    (h : IDv (Int.ofNat p) X ∧ IDv (Int.ofNat p) T) : False := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := h
  have e : (1 : Int) = Int.ofNat p * (u * a + v * b) := by rw [← huv, ha, hb]; lib_int
  exact two_le_ne p hp _ e

/-- **fin_gen1 with the conclusion p ∣ d₁U², p ∣ T.** -/
theorem fin_gen1x (N : Nat) (d1 d X T Y u v U V : Int) (hX : X = d1 * (U * U))
    (hXm : X - Int.ofNat N * (T * T) = d * (V * V))
    (hY : Y * Y = X * ((X - Int.ofNat N * (T * T)) * (X + Int.ofNat N * (T * T)))) (huv : u * X + v * T = 1)
    (h0 : X ≠ 0) (h1 : X - Int.ofNat N * (T * T) ≠ 0)
    (hobs : ∀ W : Int, d1 * (U * U) - Int.ofNat N * (T * T) = d * (V * V) →
      (d1 * d1 * d) * (U * U) + (d1 * d * Int.ofNat N) * (T * T) = W * W →
      ∃ p : Nat, 2 ≤ p ∧ IDv (Int.ofNat p) (d1 * (U * U)) ∧ IDv (Int.ofNat p) T) : False := by
  have hU : U ≠ 0 := fun h => h0 (by rw [hX, h] <;> lib_int)
  have hV : V ≠ 0 := fun h => h1 (by rw [hXm, h] <;> lib_int)
  have e : Y * Y = (U * V) * (U * V) * ((d1 * d1 * d) * (U * U) + (d1 * d * Int.ofNat N) * (T * T)) := by
    rw [hY, hXm, hX]; lib_int
  obtain ⟨W, _, hW⟩ := isq_dvd (U * V) Y _ (SqClass.mul_ne_zero' hU hV) e
  have e1 : d1 * (U * U) - Int.ofNat N * (T * T) = d * (V * V) := by rw [← hX]; exact hXm
  obtain ⟨p, hp, hd⟩ := hobs W e1 hW.symm
  rw [← hX] at hd
  exact p_ndvd_x p hp X T u v huv hd

/-- p ∣ n = p·n₁, p ∤ n₁, a·u² − d·v² anisotropic modulo p (table ac ≡ a, dc ≡ −d) -/
theorem case_aG (p ac n1c dc : Nat) (hp : 0 < p) (ht1 : tabQ p ac dc = true) (ht2 : tab1 p n1c = true)
    (a n1 d : Int) (hac : IDv (Int.ofNat p) (Int.ofNat ac - a)) (hn1 : IDv (Int.ofNat p) (Int.ofNat n1c - n1))
    (hd : IDv (Int.ofNat p) (Int.ofNat dc + d))
    (U V Z : Int) (e1 : a * (U * U) - (Int.ofNat p * n1) * (Z * Z) = d * (V * V)) :
    IDv (Int.ofNat p) U ∧ IDv (Int.ofNat p) Z := by
  have e0 : a * (U * U) - (Int.ofNat p * n1) * (Z * Z) - d * (V * V) = 0 := by rw [e1]; lib_int
  have s1 : IDv (Int.ofNat p) (a * (U * U) + (-d) * (V * V)) := by
    refine ⟨n1 * (Z * Z), ?_⟩
    have e : a * (U * U) + (-d) * (V * V)
        = (a * (U * U) - (Int.ofNat p * n1) * (Z * Z) - d * (V * V)) + Int.ofNat p * (n1 * (Z * Z)) := by lib_int
    rw [e, e0]; lib_int
  have hb : IDv (Int.ofNat p) (Int.ofNat dc - -d) := by
    obtain ⟨c, hc⟩ := hd
    exact ⟨c, by rw [← hc]; lib_int⟩
  have ⟨hU, hV⟩ := aniso p ac dc hp ht1 a (-d) U V hac hb s1
  refine ⟨hU, ?_⟩
  obtain ⟨U1, eU⟩ := hU
  obtain ⟨V1, eV⟩ := hV
  have e2 : Int.ofNat p * (n1 * (Z * Z))
      = Int.ofNat p * (Int.ofNat p * (a * (U1 * U1)) - Int.ofNat p * (d * (V1 * V1))) := by
    have e : Int.ofNat p * (n1 * (Z * Z))
        = Int.ofNat p * (Int.ofNat p * (a * (U1 * U1)) - Int.ofNat p * (d * (V1 * V1)))
          - (a * (U * U) - (Int.ofNat p * n1) * (Z * Z) - d * (V * V)) := by rw [eU, eV]; lib_int
    rw [e, e0]; lib_int
  have e3 := CopReduce.int_cancel (ofNat_ne p hp) e2
  exact zero1 p n1c hp ht2 n1 Z hn1 ⟨a * (U1 * U1) - d * (V1 * V1), by rw [e3]; lib_int⟩

/-- p ∤ n, d = p·d₁ (tables: 2a²d₁·u² and 2ad₁n·z² vanish only at 0, and 1·w²) -/
theorem case_cG (p c2 c3 : Nat) (hp : 0 < p) (t1 : tab1 p 1 = true) (t2 : tab1 p c2 = true) (t3 : tab1 p c3 = true)
    (a n d1 : Int) (h2 : IDv (Int.ofNat p) (Int.ofNat c2 - 2 * a * a * d1))
    (h3 : IDv (Int.ofNat p) (Int.ofNat c3 - 2 * a * d1 * n))
    (U V W Z : Int) (e1 : a * (U * U) - n * (Z * Z) = (Int.ofNat p * d1) * (V * V))
    (e2 : (a * a * (Int.ofNat p * d1)) * (U * U) + (a * (Int.ofNat p * d1) * n) * (Z * Z) = W * W) :
    IDv (Int.ofNat p) U ∧ IDv (Int.ofNat p) Z := by
  have h1 : IDv (Int.ofNat p) (Int.ofNat 1 - 1) := ⟨0, by lib_int⟩
  have hW : IDv (Int.ofNat p) W :=
    zero1 p 1 hp t1 1 W h1 ⟨a * a * d1 * (U * U) + a * d1 * n * (Z * Z), by rw [← e2]; lib_int⟩
  obtain ⟨W1, eW⟩ := hW
  have e3 : Int.ofNat p * (a * d1 * (a * (U * U) + n * (Z * Z))) = Int.ofNat p * (Int.ofNat p * (W1 * W1)) := by
    have e : Int.ofNat p * (a * d1 * (a * (U * U) + n * (Z * Z)))
        = (a * a * (Int.ofNat p * d1)) * (U * U) + (a * (Int.ofNat p * d1) * n) * (Z * Z) := by lib_int
    rw [e, e2, eW]; lib_int
  have e4 := CopReduce.int_cancel (ofNat_ne p hp) e3
  have sA : IDv (Int.ofNat p) (a * d1 * (a * (U * U) + n * (Z * Z))) := ⟨W1 * W1, e4⟩
  have sB : IDv (Int.ofNat p) (a * d1 * (a * (U * U) - n * (Z * Z))) :=
    ⟨a * d1 * d1 * (V * V), by rw [e1]; lib_int⟩
  have sU : IDv (Int.ofNat p) ((2 * a * a * d1) * (U * U)) := by
    have e : (2 * a * a * d1) * (U * U)
        = a * d1 * (a * (U * U) + n * (Z * Z)) + a * d1 * (a * (U * U) - n * (Z * Z)) := by lib_int
    rw [e]; exact idv_add' sA sB
  have sZ : IDv (Int.ofNat p) ((2 * a * d1 * n) * (Z * Z)) := by
    have e : (2 * a * d1 * n) * (Z * Z)
        = a * d1 * (a * (U * U) + n * (Z * Z)) - a * d1 * (a * (U * U) - n * (Z * Z)) := by lib_int
    rw [e]; exact idv_sub sA sB
  exact ⟨zero1 p c2 hp t2 (2 * a * a * d1) U h2 sU, zero1 p c3 hp t3 (2 * a * d1 * n) Z h3 sZ⟩

/-- the first step of case b: p ∣ U (p ∤ a), and the reduced equation p·a·U₁² − n₁Z² = d₁V² -/
theorem case_b0G (p ac : Nat) (hp : 0 < p) (t : tab1 p ac = true) (a n1 d1 U V Z : Int)
    (hac : IDv (Int.ofNat p) (Int.ofNat ac - a))
    (e1 : a * (U * U) - (Int.ofNat p * n1) * (Z * Z) = (Int.ofNat p * d1) * (V * V)) :
    ∃ U1, U = Int.ofNat p * U1 ∧ Int.ofNat p * (a * (U1 * U1)) - n1 * (Z * Z) = d1 * (V * V) := by
  have hU : IDv (Int.ofNat p) U :=
    zero1 p ac hp t a U hac ⟨n1 * (Z * Z) + d1 * (V * V), by
      have e : a * (U * U) = (a * (U * U) - (Int.ofNat p * n1) * (Z * Z)) + (Int.ofNat p * n1) * (Z * Z) := by lib_int
      rw [e, e1]; lib_int⟩
  obtain ⟨U1, eU⟩ := hU
  refine ⟨U1, eU, CopReduce.int_cancel (ofNat_ne p hp) ?_⟩
  have e : Int.ofNat p * (Int.ofNat p * (a * (U1 * U1)) - n1 * (Z * Z))
      = a * (U * U) - (Int.ofNat p * n1) * (Z * Z) := by rw [eU]; lib_int
  rw [e, e1]; lib_int

/-- n = p·n₁, d = p·d₁, p ∤ a and n₁·z² + d₁·v² anisotropic modulo p -/
theorem case_b1G (p ac a' b' : Nat) (hp : 0 < p) (t : tab1 p ac = true) (ht : tabQ p a' b' = true)
    (a n1 d1 : Int) (hac : IDv (Int.ofNat p) (Int.ofNat ac - a))
    (ha : IDv (Int.ofNat p) (Int.ofNat a' - n1)) (hb : IDv (Int.ofNat p) (Int.ofNat b' - d1))
    (U V Z : Int) (e1 : a * (U * U) - (Int.ofNat p * n1) * (Z * Z) = (Int.ofNat p * d1) * (V * V)) :
    IDv (Int.ofNat p) U ∧ IDv (Int.ofNat p) Z := by
  obtain ⟨U1, eU, e⟩ := case_b0G p ac hp t a n1 d1 U V Z hac e1
  refine ⟨⟨U1, eU⟩, (aniso p a' b' hp ht n1 d1 Z V ha hb ⟨a * (U1 * U1), ?_⟩).1⟩
  have e' : n1 * (Z * Z) + d1 * (V * V)
      = Int.ofNat p * (a * (U1 * U1)) - (Int.ofNat p * (a * (U1 * U1)) - n1 * (Z * Z) - d1 * (V * V)) := by lib_int
  have e0 : Int.ofNat p * (a * (U1 * U1)) - n1 * (Z * Z) - d1 * (V * V) = 0 := by rw [e]; lib_int
  rw [e', e0]; lib_int

/-- n = p·n₁, d = p·d₁, p ∤ a and a·d₁n₁·z² − w² anisotropic modulo p (table a' ≡ a·d₁·n₁, b' ≡ −1) -/
theorem case_b2G (p ac a' b' : Nat) (hp : 0 < p) (t1 : tab1 p 1 = true) (t : tab1 p ac = true)
    (ht : tabQ p a' b' = true) (a n1 d1 : Int) (hac : IDv (Int.ofNat p) (Int.ofNat ac - a))
    (ha : IDv (Int.ofNat p) (Int.ofNat a' - a * d1 * n1)) (hb : IDv (Int.ofNat p) (Int.ofNat b' + 1))
    (U V W Z : Int) (e1 : a * (U * U) - (Int.ofNat p * n1) * (Z * Z) = (Int.ofNat p * d1) * (V * V))
    (e2 : (a * a * (Int.ofNat p * d1)) * (U * U) + (a * (Int.ofNat p * d1) * (Int.ofNat p * n1)) * (Z * Z) = W * W) :
    IDv (Int.ofNat p) U ∧ IDv (Int.ofNat p) Z := by
  obtain ⟨U1, eU, _⟩ := case_b0G p ac hp t a n1 d1 U V Z hac e1
  have h1 : IDv (Int.ofNat p) (Int.ofNat 1 - 1) := ⟨0, by lib_int⟩
  have eW2 : W * W = Int.ofNat p * (Int.ofNat p * (a * d1 * (Int.ofNat p * (a * (U1 * U1)) + n1 * (Z * Z)))) := by
    rw [← e2, eU]; lib_int
  have hW : IDv (Int.ofNat p) W :=
    zero1 p 1 hp t1 1 W h1
      ⟨Int.ofNat p * (a * d1 * (Int.ofNat p * (a * (U1 * U1)) + n1 * (Z * Z))), by rw [eW2]; lib_int⟩
  obtain ⟨W1, eW⟩ := hW
  have c1 : Int.ofNat p * (Int.ofNat p * (W1 * W1))
      = Int.ofNat p * (Int.ofNat p * (a * d1 * (Int.ofNat p * (a * (U1 * U1)) + n1 * (Z * Z)))) := by
    have e : Int.ofNat p * (Int.ofNat p * (W1 * W1)) = W * W := by rw [eW]; lib_int
    rw [e, eW2]
  have c2 := CopReduce.int_cancel (ofNat_ne p hp) (CopReduce.int_cancel (ofNat_ne p hp) c1)
  have hb' : IDv (Int.ofNat p) (Int.ofNat b' - -1) := by
    obtain ⟨c, hc⟩ := hb
    exact ⟨c, by rw [← hc]; lib_int⟩
  refine ⟨⟨U1, eU⟩, (aniso p a' b' hp ht (a * d1 * n1) (-1) Z W1 ha hb' ⟨-(a * a * d1 * (U1 * U1)), ?_⟩).1⟩
  rw [c2]; lib_int

/-- p ∣ a and n·z² + d·v² anisotropic modulo p: p ∣ a·U² and p ∣ Z -/
theorem case_pa (p nc dc : Nat) (hp : 0 < p) (ht : tabQ p nc dc = true) (a n d : Int)
    (hpa : IDv (Int.ofNat p) a) (hn : IDv (Int.ofNat p) (Int.ofNat nc - n)) (hd : IDv (Int.ofNat p) (Int.ofNat dc - d))
    (U V Z : Int) (e1 : a * (U * U) - n * (Z * Z) = d * (V * V)) :
    IDv (Int.ofNat p) (a * (U * U)) ∧ IDv (Int.ofNat p) Z := by
  obtain ⟨a1, ea⟩ := hpa
  refine ⟨⟨a1 * (U * U), by rw [ea]; lib_int⟩, (aniso p nc dc hp ht n d Z V hn hd ⟨a1 * (U * U), ?_⟩).1⟩
  have e : n * (Z * Z) + d * (V * V) = a * (U * U) - (a * (U * U) - n * (Z * Z) - d * (V * V)) := by lib_int
  have e0 : a * (U * U) - n * (Z * Z) - d * (V * V) = 0 := by rw [e1]; lib_int
  rw [e, e0, ea]; lib_int

end OddObsG

#print axioms OddObsG.dvd_aU
#print axioms OddObsG.p_ndvd_x
#print axioms OddObsG.fin_gen1x
#print axioms OddObsG.case_aG
#print axioms OddObsG.case_cG
#print axioms OddObsG.case_b0G
#print axioms OddObsG.case_b1G
#print axioms OddObsG.case_b2G
#print axioms OddObsG.case_pa
