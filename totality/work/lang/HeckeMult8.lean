/-
  lang/HeckeMult8 — T48/T50, cycle 632: **the theta series of 256a's Hecke character class**: for every multiplicative w on ℤ[√−2],
    c_w(n) = Σ_{α ∈ H8, N(α) = n} w(α)  is multiplicative on coprime odd m, n  (HeckeMult2 with the class H8 of Sq2Prim8).
  For w = id, c(p) = 2a for p = a² + 2b² (π = a + b√−2 ∈ H8) — the a_p of y² = x³ + 4x² + 2x (checked numerically).
  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import lang.Sq2Unique8
import lang.HeckeMultW

namespace HeckeMult8

open FTAChain DetChain LibInt LibGcd YMChain FiniteRecChain Sq2Euclid Sq2Prim8 Sq2Unique8

abbrev box8 (n : Nat) : List (Int × Int) := HeckeMult.box n

/-- N(z) = n ⇒ |z.1|, |z.2| ≤ n. -/
theorem abs_le8 (z : Int × Int) (n : Nat) (h : en z = Int.ofNat n) : Int.natAbs z.1 ≤ n ∧ Int.natAbs z.2 ≤ n := by
  have hn : nrm z = n := Int.ofNat.inj (by rw [nrm_cast]; exact h)
  have hn' : Int.natAbs z.1 * Int.natAbs z.1 + 2 * (Int.natAbs z.2 * Int.natAbs z.2) = n := hn
  constructor
  · exact Nat.le_trans (HeckeMult.le_sq _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq hn'))
  · exact Nat.le_trans (HeckeMult.le_sq _) (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ (Nat.le_succ 1))) (Nat.le_add_left _ _)) (Nat.le_of_eq hn'))

def PD8 (n : Nat) (z : Int × Int) : Prop := en z = Int.ofNat n ∧ Prim8 z

theorem prim8_iff (z : Int × Int) : ((ZMod.md 7 (Int.natAbs (z.1 - 1)) = 0 ∧ ZMod.md 3 (Int.natAbs (z.2 - 0)) = 0) ∨ (ZMod.md 7 (Int.natAbs (z.1 - 3)) = 0 ∧ ZMod.md 3 (Int.natAbs (z.2 - 0)) = 0) ∨ (ZMod.md 7 (Int.natAbs (z.1 - 5)) = 0 ∧ ZMod.md 3 (Int.natAbs (z.2 - 1)) = 0) ∨ (ZMod.md 7 (Int.natAbs (z.1 - 5)) = 0 ∧ ZMod.md 3 (Int.natAbs (z.2 - 2)) = 0) ∨ (ZMod.md 7 (Int.natAbs (z.1 - 5)) = 0 ∧ ZMod.md 3 (Int.natAbs (z.2 - 3)) = 0) ∨ (ZMod.md 7 (Int.natAbs (z.1 - 7)) = 0 ∧ ZMod.md 3 (Int.natAbs (z.2 - 1)) = 0) ∨ (ZMod.md 7 (Int.natAbs (z.1 - 7)) = 0 ∧ ZMod.md 3 (Int.natAbs (z.2 - 2)) = 0) ∨ (ZMod.md 7 (Int.natAbs (z.1 - 7)) = 0 ∧ ZMod.md 3 (Int.natAbs (z.2 - 3)) = 0)) ↔ Prim8 z := by
  constructor
  · intro h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨e, he⟩ := (HeckeMult.idv_iff 7 _).mpr h1
      obtain ⟨f, hf⟩ := (HeckeMult.idv_iff 3 _).mpr h2
      exact (Or.inl ⟨e, f, by calc z.1 = (z.1 - 1) + 1 := by lib_int
          _ = _ := by rw [he]; rfl, by calc z.2 = (z.2 - 0) + 0 := by lib_int
          _ = _ := by rw [hf]; rfl⟩)
    · obtain ⟨e, he⟩ := (HeckeMult.idv_iff 7 _).mpr h1
      obtain ⟨f, hf⟩ := (HeckeMult.idv_iff 3 _).mpr h2
      exact (Or.inr (Or.inl ⟨e, f, by calc z.1 = (z.1 - 3) + 3 := by lib_int
          _ = _ := by rw [he]; rfl, by calc z.2 = (z.2 - 0) + 0 := by lib_int
          _ = _ := by rw [hf]; rfl⟩))
    · obtain ⟨e, he⟩ := (HeckeMult.idv_iff 7 _).mpr h1
      obtain ⟨f, hf⟩ := (HeckeMult.idv_iff 3 _).mpr h2
      exact (Or.inr (Or.inr (Or.inl ⟨e, f, by calc z.1 = (z.1 - 5) + 5 := by lib_int
          _ = _ := by rw [he]; rfl, by calc z.2 = (z.2 - 1) + 1 := by lib_int
          _ = _ := by rw [hf]; rfl⟩)))
    · obtain ⟨e, he⟩ := (HeckeMult.idv_iff 7 _).mpr h1
      obtain ⟨f, hf⟩ := (HeckeMult.idv_iff 3 _).mpr h2
      exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, f, by calc z.1 = (z.1 - 5) + 5 := by lib_int
          _ = _ := by rw [he]; rfl, by calc z.2 = (z.2 - 2) + 2 := by lib_int
          _ = _ := by rw [hf]; rfl⟩))))
    · obtain ⟨e, he⟩ := (HeckeMult.idv_iff 7 _).mpr h1
      obtain ⟨f, hf⟩ := (HeckeMult.idv_iff 3 _).mpr h2
      exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, f, by calc z.1 = (z.1 - 5) + 5 := by lib_int
          _ = _ := by rw [he]; rfl, by calc z.2 = (z.2 - 3) + 3 := by lib_int
          _ = _ := by rw [hf]; rfl⟩)))))
    · obtain ⟨e, he⟩ := (HeckeMult.idv_iff 7 _).mpr h1
      obtain ⟨f, hf⟩ := (HeckeMult.idv_iff 3 _).mpr h2
      exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, f, by calc z.1 = (z.1 - 7) + 7 := by lib_int
          _ = _ := by rw [he]; rfl, by calc z.2 = (z.2 - 1) + 1 := by lib_int
          _ = _ := by rw [hf]; rfl⟩))))))
    · obtain ⟨e, he⟩ := (HeckeMult.idv_iff 7 _).mpr h1
      obtain ⟨f, hf⟩ := (HeckeMult.idv_iff 3 _).mpr h2
      exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, f, by calc z.1 = (z.1 - 7) + 7 := by lib_int
          _ = _ := by rw [he]; rfl, by calc z.2 = (z.2 - 2) + 2 := by lib_int
          _ = _ := by rw [hf]; rfl⟩)))))))
    · obtain ⟨e, he⟩ := (HeckeMult.idv_iff 7 _).mpr h1
      obtain ⟨f, hf⟩ := (HeckeMult.idv_iff 3 _).mpr h2
      exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e, f, by calc z.1 = (z.1 - 7) + 7 := by lib_int
          _ = _ := by rw [he]; rfl, by calc z.2 = (z.2 - 3) + 3 := by lib_int
          _ = _ := by rw [hf]; rfl⟩)))))))
  · intro h
    rcases h with ⟨e, f, h1, h2⟩ | ⟨e, f, h1, h2⟩ | ⟨e, f, h1, h2⟩ | ⟨e, f, h1, h2⟩ | ⟨e, f, h1, h2⟩ | ⟨e, f, h1, h2⟩ | ⟨e, f, h1, h2⟩ | ⟨e, f, h1, h2⟩
    · exact (Or.inl ⟨(HeckeMult.idv_iff 7 _).mp ⟨e, by rw [h1]; show 8 * e + 1 - 1 = 8 * e; lib_int⟩, (HeckeMult.idv_iff 3 _).mp ⟨f, by rw [h2]; show 4 * f + 0 - 0 = 4 * f; lib_int⟩⟩)
    · exact (Or.inr (Or.inl ⟨(HeckeMult.idv_iff 7 _).mp ⟨e, by rw [h1]; show 8 * e + 3 - 3 = 8 * e; lib_int⟩, (HeckeMult.idv_iff 3 _).mp ⟨f, by rw [h2]; show 4 * f + 0 - 0 = 4 * f; lib_int⟩⟩))
    · exact (Or.inr (Or.inr (Or.inl ⟨(HeckeMult.idv_iff 7 _).mp ⟨e, by rw [h1]; show 8 * e + 5 - 5 = 8 * e; lib_int⟩, (HeckeMult.idv_iff 3 _).mp ⟨f, by rw [h2]; show 4 * f + 1 - 1 = 4 * f; lib_int⟩⟩)))
    · exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(HeckeMult.idv_iff 7 _).mp ⟨e, by rw [h1]; show 8 * e + 5 - 5 = 8 * e; lib_int⟩, (HeckeMult.idv_iff 3 _).mp ⟨f, by rw [h2]; show 4 * f + 2 - 2 = 4 * f; lib_int⟩⟩))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(HeckeMult.idv_iff 7 _).mp ⟨e, by rw [h1]; show 8 * e + 5 - 5 = 8 * e; lib_int⟩, (HeckeMult.idv_iff 3 _).mp ⟨f, by rw [h2]; show 4 * f + 3 - 3 = 4 * f; lib_int⟩⟩)))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(HeckeMult.idv_iff 7 _).mp ⟨e, by rw [h1]; show 8 * e + 7 - 7 = 8 * e; lib_int⟩, (HeckeMult.idv_iff 3 _).mp ⟨f, by rw [h2]; show 4 * f + 1 - 1 = 4 * f; lib_int⟩⟩))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(HeckeMult.idv_iff 7 _).mp ⟨e, by rw [h1]; show 8 * e + 7 - 7 = 8 * e; lib_int⟩, (HeckeMult.idv_iff 3 _).mp ⟨f, by rw [h2]; show 4 * f + 2 - 2 = 4 * f; lib_int⟩⟩)))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(HeckeMult.idv_iff 7 _).mp ⟨e, by rw [h1]; show 8 * e + 7 - 7 = 8 * e; lib_int⟩, (HeckeMult.idv_iff 3 _).mp ⟨f, by rw [h2]; show 4 * f + 3 - 3 = 4 * f; lib_int⟩⟩)))))))

instance (z : Int × Int) : Decidable (Prim8 z) := decidable_of_iff _ (prim8_iff z)

instance (n : Nat) (z : Int × Int) : Decidable (PD8 n z) := inferInstanceAs (Decidable (_ ∧ _))

theorem zsum8 {A : Type} : ∀ l : List A, sumK (Quad.quad LibInt.intR (-2)) (fun _ => (Quad.quad LibInt.intR (-2)).zero) l = (Quad.quad LibInt.intR (-2)).zero
  | [] => rfl
  | _ :: l => by show (Quad.quad LibInt.intR (-2)).add (Quad.quad LibInt.intR (-2)).zero (sumK (Quad.quad LibInt.intR (-2)) (fun _ => (Quad.quad LibInt.intR (-2)).zero) l) = _; rw [zsum8 l]; exact (Quad.quad LibInt.intR (-2)).zero_add _

def I8 (n : Nat) (z : Int × Int) : Int × Int := if PD8 n z then (Quad.quad LibInt.intR (-2)).one else (Quad.quad LibInt.intR (-2)).zero

theorem I8_pos (n : Nat) (z : Int × Int) (h : PD8 n z) : I8 n z = (Quad.quad LibInt.intR (-2)).one := ite_pos' _ _ h
theorem I8_neg (n : Nat) (z : Int × Int) (h : ¬ PD8 n z) : I8 n z = (Quad.quad LibInt.intR (-2)).zero := ite_neg' _ _ h

/-- c_w(n) = Σ_{α ≡ 1 (3), N(α) = n} w(α). -/
def cw8 (w : Int × Int → Int × Int) (n : Nat) : Int × Int := sumK (Quad.quad LibInt.intR (-2)) (fun z => (Quad.quad LibInt.intR (-2)).mul (I8 n z) (w z)) (box8 n)

/-- **c_w(mn) = c_w(m) c_w(n)** for coprime m, n prime to 3 and multiplicative w on ℤ[ω]. -/
theorem hecke_mult8 (w : Int × Int → Int × Int) (hw : ∀ α β, w ((Quad.quad LibInt.intR (-2)).mul α β) = (Quad.quad LibInt.intR (-2)).mul (w α) (w β)) (m n : Nat) (s t : Int) (hst : s * Int.ofNat (m + 1) + t * Int.ofNat (n + 1) = 1)
    (hm : ∃ k, Int.ofNat (m + 1) = 2 * k + 1) (hn : ∃ k, Int.ofNat (n + 1) = 2 * k + 1) :
    cw8 w ((m + 1) * (n + 1)) = (Quad.quad LibInt.intR (-2)).mul (cw8 w (m + 1)) (cw8 w (n + 1)) := by
  have hM0 : Int.ofNat (m + 1) ≠ 0 := fun e => Nat.noConfusion (Int.ofNat.inj e)
  -- product of primaries of norms m, n is primary of norm mn
  have hprod : ∀ α β, PD8 (m + 1) α → PD8 (n + 1) β → PD8 ((m + 1) * (n + 1)) ((Quad.quad LibInt.intR (-2)).mul α β) := fun α β ⟨h1, p1⟩ ⟨h2, p2⟩ =>
    ⟨by rw [en_mul, h1, h2]; rfl, prim8_mul _ _ p1 p2⟩
  -- Step A: expand c_m c_n with a δ over γ
  have stepA : (Quad.quad LibInt.intR (-2)).mul (cw8 w (m + 1)) (cw8 w (n + 1))
      = sumK (Quad.quad LibInt.intR (-2)) (fun α => sumK (Quad.quad LibInt.intR (-2)) (fun β => sumK (Quad.quad LibInt.intR (-2)) (fun γ => (Quad.quad LibInt.intR (-2)).mul ((Quad.quad LibInt.intR (-2)).mul ((Quad.quad LibInt.intR (-2)).mul (I8 (m + 1) α) (I8 (n + 1) β)) (delta (Quad.quad LibInt.intR (-2)) γ ((Quad.quad LibInt.intR (-2)).mul α β))) (w γ)) (box8 ((m + 1) * (n + 1)))) (box8 (n + 1))) (box8 (m + 1)) := by
    unfold cw8; rw [sumK_mul]
    refine sumK_ext (Quad.quad LibInt.intR (-2)) _ _ (fun α => ?_) _
    rw [mul_sumK]
    refine sumK_ext (Quad.quad LibInt.intR (-2)) _ _ (fun β => ?_) _
    by_cases hα : PD8 (m + 1) α
    · by_cases hβ : PD8 (n + 1) β
      · rw [I8_pos _ _ hα, I8_pos _ _ hβ]
        have hb := abs_le8 _ _ (hprod α β hα hβ).1
        have e := HeckeMult.pick_box (Quad.quad LibInt.intR (-2)) (fun γ => w γ) ((Quad.quad LibInt.intR (-2)).mul α β) _ hb.1 hb.2
        rw [show sumK (Quad.quad LibInt.intR (-2)) (fun γ => (Quad.quad LibInt.intR (-2)).mul ((Quad.quad LibInt.intR (-2)).mul ((Quad.quad LibInt.intR (-2)).mul (Quad.quad LibInt.intR (-2)).one (Quad.quad LibInt.intR (-2)).one) (delta (Quad.quad LibInt.intR (-2)) γ ((Quad.quad LibInt.intR (-2)).mul α β))) (w γ)) (box8 ((m + 1) * (n + 1)))
            = sumK (Quad.quad LibInt.intR (-2)) (fun γ => (Quad.quad LibInt.intR (-2)).mul (delta (Quad.quad LibInt.intR (-2)) γ ((Quad.quad LibInt.intR (-2)).mul α β)) (w γ)) (box8 ((m + 1) * (n + 1))) from sumK_ext (Quad.quad LibInt.intR (-2)) _ _ (fun γ => by lib_ring) _, e, hw]
        lib_ring
      · rw [I8_neg _ _ hβ]
        rw [sumK_ext (Quad.quad LibInt.intR (-2)) _ _ (fun γ => show (Quad.quad LibInt.intR (-2)).mul ((Quad.quad LibInt.intR (-2)).mul ((Quad.quad LibInt.intR (-2)).mul (I8 (m + 1) α) (Quad.quad LibInt.intR (-2)).zero) (delta (Quad.quad LibInt.intR (-2)) γ ((Quad.quad LibInt.intR (-2)).mul α β))) (w γ) = (Quad.quad LibInt.intR (-2)).zero by lib_ring)]
        rw [zsum8]; lib_ring
    · rw [I8_neg _ _ hα]
      rw [sumK_ext (Quad.quad LibInt.intR (-2)) _ _ (fun γ => show (Quad.quad LibInt.intR (-2)).mul ((Quad.quad LibInt.intR (-2)).mul ((Quad.quad LibInt.intR (-2)).mul (Quad.quad LibInt.intR (-2)).zero (I8 (n + 1) β)) (delta (Quad.quad LibInt.intR (-2)) γ ((Quad.quad LibInt.intR (-2)).mul α β))) (w γ) = (Quad.quad LibInt.intR (-2)).zero by lib_ring)]
      rw [zsum8]; lib_ring

  rw [stepA]
  -- swap to Σ_γ Σ_α Σ_β
  rw [sumK_ext (Quad.quad LibInt.intR (-2)) _ _ (fun α => sumK_swap (Quad.quad LibInt.intR (-2)) _ _ _)]
  rw [sumK_swap (Quad.quad LibInt.intR (-2))]
  unfold cw8
  refine sumK_ext (Quad.quad LibInt.intR (-2)) _ _ (fun γ => ?_) _
  have e1 : sumK (Quad.quad LibInt.intR (-2)) (fun α => sumK (Quad.quad LibInt.intR (-2)) (fun β => (Quad.quad LibInt.intR (-2)).mul ((Quad.quad LibInt.intR (-2)).mul ((Quad.quad LibInt.intR (-2)).mul (I8 (m + 1) α) (I8 (n + 1) β)) (delta (Quad.quad LibInt.intR (-2)) γ ((Quad.quad LibInt.intR (-2)).mul α β))) (w γ)) (box8 (n + 1))) (box8 (m + 1))
      = (Quad.quad LibInt.intR (-2)).mul (sumK (Quad.quad LibInt.intR (-2)) (fun α => sumK (Quad.quad LibInt.intR (-2)) (fun β => (Quad.quad LibInt.intR (-2)).mul ((Quad.quad LibInt.intR (-2)).mul (I8 (m + 1) α) (I8 (n + 1) β)) (delta (Quad.quad LibInt.intR (-2)) γ ((Quad.quad LibInt.intR (-2)).mul α β))) (box8 (n + 1))) (box8 (m + 1))) (w γ) := by
    rw [sumK_mul]; exact sumK_ext (Quad.quad LibInt.intR (-2)) _ _ (fun α => by rw [sumK_mul]) _
  rw [e1]
  by_cases hγ : PD8 ((m + 1) * (n + 1)) γ
  · rw [I8_pos _ _ hγ]
    match prim8_split γ m n s t hγ.1 hst hm hn hγ.2 with
    | ⟨α0, β0, h0, pα0, pβ0, nα0, nβ0⟩ =>
      have pt : ∀ α β, (Quad.quad LibInt.intR (-2)).mul ((Quad.quad LibInt.intR (-2)).mul (I8 (m + 1) α) (I8 (n + 1) β)) (delta (Quad.quad LibInt.intR (-2)) γ ((Quad.quad LibInt.intR (-2)).mul α β)) = (Quad.quad LibInt.intR (-2)).mul (delta (Quad.quad LibInt.intR (-2)) α α0) (delta (Quad.quad LibInt.intR (-2)) β β0) := by
        intro α β
        by_cases hαβ : PD8 (m + 1) α ∧ PD8 (n + 1) β ∧ γ = (Quad.quad LibInt.intR (-2)).mul α β
        · match hαβ with
          | ⟨hα, hβ, hg⟩ =>
            have u := uniq_split8 α β α0 β0 _ _ s t hα.1 nα0 nβ0 hst hM0 hα.2 pα0 (hg.symm.trans h0)
            rw [I8_pos _ _ hα, I8_pos _ _ hβ, ← u.1, ← u.2]
            unfold delta; rw [ite_pos' _ _ hg, ite_pos' _ _ rfl, ite_pos' _ _ rfl]; lib_ring
        · by_cases he : α = α0 ∧ β = β0
          · exfalso; apply hαβ
            rw [he.1, he.2]; exact ⟨⟨nα0, pα0⟩, ⟨nβ0, pβ0⟩, h0⟩
          · have rhs : (Quad.quad LibInt.intR (-2)).mul (delta (Quad.quad LibInt.intR (-2)) α α0) (delta (Quad.quad LibInt.intR (-2)) β β0) = (Quad.quad LibInt.intR (-2)).zero := by
              unfold delta
              by_cases h1 : α = α0
              · rw [ite_neg' _ _ (fun h2 => he ⟨h1, h2⟩), ite_pos' _ _ h1]; lib_ring
              · rw [ite_neg' _ _ h1]; lib_ring
            rw [rhs]
            by_cases hα : PD8 (m + 1) α
            · by_cases hβ : PD8 (n + 1) β
              · have hg : ¬ γ = (Quad.quad LibInt.intR (-2)).mul α β := fun hg => hαβ ⟨hα, hβ, hg⟩
                unfold delta; rw [ite_neg' _ _ hg]; lib_ring
              · rw [I8_neg _ _ hβ]; lib_ring
            · rw [I8_neg _ _ hα]; lib_ring
      rw [sumK_ext (Quad.quad LibInt.intR (-2)) _ _ (fun α => sumK_ext (Quad.quad LibInt.intR (-2)) _ _ (fun β => pt α β) _)]
      have ba := abs_le8 α0 _ nα0
      have bb := abs_le8 β0 _ nβ0
      rw [sumK_ext (Quad.quad LibInt.intR (-2)) _ _ (fun α => by rw [← mul_sumK, HeckeMult.count_box (Quad.quad LibInt.intR (-2)) β0 _ bb.1 bb.2])]
      rw [sumK_ext (Quad.quad LibInt.intR (-2)) _ _ (fun α => show (Quad.quad LibInt.intR (-2)).mul (delta (Quad.quad LibInt.intR (-2)) α α0) (Quad.quad LibInt.intR (-2)).one = (Quad.quad LibInt.intR (-2)).mul (delta (Quad.quad LibInt.intR (-2)) α α0) (Quad.quad LibInt.intR (-2)).one from rfl), ← sumK_mul,
        HeckeMult.count_box (Quad.quad LibInt.intR (-2)) α0 _ ba.1 ba.2]
      lib_ring
  · rw [I8_neg _ _ hγ]
    have pt : ∀ α β, (Quad.quad LibInt.intR (-2)).mul ((Quad.quad LibInt.intR (-2)).mul (I8 (m + 1) α) (I8 (n + 1) β)) (delta (Quad.quad LibInt.intR (-2)) γ ((Quad.quad LibInt.intR (-2)).mul α β)) = (Quad.quad LibInt.intR (-2)).zero := by
      intro α β
      by_cases hα : PD8 (m + 1) α
      · by_cases hβ : PD8 (n + 1) β
        · have hg : ¬ γ = (Quad.quad LibInt.intR (-2)).mul α β := fun hg => hγ (by rw [hg]; exact hprod α β hα hβ)
          unfold delta; rw [ite_neg' _ _ hg]; lib_ring
        · rw [I8_neg _ _ hβ]; lib_ring
      · rw [I8_neg _ _ hα]; lib_ring
    rw [sumK_ext (Quad.quad LibInt.intR (-2)) _ _ (fun α => sumK_ext (Quad.quad LibInt.intR (-2)) _ _ (fun β => pt α β) _)]
    rw [sumK_ext (Quad.quad LibInt.intR (-2)) _ _ (fun α => zsum8 _), zsum8]

/-- **The Hecke characters α ↦ α^k of ℚ(√−3)**: c_k(mn) = c_k(m) c_k(n). -/
theorem hecke_mult8_pow (k : Nat) (m n : Nat) (s t : Int) (hst : s * Int.ofNat (m + 1) + t * Int.ofNat (n + 1) = 1)
    (hm : ∃ k, Int.ofNat (m + 1) = 2 * k + 1) (hn : ∃ k, Int.ofNat (n + 1) = 2 * k + 1) :
    cw8 (fun z => Frobenius.pw (Quad.quad LibInt.intR (-2)) z k) ((m + 1) * (n + 1)) =
      (Quad.quad LibInt.intR (-2)).mul (cw8 (fun z => Frobenius.pw (Quad.quad LibInt.intR (-2)) z k) (m + 1)) (cw8 (fun z => Frobenius.pw (Quad.quad LibInt.intR (-2)) z k) (n + 1)) :=
  hecke_mult8 _ (fun α β => Frobenius.pw_mul _ α β k) m n s t hst hm hn

end HeckeMult8

#print axioms HeckeMult8.abs_le8
#print axioms HeckeMult8.prim8_iff
#print axioms HeckeMult8.zsum8
#print axioms HeckeMult8.I8_pos
#print axioms HeckeMult8.I8_neg
#print axioms HeckeMult8.hecke_mult8
#print axioms HeckeMult8.hecke_mult8_pow
#print axioms HeckeMult8.cw8
