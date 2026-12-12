/-
  lang/HeckeMult2 — T48/T50, cycle 629: **the theta series of every multiplicative weight on primary elements of ℤ[√−2] is
  multiplicative**: for w : ℤ[√−2] → ℤ[√−2] with w(αβ) = w(α)w(β) (e.g. w(α) = α^k, the Hecke characters of ℚ(√−2) of ∞-type k),
    c_w(n) = Σ_{α primary, N(α) = n} w(α)   satisfies   c_w(mn) = c_w(m) c_w(n)  for coprime odd m, n.
  Enumeration box2 n = HeckeMult.box n (|a|, |b| ≤ N). (Port of HeckeMult3 with Sq2Unique.)
    abs_le2, pd2_iff, cw2, hecke_mult2, hecke_mult2_pow
  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import lang.Sq2Unique
import lang.HeckeMultW

namespace HeckeMult2

open FTAChain DetChain LibInt LibGcd YMChain FiniteRecChain Sq2Euclid Sq2Unique

abbrev box2 (n : Nat) : List (Int × Int) := HeckeMult.box n

/-- N(z) = n ⇒ |z.1|, |z.2| ≤ n. -/
theorem abs_le2 (z : Int × Int) (n : Nat) (h : en z = Int.ofNat n) : Int.natAbs z.1 ≤ n ∧ Int.natAbs z.2 ≤ n := by
  have hn : nrm z = n := Int.ofNat.inj (by rw [nrm_cast]; exact h)
  have hn' : Int.natAbs z.1 * Int.natAbs z.1 + 2 * (Int.natAbs z.2 * Int.natAbs z.2) = n := hn
  constructor
  · exact Nat.le_trans (HeckeMult.le_sq _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq hn'))
  · exact Nat.le_trans (HeckeMult.le_sq _) (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ (Nat.le_succ 1))) (Nat.le_add_left _ _)) (Nat.le_of_eq hn'))

def PD2 (n : Nat) (z : Int × Int) : Prop := en z = Int.ofNat n ∧ Prim2 z

theorem prim2_iff (z : Int × Int) :
    ((ZMod.md 1 (Int.natAbs z.2) = 0 ∧ ZMod.md 3 (Int.natAbs (z.1 + z.2 - 1)) = 0) ∨ (ZMod.md 3 (Int.natAbs (z.2 - 1)) = 0 ∧ ZMod.md 1 (Int.natAbs (z.1 - 1)) = 0)) ↔ Prim2 z := by
  constructor
  · intro h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨s, hs⟩ := (HeckeMult.idv_iff 1 _).mpr h1
      obtain ⟨e, he⟩ := (HeckeMult.idv_iff 3 _).mpr h2
      exact Or.inl ⟨s, e, hs, by calc z.1 = (z.1 + z.2 - 1) + 1 - z.2 := by lib_int
                                  _ = _ := by rw [he, hs]; rfl⟩
    · obtain ⟨f, hf⟩ := (HeckeMult.idv_iff 3 _).mpr h1
      obtain ⟨r, hr⟩ := (HeckeMult.idv_iff 1 _).mpr h2
      exact Or.inr ⟨f, r, by calc z.2 = (z.2 - 1) + 1 := by lib_int
                               _ = _ := by rw [hf]; rfl, by calc z.1 = (z.1 - 1) + 1 := by lib_int
                                                              _ = _ := by rw [hr]; rfl⟩
  · intro h
    rcases h with ⟨s, e, hs, he⟩ | ⟨f, r, hf, hr⟩
    · exact Or.inl ⟨(HeckeMult.idv_iff 1 _).mp ⟨s, hs⟩, (HeckeMult.idv_iff 3 _).mp ⟨e, by rw [he, hs]; show 4 * e + 1 - 2 * s + 2 * s - 1 = 4 * e; lib_int⟩⟩
    · exact Or.inr ⟨(HeckeMult.idv_iff 3 _).mp ⟨f, by rw [hf]; show 4 * f + 1 - 1 = 4 * f; lib_int⟩, (HeckeMult.idv_iff 1 _).mp ⟨r, by rw [hr]; show 2 * r + 1 - 1 = 2 * r; lib_int⟩⟩

instance (z : Int × Int) : Decidable (Prim2 z) := decidable_of_iff _ (prim2_iff z)

instance (n : Nat) (z : Int × Int) : Decidable (PD2 n z) := inferInstanceAs (Decidable (_ ∧ _))

theorem zsum2 {A : Type} : ∀ l : List A, sumK (Quad.quad LibInt.intR (-2)) (fun _ => (Quad.quad LibInt.intR (-2)).zero) l = (Quad.quad LibInt.intR (-2)).zero
  | [] => rfl
  | _ :: l => by show (Quad.quad LibInt.intR (-2)).add (Quad.quad LibInt.intR (-2)).zero (sumK (Quad.quad LibInt.intR (-2)) (fun _ => (Quad.quad LibInt.intR (-2)).zero) l) = _; rw [zsum2 l]; exact (Quad.quad LibInt.intR (-2)).zero_add _

def I2 (n : Nat) (z : Int × Int) : Int × Int := if PD2 n z then (Quad.quad LibInt.intR (-2)).one else (Quad.quad LibInt.intR (-2)).zero

theorem I2_pos (n : Nat) (z : Int × Int) (h : PD2 n z) : I2 n z = (Quad.quad LibInt.intR (-2)).one := ite_pos' _ _ h
theorem I2_neg (n : Nat) (z : Int × Int) (h : ¬ PD2 n z) : I2 n z = (Quad.quad LibInt.intR (-2)).zero := ite_neg' _ _ h

/-- c_w(n) = Σ_{α ≡ 1 (3), N(α) = n} w(α). -/
def cw2 (w : Int × Int → Int × Int) (n : Nat) : Int × Int := sumK (Quad.quad LibInt.intR (-2)) (fun z => (Quad.quad LibInt.intR (-2)).mul (I2 n z) (w z)) (box2 n)

/-- **c_w(mn) = c_w(m) c_w(n)** for coprime m, n prime to 3 and multiplicative w on ℤ[ω]. -/
theorem hecke_mult2 (w : Int × Int → Int × Int) (hw : ∀ α β, w ((Quad.quad LibInt.intR (-2)).mul α β) = (Quad.quad LibInt.intR (-2)).mul (w α) (w β)) (m n : Nat) (s t : Int) (hst : s * Int.ofNat (m + 1) + t * Int.ofNat (n + 1) = 1)
    (hm : ∃ k, Int.ofNat (m + 1) = 2 * k + 1) (hn : ∃ k, Int.ofNat (n + 1) = 2 * k + 1) :
    cw2 w ((m + 1) * (n + 1)) = (Quad.quad LibInt.intR (-2)).mul (cw2 w (m + 1)) (cw2 w (n + 1)) := by
  have hM0 : Int.ofNat (m + 1) ≠ 0 := fun e => Nat.noConfusion (Int.ofNat.inj e)
  -- product of primaries of norms m, n is primary of norm mn
  have hprod : ∀ α β, PD2 (m + 1) α → PD2 (n + 1) β → PD2 ((m + 1) * (n + 1)) ((Quad.quad LibInt.intR (-2)).mul α β) := fun α β ⟨h1, p1⟩ ⟨h2, p2⟩ =>
    ⟨by rw [en_mul, h1, h2]; rfl, prim2_mul _ _ p1 p2⟩
  -- Step A: expand c_m c_n with a δ over γ
  have stepA : (Quad.quad LibInt.intR (-2)).mul (cw2 w (m + 1)) (cw2 w (n + 1))
      = sumK (Quad.quad LibInt.intR (-2)) (fun α => sumK (Quad.quad LibInt.intR (-2)) (fun β => sumK (Quad.quad LibInt.intR (-2)) (fun γ => (Quad.quad LibInt.intR (-2)).mul ((Quad.quad LibInt.intR (-2)).mul ((Quad.quad LibInt.intR (-2)).mul (I2 (m + 1) α) (I2 (n + 1) β)) (delta (Quad.quad LibInt.intR (-2)) γ ((Quad.quad LibInt.intR (-2)).mul α β))) (w γ)) (box2 ((m + 1) * (n + 1)))) (box2 (n + 1))) (box2 (m + 1)) := by
    unfold cw2; rw [sumK_mul]
    refine sumK_ext (Quad.quad LibInt.intR (-2)) _ _ (fun α => ?_) _
    rw [mul_sumK]
    refine sumK_ext (Quad.quad LibInt.intR (-2)) _ _ (fun β => ?_) _
    by_cases hα : PD2 (m + 1) α
    · by_cases hβ : PD2 (n + 1) β
      · rw [I2_pos _ _ hα, I2_pos _ _ hβ]
        have hb := abs_le2 _ _ (hprod α β hα hβ).1
        have e := HeckeMult.pick_box (Quad.quad LibInt.intR (-2)) (fun γ => w γ) ((Quad.quad LibInt.intR (-2)).mul α β) _ hb.1 hb.2
        rw [show sumK (Quad.quad LibInt.intR (-2)) (fun γ => (Quad.quad LibInt.intR (-2)).mul ((Quad.quad LibInt.intR (-2)).mul ((Quad.quad LibInt.intR (-2)).mul (Quad.quad LibInt.intR (-2)).one (Quad.quad LibInt.intR (-2)).one) (delta (Quad.quad LibInt.intR (-2)) γ ((Quad.quad LibInt.intR (-2)).mul α β))) (w γ)) (box2 ((m + 1) * (n + 1)))
            = sumK (Quad.quad LibInt.intR (-2)) (fun γ => (Quad.quad LibInt.intR (-2)).mul (delta (Quad.quad LibInt.intR (-2)) γ ((Quad.quad LibInt.intR (-2)).mul α β)) (w γ)) (box2 ((m + 1) * (n + 1))) from sumK_ext (Quad.quad LibInt.intR (-2)) _ _ (fun γ => by lib_ring) _, e, hw]
        lib_ring
      · rw [I2_neg _ _ hβ]
        rw [sumK_ext (Quad.quad LibInt.intR (-2)) _ _ (fun γ => show (Quad.quad LibInt.intR (-2)).mul ((Quad.quad LibInt.intR (-2)).mul ((Quad.quad LibInt.intR (-2)).mul (I2 (m + 1) α) (Quad.quad LibInt.intR (-2)).zero) (delta (Quad.quad LibInt.intR (-2)) γ ((Quad.quad LibInt.intR (-2)).mul α β))) (w γ) = (Quad.quad LibInt.intR (-2)).zero by lib_ring)]
        rw [zsum2]; lib_ring
    · rw [I2_neg _ _ hα]
      rw [sumK_ext (Quad.quad LibInt.intR (-2)) _ _ (fun γ => show (Quad.quad LibInt.intR (-2)).mul ((Quad.quad LibInt.intR (-2)).mul ((Quad.quad LibInt.intR (-2)).mul (Quad.quad LibInt.intR (-2)).zero (I2 (n + 1) β)) (delta (Quad.quad LibInt.intR (-2)) γ ((Quad.quad LibInt.intR (-2)).mul α β))) (w γ) = (Quad.quad LibInt.intR (-2)).zero by lib_ring)]
      rw [zsum2]; lib_ring

  rw [stepA]
  -- swap to Σ_γ Σ_α Σ_β
  rw [sumK_ext (Quad.quad LibInt.intR (-2)) _ _ (fun α => sumK_swap (Quad.quad LibInt.intR (-2)) _ _ _)]
  rw [sumK_swap (Quad.quad LibInt.intR (-2))]
  unfold cw2
  refine sumK_ext (Quad.quad LibInt.intR (-2)) _ _ (fun γ => ?_) _
  have e1 : sumK (Quad.quad LibInt.intR (-2)) (fun α => sumK (Quad.quad LibInt.intR (-2)) (fun β => (Quad.quad LibInt.intR (-2)).mul ((Quad.quad LibInt.intR (-2)).mul ((Quad.quad LibInt.intR (-2)).mul (I2 (m + 1) α) (I2 (n + 1) β)) (delta (Quad.quad LibInt.intR (-2)) γ ((Quad.quad LibInt.intR (-2)).mul α β))) (w γ)) (box2 (n + 1))) (box2 (m + 1))
      = (Quad.quad LibInt.intR (-2)).mul (sumK (Quad.quad LibInt.intR (-2)) (fun α => sumK (Quad.quad LibInt.intR (-2)) (fun β => (Quad.quad LibInt.intR (-2)).mul ((Quad.quad LibInt.intR (-2)).mul (I2 (m + 1) α) (I2 (n + 1) β)) (delta (Quad.quad LibInt.intR (-2)) γ ((Quad.quad LibInt.intR (-2)).mul α β))) (box2 (n + 1))) (box2 (m + 1))) (w γ) := by
    rw [sumK_mul]; exact sumK_ext (Quad.quad LibInt.intR (-2)) _ _ (fun α => by rw [sumK_mul]) _
  rw [e1]
  by_cases hγ : PD2 ((m + 1) * (n + 1)) γ
  · rw [I2_pos _ _ hγ]
    match prim2_split γ m n s t hγ.1 hst hm hn hγ.2 with
    | ⟨α0, β0, h0, pα0, pβ0, nα0, nβ0⟩ =>
      have pt : ∀ α β, (Quad.quad LibInt.intR (-2)).mul ((Quad.quad LibInt.intR (-2)).mul (I2 (m + 1) α) (I2 (n + 1) β)) (delta (Quad.quad LibInt.intR (-2)) γ ((Quad.quad LibInt.intR (-2)).mul α β)) = (Quad.quad LibInt.intR (-2)).mul (delta (Quad.quad LibInt.intR (-2)) α α0) (delta (Quad.quad LibInt.intR (-2)) β β0) := by
        intro α β
        by_cases hαβ : PD2 (m + 1) α ∧ PD2 (n + 1) β ∧ γ = (Quad.quad LibInt.intR (-2)).mul α β
        · match hαβ with
          | ⟨hα, hβ, hg⟩ =>
            have u := uniq_split2 α β α0 β0 _ _ s t hα.1 nα0 nβ0 hst hM0 hα.2 pα0 (hg.symm.trans h0)
            rw [I2_pos _ _ hα, I2_pos _ _ hβ, ← u.1, ← u.2]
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
            by_cases hα : PD2 (m + 1) α
            · by_cases hβ : PD2 (n + 1) β
              · have hg : ¬ γ = (Quad.quad LibInt.intR (-2)).mul α β := fun hg => hαβ ⟨hα, hβ, hg⟩
                unfold delta; rw [ite_neg' _ _ hg]; lib_ring
              · rw [I2_neg _ _ hβ]; lib_ring
            · rw [I2_neg _ _ hα]; lib_ring
      rw [sumK_ext (Quad.quad LibInt.intR (-2)) _ _ (fun α => sumK_ext (Quad.quad LibInt.intR (-2)) _ _ (fun β => pt α β) _)]
      have ba := abs_le2 α0 _ nα0
      have bb := abs_le2 β0 _ nβ0
      rw [sumK_ext (Quad.quad LibInt.intR (-2)) _ _ (fun α => by rw [← mul_sumK, HeckeMult.count_box (Quad.quad LibInt.intR (-2)) β0 _ bb.1 bb.2])]
      rw [sumK_ext (Quad.quad LibInt.intR (-2)) _ _ (fun α => show (Quad.quad LibInt.intR (-2)).mul (delta (Quad.quad LibInt.intR (-2)) α α0) (Quad.quad LibInt.intR (-2)).one = (Quad.quad LibInt.intR (-2)).mul (delta (Quad.quad LibInt.intR (-2)) α α0) (Quad.quad LibInt.intR (-2)).one from rfl), ← sumK_mul,
        HeckeMult.count_box (Quad.quad LibInt.intR (-2)) α0 _ ba.1 ba.2]
      lib_ring
  · rw [I2_neg _ _ hγ]
    have pt : ∀ α β, (Quad.quad LibInt.intR (-2)).mul ((Quad.quad LibInt.intR (-2)).mul (I2 (m + 1) α) (I2 (n + 1) β)) (delta (Quad.quad LibInt.intR (-2)) γ ((Quad.quad LibInt.intR (-2)).mul α β)) = (Quad.quad LibInt.intR (-2)).zero := by
      intro α β
      by_cases hα : PD2 (m + 1) α
      · by_cases hβ : PD2 (n + 1) β
        · have hg : ¬ γ = (Quad.quad LibInt.intR (-2)).mul α β := fun hg => hγ (by rw [hg]; exact hprod α β hα hβ)
          unfold delta; rw [ite_neg' _ _ hg]; lib_ring
        · rw [I2_neg _ _ hβ]; lib_ring
      · rw [I2_neg _ _ hα]; lib_ring
    rw [sumK_ext (Quad.quad LibInt.intR (-2)) _ _ (fun α => sumK_ext (Quad.quad LibInt.intR (-2)) _ _ (fun β => pt α β) _)]
    rw [sumK_ext (Quad.quad LibInt.intR (-2)) _ _ (fun α => zsum2 _), zsum2]

/-- **The Hecke characters α ↦ α^k of ℚ(√−3)**: c_k(mn) = c_k(m) c_k(n). -/
theorem hecke_mult2_pow (k : Nat) (m n : Nat) (s t : Int) (hst : s * Int.ofNat (m + 1) + t * Int.ofNat (n + 1) = 1)
    (hm : ∃ k, Int.ofNat (m + 1) = 2 * k + 1) (hn : ∃ k, Int.ofNat (n + 1) = 2 * k + 1) :
    cw2 (fun z => Frobenius.pw (Quad.quad LibInt.intR (-2)) z k) ((m + 1) * (n + 1)) =
      (Quad.quad LibInt.intR (-2)).mul (cw2 (fun z => Frobenius.pw (Quad.quad LibInt.intR (-2)) z k) (m + 1)) (cw2 (fun z => Frobenius.pw (Quad.quad LibInt.intR (-2)) z k) (n + 1)) :=
  hecke_mult2 _ (fun α β => Frobenius.pw_mul _ α β k) m n s t hst hm hn

end HeckeMult2

#print axioms HeckeMult2.abs_le2
#print axioms HeckeMult2.prim2_iff
#print axioms HeckeMult2.zsum2
#print axioms HeckeMult2.I2_pos
#print axioms HeckeMult2.I2_neg
#print axioms HeckeMult2.hecke_mult2
#print axioms HeckeMult2.hecke_mult2_pow
#print axioms HeckeMult2.cw2
