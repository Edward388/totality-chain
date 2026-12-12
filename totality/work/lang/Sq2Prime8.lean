/-
  lang/Sq2Prime8 — T48/T50, cycle 633: ℤ[√−2] above a split prime p = a² + 2b²:
    eprime_div    N(π) = p prime ⇒ π prime;   cj_mul, cj_cj
    factor3       N(α) = p^k ⇒ α = u π^j π̄^l
    primary_only3 π, α ∈ H8 (Sq2Prim8), N(α) = p^k ⇒ α = π^j π̄^l   (H8 is conjugation-stable, prim8_cj)
  (Port of EisPrime3.)
  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import lang.HeckeMult8

namespace Sq2Prime8

open FTAChain DetChain LibInt Sq2Euclid Sq2Prim8 Sq2Unique8 Frobenius

variable (P : Nat)

theorem nrm_mul (x y : Int × Int) : nrm ((Quad.quad LibInt.intR (-2)).mul x y) = nrm x * nrm y :=
  Int.ofNat.inj (by show Int.ofNat _ = Int.ofNat (nrm x) * Int.ofNat (nrm y); rw [nrm_cast, nrm_cast, nrm_cast, en_mul])

theorem unit_inv (u : Int × Int) (h : nrm u = 1) : (Quad.quad LibInt.intR (-2)).mul u (cj u) = (Quad.quad LibInt.intR (-2)).one := by
  rw [mul_cj, ← nrm_cast, h]; rfl

/-- **An element of prime norm is prime.** -/
theorem eprime_div (hp : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1) (π : Int × Int) (hπ : nrm π = P + 1 + 1) (x y : Int × Int)
    (h : Dvd' π ((Quad.quad LibInt.intR (-2)).mul x y)) : Dvd' π x ∨ Dvd' π y := by
  match egcd_exists _ π x (Nat.le_refl _) with
  | ⟨d, X, Y, hd, ⟨c1, hc1⟩, ⟨c2, hc2⟩⟩ =>
    have hdc : nrm d * nrm c1 = P + 1 + 1 := by rw [← nrm_mul, ← hc1, hπ]
    cases hp (nrm d) ⟨nrm c1, by rw [← hdc]; lib_nat⟩ with
    | inl h1 =>
      refine Or.inr (eeuclid π x y ((Quad.quad LibInt.intR (-2)).mul (cj d) X) ((Quad.quad LibInt.intR (-2)).mul (cj d) Y) ?_ h)
      rw [show (Quad.quad LibInt.intR (-2)).add ((Quad.quad LibInt.intR (-2)).mul ((Quad.quad LibInt.intR (-2)).mul (cj d) X) π) ((Quad.quad LibInt.intR (-2)).mul ((Quad.quad LibInt.intR (-2)).mul (cj d) Y) x)
          = (Quad.quad LibInt.intR (-2)).mul (cj d) ((Quad.quad LibInt.intR (-2)).add ((Quad.quad LibInt.intR (-2)).mul X π) ((Quad.quad LibInt.intR (-2)).mul Y x)) by lib_ring,
        ← hd, (Quad.quad LibInt.intR (-2)).mul_comm, unit_inv d h1]
    | inr h1 =>
      have nc : nrm c1 = 1 := by
        have e : (P + 1 + 1) * nrm c1 = (P + 1 + 1) * 1 := by rw [← h1, hdc, h1]; lib_nat
        exact Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ _) e
      refine Or.inl ⟨(Quad.quad LibInt.intR (-2)).mul (cj c1) c2, ?_⟩
      have hd' : d = (Quad.quad LibInt.intR (-2)).mul π (cj c1) := by
        rw [hc1]
        calc d = (Quad.quad LibInt.intR (-2)).mul d (Quad.quad LibInt.intR (-2)).one := by lib_ring
          _ = _ := by rw [← unit_inv c1 nc]; lib_ring
      rw [hc2, hd']; lib_ring

theorem cj_mul (x y : Int × Int) : cj ((Quad.quad LibInt.intR (-2)).mul x y) = (Quad.quad LibInt.intR (-2)).mul (cj x) (cj y) := by
  apply Prod.ext
  · show x.1 * y.1 + -2 * (x.2 * y.2) = x.1 * y.1 + -2 * (-x.2 * -y.2)
    lib_int
  · show -(x.1 * y.2 + x.2 * y.1) = x.1 * -y.2 + -x.2 * y.1
    lib_int

theorem cj_cj (z : Int × Int) : cj (cj z) = z := by
  apply Prod.ext
  · rfl
  · show - -z.2 = z.2; lib_int

theorem nrm_cj (z : Int × Int) : nrm (cj z) = nrm z := Int.ofNat.inj (by rw [nrm_cast, nrm_cast, en_cj])

theorem nrm_one_eq (z : Int × Int) (h : nrm z = 1) : en z = 1 := by rw [← nrm_cast, h]; rfl

/-- **Factorisation above a split prime.** -/
theorem factor3 (hp : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1) (π : Int × Int) (hπ : nrm π = P + 1 + 1) : ∀ k (α : Int × Int),
    nrm α = (P + 1 + 1) ^ k → ∃ u j l, nrm u = 1 ∧ j + l = k ∧
      α = (Quad.quad LibInt.intR (-2)).mul u ((Quad.quad LibInt.intR (-2)).mul (pw (Quad.quad LibInt.intR (-2)) π j) (pw (Quad.quad LibInt.intR (-2)) (cj π) l))
  | 0, α, h => ⟨α, 0, 0, h, rfl, by show α = (Quad.quad LibInt.intR (-2)).mul α ((Quad.quad LibInt.intR (-2)).mul (Quad.quad LibInt.intR (-2)).one (Quad.quad LibInt.intR (-2)).one); lib_ring⟩
  | k + 1, α, h => by
    -- π | α ᾱ
    have hdiv : Dvd' π ((Quad.quad LibInt.intR (-2)).mul α (cj α)) := by
      refine ⟨(Quad.quad LibInt.intR (-2)).mul (cj π) (Int.ofNat ((P + 1 + 1) ^ k), 0), ?_⟩
      rw [mul_cj, ← nrm_cast, h]
      rw [show (Quad.quad LibInt.intR (-2)).mul π ((Quad.quad LibInt.intR (-2)).mul (cj π) (Int.ofNat ((P + 1 + 1) ^ k), 0)) =
        (Quad.quad LibInt.intR (-2)).mul ((Quad.quad LibInt.intR (-2)).mul π (cj π)) (Int.ofNat ((P + 1 + 1) ^ k), 0) by lib_ring, mul_cj, ← nrm_cast, hπ]
      apply Prod.ext
      · show Int.ofNat ((P + 1 + 1) ^ k * (P + 1 + 1)) = Int.ofNat (P + 1 + 1) * Int.ofNat ((P + 1 + 1) ^ k) + -(0 * 0)
        show Int.ofNat ((P + 1 + 1) ^ k) * Int.ofNat (P + 1 + 1) = _; lib_int
      · show (0 : Int) = Int.ofNat (P + 1 + 1) * 0 + 0 * Int.ofNat ((P + 1 + 1) ^ k) + -(0 * 0); lib_int
    have cancel : ∀ β : Int × Int, nrm ((Quad.quad LibInt.intR (-2)).mul π β) = (P + 1 + 1) ^ (k + 1) → nrm β = (P + 1 + 1) ^ k := fun β hb => by
      rw [nrm_mul, hπ] at hb
      exact Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ _) (hb.trans (Nat.mul_comm ((P + 1 + 1) ^ k) (P + 1 + 1)))
    cases eprime_div P hp π hπ α (cj α) hdiv with
    | inl hα =>
      obtain ⟨β, hβ⟩ := hα
      obtain ⟨u, j, l, hu, hjl, he⟩ := factor3 hp π hπ k β (cancel β (by rw [← hβ]; exact h))
      refine ⟨u, j + 1, l, hu, by rw [← hjl]; lib_nat, ?_⟩
      rw [hβ, he]; show _ = (Quad.quad LibInt.intR (-2)).mul u ((Quad.quad LibInt.intR (-2)).mul ((Quad.quad LibInt.intR (-2)).mul (pw (Quad.quad LibInt.intR (-2)) π j) π) _); lib_ring
    | inr hα =>
      obtain ⟨β, hβ⟩ := hα
      have hα' : α = (Quad.quad LibInt.intR (-2)).mul (cj π) (cj β) := by rw [← cj_mul, ← hβ, cj_cj]
      have hb : nrm (cj β) = (P + 1 + 1) ^ k := by
        rw [nrm_cj]; apply cancel
        rw [← hβ, nrm_cj]; exact h
      obtain ⟨u, j, l, hu, hjl, he⟩ := factor3 hp π hπ k (cj β) hb
      refine ⟨u, j, l + 1, hu, by rw [← hjl]; lib_nat, ?_⟩
      rw [hα', he]; show _ = (Quad.quad LibInt.intR (-2)).mul u ((Quad.quad LibInt.intR (-2)).mul _ ((Quad.quad LibInt.intR (-2)).mul (pw (Quad.quad LibInt.intR (-2)) (cj π) l) (cj π))); lib_ring

theorem prim8_one : Prim8 (Quad.quad LibInt.intR (-2)).one := Or.inl ⟨0, 0, rfl, rfl⟩

theorem prim8_pow (z : Int × Int) (h : Prim8 z) : ∀ j, Prim8 (pw (Quad.quad LibInt.intR (-2)) z j)
  | 0 => prim8_one
  | j + 1 => prim8_mul _ _ (prim8_pow z h j) h

/-- **The primary elements of norm p^k are the π^j π̄^l.** -/
theorem primary_only3 (hp : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1) (π : Int × Int) (hπ : nrm π = P + 1 + 1) (pπ : Prim8 π)
    (k : Nat) (α : Int × Int) (hα : nrm α = (P + 1 + 1) ^ k) (pα : Prim8 α) :
    ∃ j l, j + l = k ∧ α = (Quad.quad LibInt.intR (-2)).mul (pw (Quad.quad LibInt.intR (-2)) π j) (pw (Quad.quad LibInt.intR (-2)) (cj π) l) := by
  obtain ⟨u, j, l, hu, hjl, he⟩ := factor3 P hp π hπ k α hα
  have pw' := prim8_mul _ _ (prim8_pow π pπ j) (prim8_pow (cj π) (prim8_cj π pπ) l)
  have u1 := unit_one8 u _ (nrm_one_eq u hu) pw' (by rw [← he]; exact pα)
  exact ⟨j, l, hjl, by rw [he, u1]; lib_ring⟩

end Sq2Prime8

#print axioms Sq2Prime8.nrm_mul
#print axioms Sq2Prime8.unit_inv
#print axioms Sq2Prime8.eprime_div
#print axioms Sq2Prime8.cj_mul
#print axioms Sq2Prime8.cj_cj
#print axioms Sq2Prime8.nrm_cj
#print axioms Sq2Prime8.nrm_one_eq
#print axioms Sq2Prime8.factor3
#print axioms Sq2Prime8.prim8_one
#print axioms Sq2Prime8.prim8_pow
#print axioms Sq2Prime8.primary_only3
