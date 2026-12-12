/-
  lang/Sq2Unique8 — T48/T50, cycle 631: the unique splitting into elements of the class H8 (Sq2Prim8) in ℤ[√−2]:
    prim8_quot, uniq_split8, prim8_split     (Sq2Unique with H8 in place of the mod-4 class)
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.Sq2Prim8

namespace Sq2Unique8

open FTAChain DetChain LibInt Sq2Euclid Sq2Prim8

/-- y is primary when x and xy are (N(y) odd). -/
theorem prim8_quot (x y : Int × Int) (hy : ∃ k, en y = 2 * k + 1) (hx : Prim8 x) (hxy : Prim8 ((Quad.quad LibInt.intR (-2)).mul x y)) : Prim8 y := by
  obtain ⟨k, hk⟩ := hy
  obtain ⟨u, hu, hpu⟩ := normalize8 y k hk
  have h1 : Prim8 ((Quad.quad LibInt.intR (-2)).mul u ((Quad.quad LibInt.intR (-2)).mul x y)) := by
    rw [show (Quad.quad LibInt.intR (-2)).mul u ((Quad.quad LibInt.intR (-2)).mul x y) = (Quad.quad LibInt.intR (-2)).mul x ((Quad.quad LibInt.intR (-2)).mul u y) by lib_ring]
    exact prim8_mul _ _ hx hpu
  have hu1 := unit_one8 u _ hu hxy h1
  rw [hu1, (Quad.quad LibInt.intR (-2)).one_mul] at hpu
  exact hpu

/-- **Uniqueness of the primary splitting.** -/
theorem uniq_split8 (α β α' β' : Int × Int) (M N s t : Int) (hα : en α = M) (hα' : en α' = M) (hβ' : en β' = N)
    (hst : s * M + t * N = 1) (hM : M ≠ 0) (pα : Prim8 α) (pα' : Prim8 α') (h : (Quad.quad LibInt.intR (-2)).mul α β = (Quad.quad LibInt.intR (-2)).mul α' β') :
    α = α' ∧ β = β' := by
  have hco : (Quad.quad LibInt.intR (-2)).add ((Quad.quad LibInt.intR (-2)).mul ((Quad.quad LibInt.intR (-2)).mul (Sq2Coprime.emb s) (cj α)) α) ((Quad.quad LibInt.intR (-2)).mul ((Quad.quad LibInt.intR (-2)).mul (Sq2Coprime.emb t) (cj β')) β') = (Quad.quad LibInt.intR (-2)).one := by
    rw [show (Quad.quad LibInt.intR (-2)).add ((Quad.quad LibInt.intR (-2)).mul ((Quad.quad LibInt.intR (-2)).mul (Sq2Coprime.emb s) (cj α)) α) ((Quad.quad LibInt.intR (-2)).mul ((Quad.quad LibInt.intR (-2)).mul (Sq2Coprime.emb t) (cj β')) β') = (Quad.quad LibInt.intR (-2)).add ((Quad.quad LibInt.intR (-2)).mul (Sq2Coprime.emb s) ((Quad.quad LibInt.intR (-2)).mul α (cj α))) ((Quad.quad LibInt.intR (-2)).mul (Sq2Coprime.emb t) ((Quad.quad LibInt.intR (-2)).mul β' (cj β'))) by lib_ring,
      mul_cj, mul_cj, hα, hβ']
    show (Quad.quad LibInt.intR (-2)).add ((Quad.quad LibInt.intR (-2)).mul (Sq2Coprime.emb s) (Sq2Coprime.emb M)) ((Quad.quad LibInt.intR (-2)).mul (Sq2Coprime.emb t) (Sq2Coprime.emb N)) = _
    rw [Sq2Coprime.emb_mul, Sq2Coprime.emb_mul, ← Sq2Coprime.emb_add, hst]; rfl
  match eeuclid α β' α' _ _ hco ⟨β, by rw [show (Quad.quad LibInt.intR (-2)).mul β' α' = (Quad.quad LibInt.intR (-2)).mul α' β' by lib_ring, ← h]⟩ with
  | ⟨w, hw⟩ =>
    have hgw : en w = 1 := by
      have e : M * en w = M * 1 := by
        calc M * en w = en α * en w := by rw [hα]
          _ = en α' := by rw [← en_mul, ← hw]
          _ = M * 1 := by rw [hα']; lib_int
      have e0 : M * (en w + -1) = 0 := by rw [show M * (en w + -1) = M * en w + -(M * 1) by lib_int, e]; lib_int
      cases int_noZD _ _ e0 with
      | inl h0 => exact absurd h0 hM
      | inr h0 => calc en w = (en w + -1) + 1 := by lib_int
          _ = 1 := by rw [h0]; rfl
    have hw1 : w = (Quad.quad LibInt.intR (-2)).one :=
      unit_one8 w α hgw pα (by rw [show (Quad.quad LibInt.intR (-2)).mul w α = α' by rw [hw]; lib_ring]; exact pα')
    have hαα : α = α' := by rw [hw, hw1]; lib_ring
    refine ⟨hαα, ?_⟩
    have h0 : (Quad.quad LibInt.intR (-2)).mul α ((Quad.quad LibInt.intR (-2)).add β ((Quad.quad LibInt.intR (-2)).neg β')) = (Quad.quad LibInt.intR (-2)).zero := by
      rw [show (Quad.quad LibInt.intR (-2)).mul α ((Quad.quad LibInt.intR (-2)).add β ((Quad.quad LibInt.intR (-2)).neg β')) = (Quad.quad LibInt.intR (-2)).add ((Quad.quad LibInt.intR (-2)).mul α β) ((Quad.quad LibInt.intR (-2)).neg ((Quad.quad LibInt.intR (-2)).mul α β')) by lib_ring, h, ← hαα]; lib_ring
    have := Sq2Coprime.cancel_left α _ (by rw [hα]; exact hM) h0
    calc β = (Quad.quad LibInt.intR (-2)).add ((Quad.quad LibInt.intR (-2)).add β ((Quad.quad LibInt.intR (-2)).neg β')) β' := by lib_ring
      _ = β' := by rw [this]; lib_ring

/-- **Existence of the primary splitting.** -/
theorem prim8_split (γ : Int × Int) (m n : Nat) (s t : Int) (hγ : en γ = Int.ofNat ((m + 1) * (n + 1)))
    (hst : s * Int.ofNat (m + 1) + t * Int.ofNat (n + 1) = 1) (hm : ∃ k, Int.ofNat (m + 1) = 2 * k + 1) (hn : ∃ k, Int.ofNat (n + 1) = 2 * k + 1)
    (pγ : Prim8 γ) : ∃ α β, γ = (Quad.quad LibInt.intR (-2)).mul α β ∧ Prim8 α ∧ Prim8 β ∧ en α = Int.ofNat (m + 1) ∧ en β = Int.ofNat (n + 1) := by
  obtain ⟨km, hkm⟩ := hm
  match Sq2Coprime.ecoprime_split γ m n s t hγ hst with
  | ⟨α0, β0, h0, hα0, hβ0⟩ =>
    match normalize8 α0 km (by rw [hα0]; exact hkm) with
    | ⟨u, gu, pu⟩ =>
      have uc : (Quad.quad LibInt.intR (-2)).mul u (cj u) = (Quad.quad LibInt.intR (-2)).one := by rw [mul_cj, gu]; rfl
      have hβn : en ((Quad.quad LibInt.intR (-2)).mul (cj u) β0) = Int.ofNat (n + 1) := by
        rw [en_mul, show en (cj u) = en u from en_cj u, gu, hβ0]; lib_int
      have hsplit : γ = (Quad.quad LibInt.intR (-2)).mul ((Quad.quad LibInt.intR (-2)).mul u α0) ((Quad.quad LibInt.intR (-2)).mul (cj u) β0) := by
        rw [h0, show (Quad.quad LibInt.intR (-2)).mul ((Quad.quad LibInt.intR (-2)).mul u α0) ((Quad.quad LibInt.intR (-2)).mul (cj u) β0) = (Quad.quad LibInt.intR (-2)).mul ((Quad.quad LibInt.intR (-2)).mul u (cj u)) ((Quad.quad LibInt.intR (-2)).mul α0 β0) by lib_ring, uc]; lib_ring
      refine ⟨(Quad.quad LibInt.intR (-2)).mul u α0, (Quad.quad LibInt.intR (-2)).mul (cj u) β0, hsplit, pu,
        prim8_quot _ _ (by rw [hβn]; exact hn) pu (by rw [← hsplit]; exact pγ),
        by rw [en_mul, gu, hα0]; lib_int, hβn⟩

end Sq2Unique8

#print axioms Sq2Unique8.prim8_quot
#print axioms Sq2Unique8.uniq_split8
#print axioms Sq2Unique8.prim8_split
