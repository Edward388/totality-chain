/-
  lang/Uniq19 — T48/T50, cycle 661: the unique splitting into H19-elements (Prim19) in ℤ[(1+√−19)/2]:
    prim19_quot, uniq_split19, prim19_split   (norms prime to 19; port of Sq2Unique)
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.Prim19

namespace Uniq19

open FTAChain DetChain LibInt Euc19 Prim19

/-- y ∈ H19 when x and xy are (19 ∤ N(y)). -/
theorem prim19_quot (x y : Int × Int) (hy : ∀ k, en y ≠ 19 * k) (hx : Prim19 x) (hxy : Prim19 ((Ring19.ring19 LibInt.intR).mul x y)) : Prim19 y := by
  obtain ⟨u, hu, hpu⟩ := normalize y hy
  have h1 : Prim19 ((Ring19.ring19 LibInt.intR).mul u ((Ring19.ring19 LibInt.intR).mul x y)) := by
    rw [show (Ring19.ring19 LibInt.intR).mul u ((Ring19.ring19 LibInt.intR).mul x y) = (Ring19.ring19 LibInt.intR).mul x ((Ring19.ring19 LibInt.intR).mul u y) by lib_ring]
    exact prim_mul _ _ hx hpu
  have hu1 := unit_one u _ hu hxy h1
  rw [hu1, (Ring19.ring19 LibInt.intR).one_mul] at hpu
  exact hpu

/-- **Uniqueness of the primary splitting.** -/
theorem uniq_split19 (α β α' β' : Int × Int) (M N s t : Int) (hα : en α = M) (hα' : en α' = M) (hβ' : en β' = N)
    (hst : s * M + t * N = 1) (hM : M ≠ 0) (pα : Prim19 α) (pα' : Prim19 α') (h : (Ring19.ring19 LibInt.intR).mul α β = (Ring19.ring19 LibInt.intR).mul α' β') :
    α = α' ∧ β = β' := by
  have hco : (Ring19.ring19 LibInt.intR).add ((Ring19.ring19 LibInt.intR).mul ((Ring19.ring19 LibInt.intR).mul (Cop19.emb s) (cj α)) α) ((Ring19.ring19 LibInt.intR).mul ((Ring19.ring19 LibInt.intR).mul (Cop19.emb t) (cj β')) β') = (Ring19.ring19 LibInt.intR).one := by
    rw [show (Ring19.ring19 LibInt.intR).add ((Ring19.ring19 LibInt.intR).mul ((Ring19.ring19 LibInt.intR).mul (Cop19.emb s) (cj α)) α) ((Ring19.ring19 LibInt.intR).mul ((Ring19.ring19 LibInt.intR).mul (Cop19.emb t) (cj β')) β') = (Ring19.ring19 LibInt.intR).add ((Ring19.ring19 LibInt.intR).mul (Cop19.emb s) ((Ring19.ring19 LibInt.intR).mul α (cj α))) ((Ring19.ring19 LibInt.intR).mul (Cop19.emb t) ((Ring19.ring19 LibInt.intR).mul β' (cj β'))) by lib_ring,
      mul_cj, mul_cj, hα, hβ']
    show (Ring19.ring19 LibInt.intR).add ((Ring19.ring19 LibInt.intR).mul (Cop19.emb s) (Cop19.emb M)) ((Ring19.ring19 LibInt.intR).mul (Cop19.emb t) (Cop19.emb N)) = _
    rw [Cop19.emb_mul, Cop19.emb_mul, ← Cop19.emb_add, hst]; rfl
  match eeuclid α β' α' _ _ hco ⟨β, by rw [show (Ring19.ring19 LibInt.intR).mul β' α' = (Ring19.ring19 LibInt.intR).mul α' β' by lib_ring, ← h]⟩ with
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
    have hw1 : w = (Ring19.ring19 LibInt.intR).one :=
      unit_one w α hgw pα (by rw [show (Ring19.ring19 LibInt.intR).mul w α = α' by rw [hw]; lib_ring]; exact pα')
    have hαα : α = α' := by rw [hw, hw1]; lib_ring
    refine ⟨hαα, ?_⟩
    have h0 : (Ring19.ring19 LibInt.intR).mul α ((Ring19.ring19 LibInt.intR).add β ((Ring19.ring19 LibInt.intR).neg β')) = (Ring19.ring19 LibInt.intR).zero := by
      rw [show (Ring19.ring19 LibInt.intR).mul α ((Ring19.ring19 LibInt.intR).add β ((Ring19.ring19 LibInt.intR).neg β')) = (Ring19.ring19 LibInt.intR).add ((Ring19.ring19 LibInt.intR).mul α β) ((Ring19.ring19 LibInt.intR).neg ((Ring19.ring19 LibInt.intR).mul α β')) by lib_ring, h, ← hαα]; lib_ring
    have := Cop19.cancel_left α _ (by rw [hα]; exact hM) h0
    calc β = (Ring19.ring19 LibInt.intR).add ((Ring19.ring19 LibInt.intR).add β ((Ring19.ring19 LibInt.intR).neg β')) β' := by lib_ring
      _ = β' := by rw [this]; lib_ring

/-- **Existence of the primary splitting.** -/
theorem prim19_split (γ : Int × Int) (m n : Nat) (s t : Int) (hγ : en γ = Int.ofNat ((m + 1) * (n + 1)))
    (hst : s * Int.ofNat (m + 1) + t * Int.ofNat (n + 1) = 1) (hm : ∀ k, Int.ofNat (m + 1) ≠ 19 * k) (hn : ∀ k, Int.ofNat (n + 1) ≠ 19 * k)
    (pγ : Prim19 γ) : ∃ α β, γ = (Ring19.ring19 LibInt.intR).mul α β ∧ Prim19 α ∧ Prim19 β ∧ en α = Int.ofNat (m + 1) ∧ en β = Int.ofNat (n + 1) := by
  match Cop19.ecoprime_split γ m n s t hγ hst with
  | ⟨α0, β0, h0, hα0, hβ0⟩ =>
    match normalize α0 (by rw [hα0]; exact hm) with
    | ⟨u, gu, pu⟩ =>
      have uc : (Ring19.ring19 LibInt.intR).mul u (cj u) = (Ring19.ring19 LibInt.intR).one := by rw [mul_cj, gu]; rfl
      have hβn : en ((Ring19.ring19 LibInt.intR).mul (cj u) β0) = Int.ofNat (n + 1) := by
        rw [en_mul, show en (cj u) = en u from en_cj u, gu, hβ0]; lib_int
      have hsplit : γ = (Ring19.ring19 LibInt.intR).mul ((Ring19.ring19 LibInt.intR).mul u α0) ((Ring19.ring19 LibInt.intR).mul (cj u) β0) := by
        rw [h0, show (Ring19.ring19 LibInt.intR).mul ((Ring19.ring19 LibInt.intR).mul u α0) ((Ring19.ring19 LibInt.intR).mul (cj u) β0) = (Ring19.ring19 LibInt.intR).mul ((Ring19.ring19 LibInt.intR).mul u (cj u)) ((Ring19.ring19 LibInt.intR).mul α0 β0) by lib_ring, uc]; lib_ring
      refine ⟨(Ring19.ring19 LibInt.intR).mul u α0, (Ring19.ring19 LibInt.intR).mul (cj u) β0, hsplit, pu,
        prim19_quot _ _ (by rw [hβn]; exact hn) pu (by rw [← hsplit]; exact pγ),
        by rw [en_mul, gu, hα0]; lib_int, hβn⟩

end Uniq19

#print axioms Uniq19.prim19_quot
#print axioms Uniq19.uniq_split19
#print axioms Uniq19.prim19_split
