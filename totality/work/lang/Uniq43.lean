/-
  lang/Uniq43 — T48/T50, T48: the unique splitting into H43-elements (Prim43) in ℤ[(1+√−43)/2]:
    prim43_quot, uniq_split43, prim43_split   (norms prime to 43; port of Sq2Unique)
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.Prim43
import lang.Cop43

namespace Uniq43

open FTAChain DetChain LibInt Euc43 Prim43

/-- y ∈ H43 when x and xy are (43 ∤ N(y)). -/
theorem prim43_quot (x y : Int × Int) (hy : ∀ k, en y ≠ 43 * k) (hx : Prim43 x) (hxy : Prim43 ((Ring43.ring43 LibInt.intR).mul x y)) : Prim43 y := by
  obtain ⟨u, hu, hpu⟩ := normalize y hy
  have h1 : Prim43 ((Ring43.ring43 LibInt.intR).mul u ((Ring43.ring43 LibInt.intR).mul x y)) := by
    rw [show (Ring43.ring43 LibInt.intR).mul u ((Ring43.ring43 LibInt.intR).mul x y) = (Ring43.ring43 LibInt.intR).mul x ((Ring43.ring43 LibInt.intR).mul u y) by lib_ring]
    exact prim_mul _ _ hx hpu
  have hu1 := unit_one u _ hu hxy h1
  rw [hu1, (Ring43.ring43 LibInt.intR).one_mul] at hpu
  exact hpu

/-- **Uniqueness of the primary splitting.** -/
theorem uniq_split43 (α β α' β' : Int × Int) (M N s t : Int) (hα : en α = M) (hα' : en α' = M) (hβ' : en β' = N)
    (hst : s * M + t * N = 1) (hM : M ≠ 0) (pα : Prim43 α) (pα' : Prim43 α') (h : (Ring43.ring43 LibInt.intR).mul α β = (Ring43.ring43 LibInt.intR).mul α' β') :
    α = α' ∧ β = β' := by
  have hco : (Ring43.ring43 LibInt.intR).add ((Ring43.ring43 LibInt.intR).mul ((Ring43.ring43 LibInt.intR).mul (Cop43.emb s) (cj α)) α) ((Ring43.ring43 LibInt.intR).mul ((Ring43.ring43 LibInt.intR).mul (Cop43.emb t) (cj β')) β') = (Ring43.ring43 LibInt.intR).one := by
    rw [show (Ring43.ring43 LibInt.intR).add ((Ring43.ring43 LibInt.intR).mul ((Ring43.ring43 LibInt.intR).mul (Cop43.emb s) (cj α)) α) ((Ring43.ring43 LibInt.intR).mul ((Ring43.ring43 LibInt.intR).mul (Cop43.emb t) (cj β')) β') = (Ring43.ring43 LibInt.intR).add ((Ring43.ring43 LibInt.intR).mul (Cop43.emb s) ((Ring43.ring43 LibInt.intR).mul α (cj α))) ((Ring43.ring43 LibInt.intR).mul (Cop43.emb t) ((Ring43.ring43 LibInt.intR).mul β' (cj β'))) by lib_ring,
      mul_cj, mul_cj, hα, hβ']
    show (Ring43.ring43 LibInt.intR).add ((Ring43.ring43 LibInt.intR).mul (Cop43.emb s) (Cop43.emb M)) ((Ring43.ring43 LibInt.intR).mul (Cop43.emb t) (Cop43.emb N)) = _
    rw [Cop43.emb_mul, Cop43.emb_mul, ← Cop43.emb_add, hst]; rfl
  match eeuclid α β' α' _ _ hco ⟨β, by rw [show (Ring43.ring43 LibInt.intR).mul β' α' = (Ring43.ring43 LibInt.intR).mul α' β' by lib_ring, ← h]⟩ with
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
    have hw1 : w = (Ring43.ring43 LibInt.intR).one :=
      unit_one w α hgw pα (by rw [show (Ring43.ring43 LibInt.intR).mul w α = α' by rw [hw]; lib_ring]; exact pα')
    have hαα : α = α' := by rw [hw, hw1]; lib_ring
    refine ⟨hαα, ?_⟩
    have h0 : (Ring43.ring43 LibInt.intR).mul α ((Ring43.ring43 LibInt.intR).add β ((Ring43.ring43 LibInt.intR).neg β')) = (Ring43.ring43 LibInt.intR).zero := by
      rw [show (Ring43.ring43 LibInt.intR).mul α ((Ring43.ring43 LibInt.intR).add β ((Ring43.ring43 LibInt.intR).neg β')) = (Ring43.ring43 LibInt.intR).add ((Ring43.ring43 LibInt.intR).mul α β) ((Ring43.ring43 LibInt.intR).neg ((Ring43.ring43 LibInt.intR).mul α β')) by lib_ring, h, ← hαα]; lib_ring
    have := Cop43.cancel_left α _ (by rw [hα]; exact hM) h0
    calc β = (Ring43.ring43 LibInt.intR).add ((Ring43.ring43 LibInt.intR).add β ((Ring43.ring43 LibInt.intR).neg β')) β' := by lib_ring
      _ = β' := by rw [this]; lib_ring

/-- **Existence of the primary splitting.** -/
theorem prim43_split (γ : Int × Int) (m n : Nat) (s t : Int) (hγ : en γ = Int.ofNat ((m + 1) * (n + 1)))
    (hst : s * Int.ofNat (m + 1) + t * Int.ofNat (n + 1) = 1) (hm : ∀ k, Int.ofNat (m + 1) ≠ 43 * k) (hn : ∀ k, Int.ofNat (n + 1) ≠ 43 * k)
    (pγ : Prim43 γ) : ∃ α β, γ = (Ring43.ring43 LibInt.intR).mul α β ∧ Prim43 α ∧ Prim43 β ∧ en α = Int.ofNat (m + 1) ∧ en β = Int.ofNat (n + 1) := by
  match Cop43.ecoprime_split γ m n s t hγ hst with
  | ⟨α0, β0, h0, hα0, hβ0⟩ =>
    match normalize α0 (by rw [hα0]; exact hm) with
    | ⟨u, gu, pu⟩ =>
      have uc : (Ring43.ring43 LibInt.intR).mul u (cj u) = (Ring43.ring43 LibInt.intR).one := by rw [mul_cj, gu]; rfl
      have hβn : en ((Ring43.ring43 LibInt.intR).mul (cj u) β0) = Int.ofNat (n + 1) := by
        rw [en_mul, show en (cj u) = en u from en_cj u, gu, hβ0]; lib_int
      have hsplit : γ = (Ring43.ring43 LibInt.intR).mul ((Ring43.ring43 LibInt.intR).mul u α0) ((Ring43.ring43 LibInt.intR).mul (cj u) β0) := by
        rw [h0, show (Ring43.ring43 LibInt.intR).mul ((Ring43.ring43 LibInt.intR).mul u α0) ((Ring43.ring43 LibInt.intR).mul (cj u) β0) = (Ring43.ring43 LibInt.intR).mul ((Ring43.ring43 LibInt.intR).mul u (cj u)) ((Ring43.ring43 LibInt.intR).mul α0 β0) by lib_ring, uc]; lib_ring
      refine ⟨(Ring43.ring43 LibInt.intR).mul u α0, (Ring43.ring43 LibInt.intR).mul (cj u) β0, hsplit, pu,
        prim43_quot _ _ (by rw [hβn]; exact hn) pu (by rw [← hsplit]; exact pγ),
        by rw [en_mul, gu, hα0]; lib_int, hβn⟩

end Uniq43

#print axioms Uniq43.prim43_quot
#print axioms Uniq43.uniq_split43
#print axioms Uniq43.prim43_split
