/-
  lang/Uniq7 — T48/T50, cycle 641: the unique splitting into H7-elements (Prim7) in ℤ[(1+√−7)/2]:
    prim7_quot, uniq_split7, prim7_split   (norms prime to 7; port of Sq2Unique)
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.Prim7

namespace Uniq7

open FTAChain DetChain LibInt Euc7 Prim7

/-- y ∈ H7 when x and xy are (7 ∤ N(y)). -/
theorem prim7_quot (x y : Int × Int) (hy : ∀ k, en y ≠ 7 * k) (hx : Prim7 x) (hxy : Prim7 ((Ring7.ring7 LibInt.intR).mul x y)) : Prim7 y := by
  obtain ⟨u, hu, hpu⟩ := normalize7 y hy
  have h1 : Prim7 ((Ring7.ring7 LibInt.intR).mul u ((Ring7.ring7 LibInt.intR).mul x y)) := by
    rw [show (Ring7.ring7 LibInt.intR).mul u ((Ring7.ring7 LibInt.intR).mul x y) = (Ring7.ring7 LibInt.intR).mul x ((Ring7.ring7 LibInt.intR).mul u y) by lib_ring]
    exact prim7_mul _ _ hx hpu
  have hu1 := unit_one7 u _ hu hxy h1
  rw [hu1, (Ring7.ring7 LibInt.intR).one_mul] at hpu
  exact hpu

/-- **Uniqueness of the primary splitting.** -/
theorem uniq_split7 (α β α' β' : Int × Int) (M N s t : Int) (hα : en α = M) (hα' : en α' = M) (hβ' : en β' = N)
    (hst : s * M + t * N = 1) (hM : M ≠ 0) (pα : Prim7 α) (pα' : Prim7 α') (h : (Ring7.ring7 LibInt.intR).mul α β = (Ring7.ring7 LibInt.intR).mul α' β') :
    α = α' ∧ β = β' := by
  have hco : (Ring7.ring7 LibInt.intR).add ((Ring7.ring7 LibInt.intR).mul ((Ring7.ring7 LibInt.intR).mul (Cop7.emb s) (cj α)) α) ((Ring7.ring7 LibInt.intR).mul ((Ring7.ring7 LibInt.intR).mul (Cop7.emb t) (cj β')) β') = (Ring7.ring7 LibInt.intR).one := by
    rw [show (Ring7.ring7 LibInt.intR).add ((Ring7.ring7 LibInt.intR).mul ((Ring7.ring7 LibInt.intR).mul (Cop7.emb s) (cj α)) α) ((Ring7.ring7 LibInt.intR).mul ((Ring7.ring7 LibInt.intR).mul (Cop7.emb t) (cj β')) β') = (Ring7.ring7 LibInt.intR).add ((Ring7.ring7 LibInt.intR).mul (Cop7.emb s) ((Ring7.ring7 LibInt.intR).mul α (cj α))) ((Ring7.ring7 LibInt.intR).mul (Cop7.emb t) ((Ring7.ring7 LibInt.intR).mul β' (cj β'))) by lib_ring,
      mul_cj, mul_cj, hα, hβ']
    show (Ring7.ring7 LibInt.intR).add ((Ring7.ring7 LibInt.intR).mul (Cop7.emb s) (Cop7.emb M)) ((Ring7.ring7 LibInt.intR).mul (Cop7.emb t) (Cop7.emb N)) = _
    rw [Cop7.emb_mul, Cop7.emb_mul, ← Cop7.emb_add, hst]; rfl
  match eeuclid α β' α' _ _ hco ⟨β, by rw [show (Ring7.ring7 LibInt.intR).mul β' α' = (Ring7.ring7 LibInt.intR).mul α' β' by lib_ring, ← h]⟩ with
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
    have hw1 : w = (Ring7.ring7 LibInt.intR).one :=
      unit_one7 w α hgw pα (by rw [show (Ring7.ring7 LibInt.intR).mul w α = α' by rw [hw]; lib_ring]; exact pα')
    have hαα : α = α' := by rw [hw, hw1]; lib_ring
    refine ⟨hαα, ?_⟩
    have h0 : (Ring7.ring7 LibInt.intR).mul α ((Ring7.ring7 LibInt.intR).add β ((Ring7.ring7 LibInt.intR).neg β')) = (Ring7.ring7 LibInt.intR).zero := by
      rw [show (Ring7.ring7 LibInt.intR).mul α ((Ring7.ring7 LibInt.intR).add β ((Ring7.ring7 LibInt.intR).neg β')) = (Ring7.ring7 LibInt.intR).add ((Ring7.ring7 LibInt.intR).mul α β) ((Ring7.ring7 LibInt.intR).neg ((Ring7.ring7 LibInt.intR).mul α β')) by lib_ring, h, ← hαα]; lib_ring
    have := Cop7.cancel_left α _ (by rw [hα]; exact hM) h0
    calc β = (Ring7.ring7 LibInt.intR).add ((Ring7.ring7 LibInt.intR).add β ((Ring7.ring7 LibInt.intR).neg β')) β' := by lib_ring
      _ = β' := by rw [this]; lib_ring

/-- **Existence of the primary splitting.** -/
theorem prim7_split (γ : Int × Int) (m n : Nat) (s t : Int) (hγ : en γ = Int.ofNat ((m + 1) * (n + 1)))
    (hst : s * Int.ofNat (m + 1) + t * Int.ofNat (n + 1) = 1) (hm : ∀ k, Int.ofNat (m + 1) ≠ 7 * k) (hn : ∀ k, Int.ofNat (n + 1) ≠ 7 * k)
    (pγ : Prim7 γ) : ∃ α β, γ = (Ring7.ring7 LibInt.intR).mul α β ∧ Prim7 α ∧ Prim7 β ∧ en α = Int.ofNat (m + 1) ∧ en β = Int.ofNat (n + 1) := by
  match Cop7.ecoprime_split γ m n s t hγ hst with
  | ⟨α0, β0, h0, hα0, hβ0⟩ =>
    match normalize7 α0 (by rw [hα0]; exact hm) with
    | ⟨u, gu, pu⟩ =>
      have uc : (Ring7.ring7 LibInt.intR).mul u (cj u) = (Ring7.ring7 LibInt.intR).one := by rw [mul_cj, gu]; rfl
      have hβn : en ((Ring7.ring7 LibInt.intR).mul (cj u) β0) = Int.ofNat (n + 1) := by
        rw [en_mul, show en (cj u) = en u from en_cj u, gu, hβ0]; lib_int
      have hsplit : γ = (Ring7.ring7 LibInt.intR).mul ((Ring7.ring7 LibInt.intR).mul u α0) ((Ring7.ring7 LibInt.intR).mul (cj u) β0) := by
        rw [h0, show (Ring7.ring7 LibInt.intR).mul ((Ring7.ring7 LibInt.intR).mul u α0) ((Ring7.ring7 LibInt.intR).mul (cj u) β0) = (Ring7.ring7 LibInt.intR).mul ((Ring7.ring7 LibInt.intR).mul u (cj u)) ((Ring7.ring7 LibInt.intR).mul α0 β0) by lib_ring, uc]; lib_ring
      refine ⟨(Ring7.ring7 LibInt.intR).mul u α0, (Ring7.ring7 LibInt.intR).mul (cj u) β0, hsplit, pu,
        prim7_quot _ _ (by rw [hβn]; exact hn) pu (by rw [← hsplit]; exact pγ),
        by rw [en_mul, gu, hα0]; lib_int, hβn⟩

end Uniq7

#print axioms Uniq7.prim7_quot
#print axioms Uniq7.uniq_split7
#print axioms Uniq7.prim7_split
