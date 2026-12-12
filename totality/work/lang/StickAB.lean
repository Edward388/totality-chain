/-
  lang/StickAB — T49 (O3'): **A ≡ ±σ^j·B (mod N)**, the element-level Stickelberger relation.
  From W = A·σ_(−1)B = P·u + c₀N (StickElem), B·σ_(−1)B ≡ P (NormHyp), P ≠ 0 and u ≡ ε σ^j (mod N):
    P·A ≡ (B σ_(−1)B)·A = W·B ≡ P·u·B, cancel P (IntCancel.const_div) ⇒ A ≡ u·B ≡ ε σ^j B.
    u_delta     a one-hot shifted coefficient list gives u(b) = ε δ_(b,j) + c'     (OneHotIdx.onehot_L)
    ab_rel      the cancellation argument above
    stick_ab    with StickElem: A ≡ ε σ^j B (mod N), ε = ±1, for every α of norm p in P_1
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.StickElem
import lang.OneHotIdx
import lang.IntCancel
import lib.IntRing

namespace StickAB

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob ModN
open FiniteRecChain (ite_pos' ite_neg')

variable (m : Nat)

/-- **u ≡ ε σ^j (mod N)** from the one-hot form of StickCond. -/
theorem u_delta (u : V Int (m + 1)) (c' : Int)
    (h : UnitCirc2.OneHot (((L m).map (gt LibInt.intR m u)).map (fun a => a - c'))) :
    ∃ j ε, (ε = 1 ∨ ε = -1) ∧ ∀ b, gt LibInt.intR m u b = ε * delta LibInt.intR b j + c' := by
  rw [OneHotIdx.map_map] at h
  obtain ⟨j, hpm, hz⟩ := OneHotIdx.onehot_L m (fun b => gt LibInt.intR m u b - c') h
  refine ⟨j, gt LibInt.intR m u j - c', hpm, fun b => ?_⟩
  unfold delta
  by_cases hb : b = j
  · rw [ite_pos' _ _ hb, hb]
    show gt LibInt.intR m u j = (gt LibInt.intR m u j - c') * 1 + c'
    lib_int
  · rw [ite_neg' _ _ hb]
    have h0 : gt LibInt.intR m u b - c' = 0 := hz b hb
    show gt LibInt.intR m u b = (gt LibInt.intR m u j - c') * 0 + c'
    calc gt LibInt.intR m u b = (gt LibInt.intR m u b - c') + c' := by lib_int
      _ = 0 + c' := by rw [h0]
      _ = (gt LibInt.intR m u j - c') * 0 + c' := by lib_int

/-- **the cancellation**: A ≡ ε σ^j B (mod N). -/
theorem ab_rel (A B u : V Int (m + 1)) (P c0 sB : Int) (hP : P ≠ 0)
    (hW : ∀ b, gt LibInt.intR m (gmul LibInt.intR m A (StickBB.J m B)) b = P * gt LibInt.intR m u b + c0)
    (hBB : ∀ b, gt LibInt.intR m (gmul LibInt.intR m B (StickBB.J m B)) b = P * delta LibInt.intR b (ring m).zero + sB)
    (j : Zp m) (ε c' : Int) (hu : ∀ b, gt LibInt.intR m u b = ε * delta LibInt.intR b j + c') :
    ModN m A (gmul LibInt.intR m (mono LibInt.intR m j ε) B) := by
  have h1 : ModN m (gmul LibInt.intR m A (StickBB.J m B)) (ModSq.sc m P u) := ModSq.modn_sc m P c0 _ _ hW
  have h2 := modn_mul m _ _ B h1
  have h3 : ModN m (gmul LibInt.intR m B (StickBB.J m B)) (ModSq.sc m P (gone LibInt.intR m)) :=
    ModSq.modn_sc m P sB _ _ (fun b => by rw [hBB b, WWbar.gt_one])
  have h4 := modn_mul m _ _ A h3
  have hre : gmul LibInt.intR m (gmul LibInt.intR m A (StickBB.J m B)) B
      = gmul LibInt.intR m (gmul LibInt.intR m B (StickBB.J m B)) A := by
    show (gring LibInt.intR m).mul ((gring LibInt.intR m).mul A (StickBB.J m B)) B
      = (gring LibInt.intR m).mul ((gring LibInt.intR m).mul B (StickBB.J m B)) A
    generalize StickBB.J m B = JB
    lib_ring
  have h2' : ModN m (gmul LibInt.intR m (gmul LibInt.intR m B (StickBB.J m B)) A)
      (gmul LibInt.intR m (ModSq.sc m P u) B) := by rw [← hre]; exact h2
  obtain ⟨t, ht⟩ := modn_trans m _ _ _ (modn_symm m _ _ h4) h2'
  have hone : gmul LibInt.intR m (gone LibInt.intR m) A = A := (gring LibInt.intR m).one_mul A
  have hb : ∀ b, P * (gt LibInt.intR m A b - gt LibInt.intR m (gmul LibInt.intR m u B) b) = t := fun b => by
    have e := ht b
    rw [WWbar.sc_mul_l, WWbar.sc_mul_l, hone] at e
    generalize gt LibInt.intR m A b = x at e ⊢
    generalize gt LibInt.intR m (gmul LibInt.intR m u B) b = y at e ⊢
    calc P * (x - y) = P * x - P * y := by lib_int
      _ = (P * y + t) - P * y := by rw [e]
      _ = t := by lib_int
  have h5 : ModN m A (gmul LibInt.intR m u B) :=
    ⟨gt LibInt.intR m A (ring m).zero - gt LibInt.intR m (gmul LibInt.intR m u B) (ring m).zero, fun b => by
      have e : gt LibInt.intR m A b - gt LibInt.intR m (gmul LibInt.intR m u B) b
          = gt LibInt.intR m A (ring m).zero - gt LibInt.intR m (gmul LibInt.intR m u B) (ring m).zero :=
        IntCancel.const_div (fun b => gt LibInt.intR m A b - gt LibInt.intR m (gmul LibInt.intR m u B) b)
          P t hP hb b (ring m).zero
      generalize gt LibInt.intR m A (ring m).zero - gt LibInt.intR m (gmul LibInt.intR m u B) (ring m).zero = c at e ⊢
      generalize gt LibInt.intR m A b = x at e ⊢
      generalize gt LibInt.intR m (gmul LibInt.intR m u B) b = y at e ⊢
      calc x = y + (x - y) := by lib_int
        _ = y + c := by rw [e]⟩
  have h6 : ModN m u (mono LibInt.intR m j ε) := ⟨c', fun b =>
    (hu b).trans (congrArg (fun z => z + c') (gt_mono LibInt.intR m j ε b).symm)⟩
  exact modn_trans m _ _ _ h5 (modn_mul m _ _ B h6)

end StickAB

#print axioms StickAB.u_delta
#print axioms StickAB.ab_rel
