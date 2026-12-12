/-
  lang/StickElem — T49 (O3') assembly: **element-level Stickelberger** in the setting of ValC5.
  ℓ = ms + 3 prime, p = j + 3 prime with ℓ | p − 1, ℤ/(M + 1) with M + 1 = p^(ℓ−2) (hypotheses hk, hk₂, hM₂, hN0,
  hPk, hMk), z = ψ_(n'+1)(g) of order ℓ, α ∈ ℤ[C_ℓ] with N(α) ≡ p (mod N) and α ∈ P_1, A the primary element of ValC5,
  B = Π_(d ≤ (ℓ−1)/2) (σ_d α)^(ℓ−1−d) (σ_(−d) α)^(d−1) (StickQs.qsL). Then W = A·σ_(−1)B satisfies
    hW_all   φ_(z^c)(W) = 0 for c = 1..ℓ−1       (ValC5 + BbarVal + StickQs + EvalZero)
    hX_W     W·W̄ ≡ p^(2(ℓ−2)) (mod N)              (AbarGR + NormHyp + WWbar)
    stick_elem   W = p^(ℓ−2)·u + sN with u ≡ ±σ^j (mod N)  (StickCond)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.StickCond
import lang.StickQs
import lang.AbarGR
import lang.NormHyp
import lang.EvalZero
import lang.ValC5
import lang.NormModN

namespace StickElem

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing

variable (j M k J₂ k₂ N'' : Nat) (hk : M + 1 = (j + 1 + 1 + 1) * k) (hk₂ : M + 1 = (J₂ + 1 + 1) * k₂)
  (hM₂ : J₂ + 1 + 1 = (j + 1 + 1 + 1) * (j + 1 + 1 + 1))
  (hN0 : pw (ring M) (nsm (ring M) (j + 1 + 1 + 1) (ring M).one) (N'' + 1 + 1) = (ring M).zero)
  (hpr : ∀ d, Dv d (j + 1 + 1 + 1) → d = 1 ∨ d = j + 1 + 1 + 1)
  (g : Zp (j + 1 + 1)) (hg : OrdMul.Ord (ring (j + 1 + 1)) g (j + 1 + 1))
  (ms t h' : Nat) (hℓ : ∀ d, Dv d (ms + 1 + 1 + 1) → d = 1 ∨ d = ms + 1 + 1 + 1)
  (hN : j + 1 + 1 = (ms + 1 + 1 + 1) * (t + 1)) (hh : ms + 1 + 1 = (h' + 1) + (h' + 1))
  (hPk : pw (ring M) (ExactP2.P (j + 1) M) (ms + 1) = (ring M).zero) (hlt : j + 1 + 1 + 1 < M + 1)
  (hzl : pw (ring M) (TeichN.psiN (j + 1) M (N'' + 1) (t + 1) g) (ms + 1 + 1 + 1) = (ring M).one)
  (α : V Int (ms + 1 + 1 + 1)) (iv : Zp (ms + 1 + 1) → Zp (ms + 1 + 1))
  (hNα : ModN.ModN (ms + 1 + 1) (NormEval.nrm (ms + 1 + 1) α (BbarVal.nlist (ms + 1 + 1) iv (StickQs.qsL (ms + 1) 0 (ms + 1) (h' + 1))))
      (nsm (gring LibInt.intR (ms + 1 + 1)) (j + 1 + 1 + 1) (gring LibInt.intR (ms + 1 + 1)).one))
  (h0 : RedP2.red (j + 1) M (ConjUnit.Y M (ms + 1 + 1) (TeichN.psiN (j + 1) M (N'' + 1) (t + 1) g) α (ring (ms + 1 + 1)).one)
    = (ring (j + 1 + 1)).zero)

/-- the exponent e with e + 1 = (t + 1)(c' + 1). -/
def n'e (c' t : Nat) : Nat := t * c' + t + c'

/-- the primary element A. -/
def A : V Int (ms + 1 + 1 + 1) := EisBridge.AA (gring LibInt.intR (ms + 1 + 1)) j (CycPrim.chi (ms + 1 + 1) j g) (ms + 1)
/-- the Stickelberger product B. -/
def B : V Int (ms + 1 + 1 + 1) :=
  AbsPair.Bp (gring LibInt.intR (ms + 1 + 1)) (StickBB.ents (ms + 1 + 1) α (StickQs.qsL (ms + 1) 0 (ms + 1) (h' + 1)))
/-- W = A·σ_(−1)B. -/
def W : V Int (ms + 1 + 1 + 1) := gmul LibInt.intR (ms + 1 + 1) (A j g ms) (StickBB.J (ms + 1 + 1) (B ms h' α))

include hk hk₂ hM₂ hN0 hpr hg hℓ hN hh hPk hlt hzl hNα h0 in
/-- **φ_(z^c)(A·σ_(−1)B) = 0 for every c = 1..ℓ−1**. -/
theorem hW_all (hzo : OrdMul.Ord (ring (j + 1 + 1)) (RedP2.red (j + 1) M (TeichN.psiN (j + 1) M (N'' + 1) (t + 1) g)) (ms + 1 + 1 + 1)) :
    ∀ c, 1 ≤ c → c ≤ ms + 1 + 1 →
    CycEis.phz (ring M) (ms + 1 + 1) (pw (ring M) (TeichN.psiN (j + 1) M (N'' + 1) (t + 1) g) c) (W j g ms h' α) = (ring M).zero
  | 0, hc1, _ => absurd hc1 (Nat.not_succ_le_zero 0)
  | c' + 1, _, hc2 => by
    have hcl : c' + 1 < ms + 1 + 1 + 1 := Nat.succ_le_succ hc2
    -- the point e0 = c and its inverse
    have he0 : (mk (ms + 1 + 1) (c' + 1)).val = c' + 1 := md_small (ms + 1 + 1) (c' + 1) hcl
    have hx0 : mk (ms + 1 + 1) (c' + 1) ≠ (ring (ms + 1 + 1)).zero := fun hx => by
      have h1 := congrArg Subtype.val hx
      rw [he0] at h1
      exact Nat.noConfusion h1
    have hce := inv_exists (ms + 1) hℓ (mk (ms + 1 + 1) (c' + 1)) hx0
    -- B̄ side
    obtain ⟨hFs, r, hr⟩ := StickQs.val_lower (ms + 1) (h' + 1) hh (Nat.succ_le_succ (Nat.zero_le h')) M α
      (pw (ring M) (TeichN.psiN (j + 1) M (N'' + 1) (t + 1) g) (mk (ms + 1 + 1) (c' + 1)).val) iv c' hc2
    have hz : pw (ring M) (TeichN.psiN (j + 1) M (N'' + 1) (t + 1) g) (ms + 1 + 1 + 1) = (ring M).one := hzl
    obtain ⟨U', w', hB', _⟩ := BbarVal.bbar_val (j + 1) M k (ms + 1) hpr hk hPk hlt (ms + 1 + 1)
      (TeichN.psiN (j + 1) M (N'' + 1) (t + 1) g) hz α (mk (ms + 1 + 1) (c' + 1)) _ hce iv
      (mk (ms + 1 + 1) (0 + 1), ms + 1, 0) (StickQs.qsL (ms + 1) (0 + 1) (Nat.pred (ms + 1)) h') rfl hNα
      (NormModN.sum_teich1 (j + 1) M k (ms + 1) hpr hk hPk (ms + 1) _ hz hzo)
      (by rw [he0]; exact NormModN.sum_teich (j + 1) M k (ms + 1) hpr hk hPk (ms + 1 + 1) _ hz hzo (c' + 1) (Nat.zero_lt_succ c') hcl)
      h0 hFs
    have hr' : ProdVal.fexp (BbarVal.ees M (ms + 1 + 1) α (mk (ms + 1 + 1) (c' + 1))
        (pw (ring M) (TeichN.psiN (j + 1) M (N'' + 1) (t + 1) g) (mk (ms + 1 + 1) (c' + 1)).val)
        ((mk (ms + 1 + 1) (0 + 1), ms + 1, 0) :: StickQs.qsL (ms + 1) (0 + 1) (Nat.pred (ms + 1)) h')) = c' + r := hr
    rw [hr', he0] at hB'
    -- A side
    have hcl' : c' + 1 + 1 ≤ ms + 1 + 1 + 1 := Nat.succ_le_succ hc2
    have he : n'e c' t + 1 = (t + 1) * (c' + 1) := by unfold n'e; lib_nat
    obtain ⟨v, U, hv, hA', _⟩ := ValC5.A_val_all j M k J₂ k₂ N'' hk hk₂ hM₂ hN0 hpr g hg (ms + 1) t c' (n'e c' t) hN he hcl' hℓ
    have hzc : pw (ring M) (TeichN.psiN (j + 1) M (N'' + 1) (t + 1) g) (c' + 1)
        = TeichN.psiN (j + 1) M (N'' + 1) (n'e c' t + 1) g := by
      unfold TeichN.psiN
      generalize pw (ring M) (TeichChar.lift (j + 1) M g) ((j + 1 + 1 + 1) ^ (N'' + 1)) = T
      rw [he]
      exact SymProdZ.pw_pw (ring M) T (t + 1) (c' + 1)
    rw [← hzc] at hA'
    -- vanishing
    have hP : pw (ring M) (ExactP2.P (j + 1) M) (v + (c' + r)) = (ring M).zero := by
      rw [show v + (c' + r) = (v + c') + r by lib_nat, hv, SymProdW.pw_add, hPk]
      lib_ring
    have hzc1 : pw (ring M) (pw (ring M) (TeichN.psiN (j + 1) M (N'' + 1) (t + 1) g) (c' + 1)) (ms + 1 + 1 + 1) = (ring M).one := by
      rw [SymProdZ.pw_pw]
      exact SymProdW.pw_mulE (ring M) _ (ms + 1 + 1 + 1) hz (c' + 1)
    exact EvalZero.eval_zero (ring M) (ms + 1 + 1) _ hzc1 (A j g ms) (B ms h' α) (ExactP2.P (j + 1) M) U U' v (c' + r)
      (v + (c' + r)) hA' hB' rfl hP

include hpr hg hℓ hN hh hNα in
/-- **W·W̄ ≡ p^(2(ℓ−2)) (mod N)**. -/
theorem hX_W (hMk : LibRing.pw LibInt.intR (Int.ofNat (j + 1 + 1 + 1)) (ms + 1) = Int.ofNat (M + 1)) :
    ∃ s₂, ∀ b, gt LibInt.intR (ms + 1 + 1)
      (gmul LibInt.intR (ms + 1 + 1) (W j g ms h' α) (StickBB.J (ms + 1 + 1) (W j g ms h' α))) b
      = Int.ofNat (M + 1) * Int.ofNat (M + 1) * delta LibInt.intR b (ring (ms + 1 + 1)).zero + s₂ := by
  obtain ⟨sA, hA⟩ := AbarGR.abar_hA j g hpr hg (ms + 1) t hℓ hN
  have hcj : h' + 1 ≤ ms + 1 := Nat.le_of_succ_le_succ
    (Nat.le_trans (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le h')) (h' + 1)) (Nat.le_of_eq hh.symm))
  obtain ⟨sB, hB⟩ := NormHyp.norm_hyp (ms + 1 + 1) α iv (ms + 1) (j + 1 + 1 + 1) _
    (StickQs.sums_qsL (ms + 1) (h' + 1) 0 (ms + 1) hcj (by lib_nat)) hNα
  obtain ⟨s, hs⟩ := WWbar.ww (ms + 1 + 1) (A j g ms) (B ms h' α)
    (LibRing.pw LibInt.intR (Int.ofNat (j + 1 + 1 + 1)) (ms + 1)) (LibRing.pw LibInt.intR (Int.ofNat (j + 1 + 1 + 1)) (ms + 1))
    sA sB hA hB
  exact ⟨s, fun b => (hs b).trans (by rw [hMk])⟩

include hk hk₂ hM₂ hN0 hpr hg hℓ hN hh hPk hlt hzl hNα h0 in
/-- **element-level Stickelberger**: A·σ_(−1)B = p^(ℓ−2)·u + sN with u ≡ ±σ^j (mod N). -/
theorem stick_elem (hMk : LibRing.pw LibInt.intR (Int.ofNat (j + 1 + 1 + 1)) (ms + 1) = Int.ofNat (M + 1))
    (hzo : OrdMul.Ord (ring (j + 1 + 1)) (RedP2.red (j + 1) M (TeichN.psiN (j + 1) M (N'' + 1) (t + 1) g)) (ms + 1 + 1 + 1)) :
    ∃ u : V Int (ms + 1 + 1 + 1), (∀ b, gt LibInt.intR (ms + 1 + 1) (W j g ms h' α) b
        = Int.ofNat (M + 1) * gt LibInt.intR (ms + 1 + 1) u b
          + gt LibInt.intR (ms + 1 + 1) (W j g ms h' α) (mk (ms + 1 + 1) (ms + 1 + 1))) ∧
      ∃ c' ε, (ε = 1 ∨ ε = -1) ∧
        UnitCirc1.sm (((L (ms + 1 + 1)).map (gt LibInt.intR (ms + 1 + 1) u)).map (fun a => a - c')) = ε ∧
        UnitCirc2.OneHot (((L (ms + 1 + 1)).map (gt LibInt.intR (ms + 1 + 1) u)).map (fun a => a - c')) :=
  StickCond.stick_cond (j + 1) M k (ms + 1) ms hpr hk hPk _ hzo hzl hℓ (W j g ms h' α)
    (hW_all j M k J₂ k₂ N'' hk hk₂ hM₂ hN0 hpr g hg ms t h' hℓ hN hh hPk hlt hzl α iv hNα h0 hzo)
    (hX_W j M hpr g hg ms t h' hℓ hN hh α iv hNα hMk)

end StickElem

#print axioms StickElem.hW_all
#print axioms StickElem.hX_W
#print axioms StickElem.stick_elem
