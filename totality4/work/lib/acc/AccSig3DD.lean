/-
  lib/acc/AccSig3DD.lean — T46 shared library, P vs NP cell 5' (round 1074, Sigma_3-SAT needs superlinear wires at
  every fixed depth). Every free bit of the dense template tOr W m K is below m W (allF, allF_app, allF_cst,
  allF_frees, allF_tBig, allF_tOr, getT_allF); a bottom gate on the filled template is a projected gate on the free bits
  (abP, hbP, bv_proj); with sig3_or_iff the circuit computes OR of the m W free bits, so w60dd applies (sig3_dd):
  a layered MOD_6 circuit deciding Sig3Lang on the template's input length with at most Lc (n+1) wires in the bottom
  layer and in every upper layer, n + 1 = m W, forces n + 1 below w60dd's tower threshold in Lc and the depth.
    allF, abP, hbP (definitions); allF_app, allF_cst, allF_frees, allF_tBig, allF_tOr, getT_allF, anyT_ex, anyT_of,
    six_pos, bv_proj, sig3_dd
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccLayProj
namespace LibAccSig3DD
set_option autoImplicit false
open LibMod
open LibAccDep2Sep (gsum gsum_congr)
open LibAccDep3Red (bv)
open LibAccDepGen (Lay up up_congr)
open LibAccHashAvg (cX gsum_le)
open LibAccDep2Wire (Ns)
open LibAccMod2Affine (sw)
open LibAccThrL (tcL)
open LibAccThrBound (WL Vf)
open LibAccW60dd (Fd w60dd)
open LibAccBinCnf (fill fillB cst)
open LibAccSatLb (getT rd_tmpl ev_tbit)
open LibAccNechED (rdF rdF_congr)
open LibAccSig3Bin (Sig3Lang hdr)
open LibAccIdxFill (tLitF frees)
open LibAccSig3OrD (tBig tOr sig3_or_iff)
open LibAccLayProj (yT cpt aP sw_proj wires_proj)
open LibAccDavCover (anyT anyT_f)

/-- every free index of a template satisfies P. -/
def allF (P : Nat → Prop) : List (Bool ⊕ Nat) → Prop
  | [] => True
  | .inl _ :: l => allF P l
  | .inr p :: l => P p ∧ allF P l

theorem allF_app (P : Nat → Prop) : ∀ a b : List (Bool ⊕ Nat), allF P a → allF P b → allF P (a ++ b)
  | [], _, _, hb => hb
  | .inl _ :: a, b, ha, hb => allF_app P a b ha hb
  | .inr _ :: a, b, ha, hb => ⟨ha.1, allF_app P a b ha.2 hb⟩

theorem allF_cst (P : Nat → Prop) : ∀ l : List Bool, allF P (cst l)
  | [] => trivial
  | _ :: l => allF_cst P l

theorem allF_frees (n : Nat) : ∀ W j0, j0 + W ≤ n → allF (fun p => p < n) (frees j0 W)
  | 0, _, _ => trivial
  | W + 1, j0, h => ⟨Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right j0 W)) h,
      allF_frees n W (j0 + 1) (by rw [show j0 + 1 + W = j0 + (W + 1) by lib_nat]; exact h)⟩

theorem allF_tBig (n W : Nat) : ∀ m j0, j0 + m * W ≤ n → allF (fun p => p < n) (tBig W j0 m)
  | 0, _, _ => trivial
  | m + 1, j0, h => by
    have e : j0 + (m + 1) * W = j0 + W + m * W := by lib_nat
    rw [e] at h
    show allF _ (tLitF W true 2 j0 ++ tBig W (j0 + W) m)
    refine allF_app _ _ _ ?_ (allF_tBig n W m (j0 + W) h)
    show allF _ (cst _ ++ frees j0 W)
    exact allF_app _ _ _ (allF_cst _ _) (allF_frees n W j0 (Nat.le_trans (Nat.le_add_right _ _) h))

/-- **Every free bit of the dense template is below m W.** -/
theorem allF_tOr (W m K : Nat) : allF (fun p => p < m * W) (tOr W m K) := by
  show allF _ (cst (hdr W) ++ (.inl true :: (tBig W 0 m ++ cst _)))
  refine allF_app _ _ _ (allF_cst _ _) ?_
  show allF _ (tBig W 0 m ++ cst _)
  exact allF_app _ _ _ (allF_tBig _ W m 0 (by rw [Nat.zero_add]; exact Nat.le_refl _)) (allF_cst _ _)

theorem getT_allF (P : Nat → Prop) : ∀ (l : List (Bool ⊕ Nat)) (i p : Nat), allF P l → getT l i = .inr p → P p
  | [], _, p, _, h => by
    have q : (Sum.inl false : Bool ⊕ Nat) = .inr p := h
    exact nomatch q
  | .inl b :: _, 0, p, _, h => by
    have q : (Sum.inl b : Bool ⊕ Nat) = .inr p := h
    exact nomatch q
  | .inr q :: _, 0, p, ha, h => by
    have e : q = p := Sum.inr.inj h
    rw [← e]; exact ha.1
  | .inl _ :: l, i + 1, p, ha, h => getT_allF P l i p ha h
  | .inr _ :: l, i + 1, p, ha, h => getT_allF P l i p ha.2 h

/-- anyT true gives a true bit. -/
theorem anyT_ex (x : Nat → Bool) : ∀ n, anyT x n = true → ∃ j, j < n ∧ x j = true
  | 0, h => Bool.noConfusion h
  | n + 1, h => by
    cases e : x n with
    | true => exact ⟨n, Nat.lt_succ_self n, e⟩
    | false =>
      have h' : anyT x n = true := by
        have q : (anyT x n || x n) = true := h
        rw [e] at q
        cases f : anyT x n with
        | true => rfl
        | false => rw [f] at q; exact Bool.noConfusion q
      match anyT_ex x n h' with
      | ⟨j, hj, hx⟩ => exact ⟨j, Nat.lt_succ_of_lt hj, hx⟩

theorem anyT_of (x : Nat → Bool) (n j : Nat) (hj : j < n) (hx : x j = true) : anyT x n = true := by
  cases e : anyT x n with
  | true => rfl
  | false => rw [anyT_f x n e j hj] at hx; exact Bool.noConfusion hx

/-- projected bottom layer. -/
def abP (ab : Nat → Nat → Nat) (τ : Nat → Bool ⊕ Nat) (N : Nat) (t : Nat) : Nat → Nat := aP (ab t) τ N
def hbP (ab hb : Nat → Nat → Nat) (τ : Nat → Bool ⊕ Nat) (N : Nat) (t v : Nat) : Nat :=
  hb t (md 6 (sw (ab t) (cpt τ) N + v))

theorem six_pos : 0 < 6 := by decide

/-- **A bottom gate on the filled template equals the projected gate on the free bits.** -/
theorem bv_proj (x : Nat → Bool) (τ : Nat → Bool ⊕ Nat) (ab hb : Nat → Nat → Nat) (N n t : Nat)
    (hτ : ∀ i, i < N → ∀ p, τ i = .inr p → p < n) :
    bv N ab hb t (yT x τ) = bv n (abP ab τ N) (hbP ab hb τ N) t x := by
  show hb t (md 6 (sw (ab t) (yT x τ) N)) = hb t (md 6 (sw (ab t) (cpt τ) N + md 6 (sw (aP (ab t) τ N) x n)))
  rw [LibMod.md_add_r six_pos, sw_proj x τ (ab t) N n hτ]

/-- **Sigma_3-SAT at every fixed depth (dense template).** A layered MOD_6 circuit (bottom weights ab, h-functions
    hb, upper layers Ls, top test T) that decides Sig3Lang on the N = |tOr W m K| input bits, with at most Lc (n+1)
    bottom wires and at most Lc (n+1) wires in every upper layer, where n + 1 = m W is the number of free bits,
    forces n + 1 below the tower threshold of w60dd. -/
theorem sig3_dd (W m K n r Lc : Nat) (hW2 : 2 < 2 ^ W) (hK : K + 1 ≤ 2 ^ W) (hmW : m * W = n + 1)
    (ab hb : Nat → Nat → Nat) (Ls : List Lay) (T : Nat → Bool) (hL : 0 < Lc)
    (hW0 : gsum (fun t => cX (Ns ab t) (tOr W m K).length) (tcL r Ls) ≤ Lc * (n + 1))
    (hW : WL r (Lc * (n + 1)) Ls)
    (hc : ∀ y : Nat → Bool, (T (md 6 (gsum (up Ls (fun t => bv (tOr W m K).length ab hb t y)) r)) = true →
        Sig3Lang (rdF y (tOr W m K).length)) ∧
      (Sig3Lang (rdF y (tOr W m K).length) → T (md 6 (gsum (up Ls (fun t => bv (tOr W m K).length ab hb t y)) r)) = true))
    (hn : 160 * 2 ^ (54 * Lc * (1 + Vf (4 * (Ls.length + 1) * Lc) (Fd Ls.length Lc) (Ls.length + 1) 1) + 1) ≤ n + 1) :
    False := by
  let t := tOr W m K
  let N := t.length
  let τ := getT t
  have hτ : ∀ i, i < N → ∀ p, τ i = .inr p → p < n + 1 := fun i _ p h => by
    rw [← hmW]; exact getT_allF _ t i p (allF_tOr W m K) h
  have hrd : ∀ x, rdF (yT x τ) N = fill x t := fun x => by
    rw [← rd_tmpl x t]
    exact rdF_congr N _ _ (fun i _ => (ev_tbit x (getT t i)).symm)
  refine w60dd n r Lc (abP ab τ N) (hbP ab hb τ N) Ls T hL ?_ hW ?_ hn
  · exact Nat.le_trans (gsum_le _ _ _ (fun t' _ => wires_proj τ (ab t') N (n + 1))) hW0
  · intro x
    have e1 : gsum (up Ls (fun t' => bv (n + 1) (abP ab τ N) (hbP ab hb τ N) t' x)) r =
        gsum (up Ls (fun t' => bv N ab hb t' (yT x τ))) r :=
      gsum_congr _ _ r (fun i _ => up_congr _ _ _ (fun t' => (bv_proj x τ ab hb N (n + 1) t' hτ).symm) i)
    rw [e1]
    have hy := hc (yT x τ)
    rw [hrd x] at hy
    have hs := sig3_or_iff x W m K hW2 hK
    rw [hmW] at hs
    cases ea : anyT x (n + 1) with
    | true =>
      match anyT_ex x (n + 1) ea with
      | ⟨j, hj, hx⟩ => exact hy.2 (hs.2 ⟨j, hj, hx⟩)
    | false =>
      cases eT : T (md 6 (gsum (up Ls (fun t' => bv N ab hb t' (yT x τ))) r)) with
      | false => rfl
      | true =>
        match hs.1 (hy.1 eT) with
        | ⟨j, hj, hx⟩ => rw [anyT_of x (n + 1) j hj hx] at ea; exact Bool.noConfusion ea

end LibAccSig3DD

#print axioms LibAccSig3DD.allF_app
#print axioms LibAccSig3DD.allF_cst
#print axioms LibAccSig3DD.allF_frees
#print axioms LibAccSig3DD.allF_tBig
#print axioms LibAccSig3DD.allF_tOr
#print axioms LibAccSig3DD.getT_allF
#print axioms LibAccSig3DD.anyT_ex
#print axioms LibAccSig3DD.anyT_of
#print axioms LibAccSig3DD.six_pos
#print axioms LibAccSig3DD.bv_proj
#print axioms LibAccSig3DD.sig3_dd
