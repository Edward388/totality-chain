/-
  ym/TwistRat — T45, CL1-a4: the first bound of a ratio of twisted SU(2) partition functions.  The box 2^k × 2^k × 2^k × 2^(k+1) is
  symmetric in the directions 0, 1, 2, so the planes (1,2), (0,3) are as good as the planes (0,1), (2,3) of ym/TwistBox.ratT, and for
  them the sheet to be removed contains the direction 0 of the reflection of ym/RpBox.
    int_w        ∫ w_p = 0 for every plaquette of the box (sides ≥ 2)
    zt_low       **the normalised partition functions are ≥ 1 at every even order**, for all signs (Jensen, mean 0)
    tw_sheet     **2 Z(d₀ s) ≤ Z(d₀ d₁ s) + Z(s) + 4 T_N** for a sheet d₀ in the left half with mirror image d₁, every gauge group
    ratS         the ratio Z{(1,2),(0,3)} / Z{(1,2)}
    ratS_bd      **0 < ratS ≤ 1 + δ** for every δ > 0 and all large even orders
  This is only 1/t_k ≥ 0 for the coupling t_k; it says nothing yet about the size or the decrease of t_k.
  Lean 4 core only, no axioms.
-/
import ym.RpTwist

namespace TwistRat

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP HaarGenI LinkSign
  TwistBox LinkGauge RpBox RpPair RpPlaq RpLim ThetaDep RpTwist

/-! ## the integral of a plaquette -/

theorem inc_ne (s x : Nat) (h : 1 < s) : inc s x ≠ x := fun e => by
  unfold inc at e
  cases Nat.decEq (x + 1) s with
  | isTrue q =>
    rw [ite_eq_left q] at e
    rw [← e] at q
    rw [← q] at h
    exact Nat.lt_irrefl _ h
  | isFalse q =>
    rw [ite_eq_right q] at e
    exact Nat.lt_irrefl x (Nat.lt_of_lt_of_le (Nat.lt_succ_self x) (Nat.le_of_eq e))

theorem two_le (j : Nat) : 1 < 2 ^ (j + 1) := by
  rw [hs]
  exact Nat.add_le_add (p2 j) (p2 j)

theorem idx_ne (k : Nat) (z z' : St) (μ ν : Nat) (hz : InB k z) (hz' : InB k z') (hμ : μ < 4) (hν : ν < 4) (h : (z, μ) ≠ (z', ν)) :
    Nat.beq (idx k z μ) (idx k z' ν) = false := SMatLook.beq_f (fun e => h (by
  have a := congrArg (dc k) e
  rw [dc_idx k z μ hz hμ, dc_idx k z' ν hz' hν] at a
  exact a))

/-- the first link of a plaquette occurs once -/
theorem sg_first (j : Nat) (z : St) (hz : InB (j + 1) z) (p : Nat × Nat) (hp : p ∈ pls) :
    σp (idx (j + 1) z p.1) (idx (j + 1) z p.1, idx (j + 1) (up (j + 1) z p.1) p.2, idx (j + 1) (up (j + 1) z p.2) p.1, idx (j + 1) z p.2) = ratR.neg ratR.one := by
  have K : ∀ μ ν, μ < 4 → ν < 4 → μ ≠ ν → up (j + 1) z ν ≠ z →
      σp (idx (j + 1) z μ) (idx (j + 1) z μ, idx (j + 1) (up (j + 1) z μ) ν, idx (j + 1) (up (j + 1) z ν) μ, idx (j + 1) z ν) = ratR.neg ratR.one := fun μ ν hμ hν n1 n2 => by
    unfold σp σl
    show ratR.mul (ratR.mul (ratR.mul (sgB (Nat.beq (idx (j + 1) z μ) (idx (j + 1) z μ))) (sgB (Nat.beq (idx (j + 1) z μ) (idx (j + 1) (up (j + 1) z μ) ν))))
      (sgB (Nat.beq (idx (j + 1) z μ) (idx (j + 1) (up (j + 1) z ν) μ)))) (sgB (Nat.beq (idx (j + 1) z μ) (idx (j + 1) z ν))) = _
    rw [RevBlock.beq_rfl, idx_ne _ z _ μ ν hz (up_in _ z hz μ) hμ hν (fun e => n1 (congrArg Prod.snd e)),
      idx_ne _ z _ μ μ hz (up_in _ z hz ν) hμ hμ (fun e => n2 (congrArg Prod.fst e).symm), idx_ne _ z z μ ν hz hz hμ hν (fun e => n1 (congrArg Prod.snd e))]
    show ratR.mul (ratR.mul (ratR.mul (ratR.neg ratR.one) ratR.one) ratR.one) ratR.one = ratR.neg ratR.one
    lib_ring
  have c1 : up (j + 1) z 1 ≠ z := fun e => inc_ne _ _ (two_le j) (congrArg (fun z : St => z.2.1) e)
  have c2 : up (j + 1) z 2 ≠ z := fun e => inc_ne _ _ (two_le j) (congrArg (fun z : St => z.2.2.1) e)
  have c3 : up (j + 1) z 3 ≠ z := fun e => inc_ne _ _ (two_le (j + 1)) (congrArg (fun z : St => z.2.2.2) e)
  exact pls_all (fun p => σp (idx (j + 1) z p.1) (idx (j + 1) z p.1, idx (j + 1) (up (j + 1) z p.1) p.2, idx (j + 1) (up (j + 1) z p.2) p.1, idx (j + 1) z p.2) = ratR.neg ratR.one)
    (K 0 1 (by decide) (by decide) (by decide) c1) (K 0 2 (by decide) (by decide) (by decide) c2) (K 0 3 (by decide) (by decide) (by decide) c3)
    (K 1 2 (by decide) (by decide) (by decide) c2) (K 1 3 (by decide) (by decide) (by decide) c3) (K 2 3 (by decide) (by decide) (by decide) c3) p hp

theorem zero_of (x : Q) (e : ratR.mul (ratR.neg ratR.one) x = x) : x = ratR.zero := by
  have a : x = ratR.mul (ratR.add hf hf) x := by
    rw [hf2]
    lib_ring
  have b : ratR.mul (ratR.add hf hf) x = ratR.mul hf (ratR.add x (ratR.mul (ratR.neg ratR.one) x)) := by
    rw [e]
    lib_ring
  rw [a, b]
  lib_ring

/-- **the integral of a plaquette vanishes** -/
theorem int_w (n l a b c d : Nat) (hl : l < n) (hs : σp l (a, b, c, d) = ratR.neg ratR.one) :
    integN SU2 haarSU2 n (PlaqW.wM SU2.N a b c d) = ratR.zero := by
  apply zero_of
  have e1 : integN SU2 haarSU2 n (mpMul (mpC (ratR.neg ratR.one)) (PlaqW.wM SU2.N a b c d)) = ratR.mul (ratR.neg ratR.one) (integN SU2 haarSU2 n (PlaqW.wM SU2.N a b c d)) :=
    HaarGenE.integN_smul SU2 haarSU2 n _ _
  rw [← e1]
  refine Eq.trans ?_ (integN_flip SU2 haarSU2 odd_su2 n l hl (PlaqW.wM SU2.N a b c d))
  refine integN_peq SU2 haarSU2 HaarOKSU2.haar_ok n _ _ (fun ρ => ?_)
  rw [ev_flipP, LinkW.eM, evP_C]
  have w := w_flip SU2.N (Nat.succ_pos 1) l ρ (a, b, c, d)
  rw [hs] at w
  exact w.symm

theorem int_YL (n : Nat) (β : Q) : ∀ L : List (Q × Nat × Nat × Nat × Nat), (∀ e, e ∈ L → integN SU2 haarSU2 n (PlaqW.wM SU2.N e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2) = ratR.zero) →
    integN SU2 haarSU2 n (YL SU2.N β L) = ratR.zero
  | [], _ => by
    have e : integN SU2 haarSU2 n (mpMul (mpC ratR.zero) (mpC ratR.zero)) = ratR.mul ratR.zero (integN SU2 haarSU2 n (mpC ratR.zero)) := HaarGenE.integN_smul SU2 haarSU2 n _ _
    have e' : integN SU2 haarSU2 n (YL SU2.N β []) = integN SU2 haarSU2 n (mpMul (mpC ratR.zero) (mpC ratR.zero)) :=
      integN_peq SU2 haarSU2 HaarOKSU2.haar_ok n _ _ (fun ρ => by
        show evP ρ (mpC ratR.zero) = _
        rw [LinkW.eM, evP_C]
        lib_ring)
    rw [e', e]
    generalize integN SU2 haarSU2 n (mpC ratR.zero) = x
    lib_ring
  | e :: r, h => by
    have a : integN SU2 haarSU2 n (mpMul (mpC (ratR.mul β e.1)) (PlaqW.wM SU2.N e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2)) =
        ratR.mul (ratR.mul β e.1) (integN SU2 haarSU2 n (PlaqW.wM SU2.N e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2)) := HaarGenE.integN_smul SU2 haarSU2 n _ _
    have s : integN SU2 haarSU2 n (YL SU2.N β (e :: r)) = ratR.add (integN SU2 haarSU2 n (mpMul (mpC (ratR.mul β e.1)) (PlaqW.wM SU2.N e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2)))
        (integN SU2 haarSU2 n (YL SU2.N β r)) := HaarGenS.integN_app SU2 haarSU2 n _ _
    rw [s, a, h e (List.Mem.head _), int_YL n β r (fun e' h' => h e' (List.Mem.tail _ h'))]
    lib_ring

/-- the mean of the exponent is 0, for all signs -/
theorem int_YS (j : Nat) (β : Q) (s : St → Nat × Nat → Q) : integN SU2 haarSU2 (nL (j + 1)) (YL SU2.N β (plqS s (j + 1))) = ratR.zero :=
  int_YL _ β _ (fun e he => by
    obtain ⟨z, hz, he⟩ := mem_fm _ _ _ he
    obtain ⟨p, hp, he⟩ := mem_fm _ _ _ he
    have hz' := sts_in _ z hz
    cases he with
    | head => exact int_w _ (idx (j + 1) z p.1) _ _ _ _ (idx_lt _ z p.1 hz' (pls_lt p hp).1) (sg_first j z hz' p hp)
    | tail _ h' => exact nomatch h')

/-- Jensen's inequality for an exponent of mean 0 -/
theorem jen0 {X : Type} {L : Nat} (H : HaarE.HaarE ratR ratO X L) (Y : H.A) (hY : H.I Y = ratR.zero) (m : Nat) :
    ratO.le (PolyJensen.E ratR ratR.zero (2 * m + 2)) (H.I (JensenHaar.EH ratR ratO H Y (2 * m + 2))) := by
  have un : ∀ F : H.A, H.I (H.mul (H.mul (H.const ratR.one) (H.const ratR.one)) F) = H.I F := fun F => H.I_ext _ _ (fun y => by
    rw [H.ev_mul, H.ev_mul, H.ev_const]
    lib_ring)
  have one1 : H.I (H.mul (H.const ratR.one) (H.const ratR.one)) = ratR.one := by
    refine Eq.trans (H.I_ext _ (H.const ratR.one) (fun y => ?_)) (HaarE.I_const ratR ratO H ratR.one)
    rw [H.ev_mul, H.ev_const]
    lib_ring
  have J := JensenHaar.jensen_mean ratR ratO H (H.const ratR.one) Y ratR.zero m (by
    rw [un, hY, one1]
    lib_ring)
  rw [un, one1] at J
  refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) J
  lib_ring

/-- **the partition functions are at least 1 at every even order**, for all signs -/
theorem zt_low (j : Nat) (β : Q) (s : St → Nat × Nat → Q) (m : Nat) : ratO.le ratR.one (zt SU2 haarSU2 s (j + 1) β (2 * m + 2)) := by
  have J0 := jen0 (HaarGenE.haarGen SU2 haarSU2 HaarOKSU2.haar_ok (nL (j + 1))) (YL SU2.N β (plqS s (j + 1))) (int_YS j β s) m
  have J : ratO.le (PolyJensen.E ratR ratR.zero (2 * m + 2)) (ratR.mul (qN (factN (2 * m + 2))) (zt SU2 haarSU2 s (j + 1) β (2 * m + 2))) := by
    rw [← tl_zt]
    exact J0
  rw [ExpGain.E_ex] at J
  have f := ActLim.fact_cN_pos (2 * m + 2)
  have x := ActLim.ex_one_le ratR.zero (ratO.le_refl _) (2 * m + 2)
  have x' := ratO.mul_nonneg _ _ f.1 (UVRec.to_sub ratR ratO _ _ x)
  have J' := UVRec.to_sub ratR ratO _ _ J
  apply VThetaLo.le_of_sub_nn ratR ratO
  apply B2Box.nn_cancel ratR ratO _ _ f
  exact ratO.le_trans _ _ _ (nnadd _ _ x' J') (R2aAbs.leq ratR ratO _ _ (by
    generalize ExpGain.ex (2 * m + 2) ratR.zero = u
    generalize zt SU2 haarSU2 s (j + 1) β (2 * m + 2) = v
    generalize qN (factN (2 * m + 2)) = w
    lib_ring))

/-! ## one sheet, general form -/

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
/-- **one sheet d₀ in the left half, its mirror image d₁** -/
theorem tw_sheet (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (hN : 0 < G.N) (hB0 : 0 < 2 * G.N * G.N) (j : Nat) (β : Q) (hβ : ratO.le ratR.zero β)
    (d0 d1 b : St → Nat × Nat → Bool) (hb0 : ∀ z p, InB (j + 1) z → p ∈ pls → b (rz (j + 1) p.1 z) p = b z p)
    (hl : ∀ z p, hb (2 ^ j) z p = true → d1 z p = false)
    (hr : ∀ z p, InB (j + 1) z → hb (2 ^ j) (rz (j + 1) p.1 z) p = true → d0 z p = false)
    (hd : ∀ z p, InB (j + 1) z → d0 (rz (j + 1) p.1 z) p = d1 z p) (N : Nat) :
    ratO.le (ratR.add (zt G h (fun z p => sgB (bx (d0 z p) (b z p))) (j + 1) β N) (zt G h (fun z p => sgB (bx (d0 z p) (b z p))) (j + 1) β N))
      (ratR.add (ratR.add (zt G h (fun z p => sgB (bx (d0 z p) (bx (d1 z p) (b z p)))) (j + 1) β N) (zt G h (fun z p => sgB (b z p)) (j + 1) β N))
        (ratR.add (ratR.add (TT (bB (j + 1) β) N) (TT (bB (j + 1) β) N)) (ratR.add (TT (bB (j + 1) β) N) (TT (bB (j + 1) β) N)))) := by
  let s1 : St → Nat × Nat → Q := fun z p => sgB (bx (d0 z p) (b z p))
  let s0 : St → Nat × Nat → Q := fun z p => sgB (b z p)
  let cc : (St → Nat × Nat → Q) → St → Nat × Nat → Q := fun u z p => ratR.mul (al (2 ^ j) z p) (u z p)
  let cr : (St → Nat × Nat → Q) → St → Nat × Nat → Q := fun u z p => cc u (rz (j + 1) p.1 z) p
  let HA : (St → Nat × Nat → Q) → MP := fun u => YL G.N β (plqC (hb (2 ^ j)) (cc u) (j + 1))
  let HR : (St → Nat × Nat → Q) → MP := fun u => YL G.N β (plqS (cr u) (j + 1))
  have eS : ∀ u, PEq (HA u) (YL G.N β (plqS (cc u) (j + 1))) := fun u ρ => ev_YC G.N (j + 1) β ρ _ _ (fun z p e => by
    show ratR.mul (al (2 ^ j) z p) (u z p) = ratR.zero
    rw [show al (2 ^ j) z p = ratR.zero from ax_out _ _ _ e]
    generalize u z p = x
    lib_ring)
  have eR : ∀ u, PEq (HR u) (subst (sR G.N (nL (j + 1)) (σb (j + 1)) (stb (j + 1))) (HA u)) := fun u =>
    SwapVal.peq_trans (refl_Y G.N hN (j + 1) β (cc u) (cr u) (fun _ _ _ _ => rfl)) (fun ρ => (ThetaVal.subst_peq _ _ _ (eS u) ρ).symm)
  have eI : ∀ u, PEq (HA u) (subst (sR G.N (nL (j + 1)) (σb (j + 1)) (stb (j + 1))) (HR u)) := fun u =>
    SwapVal.peq_trans (eS u) (refl_Y G.N hN (j + 1) β (cr u) (cc u) (fun z p hz _ => by
      show cc u z p = cc u (rz (j + 1) p.1 (rz (j + 1) p.1 z)) p
      rw [rz_rz (j + 1) p.1 z hz]))
  have bS : ∀ u : St → Nat × Nat → Q, (∀ z p, BC G h hh (nL (j + 1)) (u z p)) → ∀ z p, BC G h hh (nL (j + 1)) (cc u z p) := fun u hu z p =>
    bc_mul G h hh _ _ _ (bc_ax G h hh _ _ _ _) (hu z p)
  have bA : ∀ u : St → Nat × Nat → Q, (∀ z p, BC G h hh (nL (j + 1)) (u z p)) → BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nL (j + 1))) (bB (j + 1) β) (HA u) := fun u hu =>
    BoundE.bd_ext ratR ratO (HaarGenE.haarGen G h hh (nL (j + 1))) _ _ _ (ev_g G h hh _ _ _ (fun ρ => (eS u ρ).symm)) (bd_YS G h hh hN (j + 1) β hβ (cc u) (bS u hu))
  have bR : ∀ u : St → Nat × Nat → Q, (∀ z p, BC G h hh (nL (j + 1)) (u z p)) → BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nL (j + 1))) (bB (j + 1) β) (HR u) := fun u hu =>
    bd_YS G h hh hN (j + 1) β hβ (cr u) (fun z p => bS u hu _ p)
  have u1 : ∀ z p, BC G h hh (nL (j + 1)) (s1 z p) := fun _ _ => bc_sg G h hh _ _
  have u0 : ∀ z p, BC G h hh (nL (j + 1)) (s0 z p) := fun _ _ => bc_sg G h hh _ _
  have m := exp_mean G h hh hgrp hOX hB0 (nL (j + 1)) (σb (j + 1)) (stb (j + 1)) _ _ _ (mir_box j) (HA s1) (HA s0) (HR s1) (HR s0)
    (on_half G.N j β _) (on_half G.N j β _) (eR s1) (eR s0) (eI s0) (bB (j + 1) β) (bA s1 u1) (bA s0 u0) (bR s1 u1) (bR s0 u0) N
  have e10 : PEq (mpAdd (HA s1) (HR s0)) (YL G.N β (plqS s1 (j + 1))) := join G.N j β s1 s0 s1 (fun _ _ _ _ _ => rfl) (fun z p hz hp k => by
    show sgB (bx (d0 z p) (b z p)) = sgB (b (rz (j + 1) p.1 z) p)
    rw [hr z p hz k, hb0 z p hz hp]
    rfl)
  have e11 : PEq (mpAdd (HA s1) (HR s1)) (YL G.N β (plqS (fun z p => sgB (bx (d0 z p) (bx (d1 z p) (b z p)))) (j + 1))) :=
    join G.N j β s1 s1 _ (fun z p _ _ k => by
      show sgB (bx (d0 z p) (bx (d1 z p) (b z p))) = sgB (bx (d0 z p) (b z p))
      rw [hl z p k]
      rfl) (fun z p hz hp k => by
      show sgB (bx (d0 z p) (bx (d1 z p) (b z p))) = sgB (bx (d0 (rz (j + 1) p.1 z) p) (b (rz (j + 1) p.1 z) p))
      rw [hr z p hz k, hb0 z p hz hp, hd z p hz]
      rfl)
  have e00 : PEq (mpAdd (HA s0) (HR s0)) (YL G.N β (plqS s0 (j + 1))) := join G.N j β s0 s0 s0 (fun _ _ _ _ _ => rfl) (fun z p hz hp _ => by
    show sgB (b z p) = sgB (b (rz (j + 1) p.1 z) p)
    rw [hb0 z p hz hp])
  rw [ep_congr G h hh _ _ _ e10 N, ep_congr G h hh _ _ _ e11 N, ep_congr G h hh _ _ _ e00 N] at m
  exact m

end

/-! ## the sheet of the plane (0,3) -/

def sh03 (a b : Nat) (z : St) (p : Nat × Nat) : Bool := (Nat.beq p.1 0 && Nat.beq p.2 3) && (Nat.beq z.1 a && Nat.beq z.2.2.2 b)

/-- the links in direction 3 over x_0 = a, x_3 = b -/
def et3 (a b : Nat) (z : St) (μ : Nat) : Bool := Nat.beq μ 3 && (Nat.beq z.1 a && Nat.beq z.2.2.2 b)

/-- **the sheets at x_0 = a and a + 1 differ by a coboundary** -/
theorem cob03 (k a b : Nat) (z : St) (p : Nat × Nat) (hp : p ∈ pls) :
    cob k (et3 (inc (2 ^ k) a) b) z p = bx (sh03 (inc (2 ^ k) a) b z p) (sh03 a b z p) := by
  have tw : ∀ y : Bool, bx (bx (bx false y) false) y = false := fun y => by cases y <;> rfl
  exact pls_all (fun p => cob k (et3 (inc (2 ^ k) a) b) z p = bx (sh03 (inc (2 ^ k) a) b z p) (sh03 a b z p)) rfl rfl (by
      show bx (bx (bx false (Nat.beq (inc (2 ^ k) z.1) (inc (2 ^ k) a) && Nat.beq z.2.2.2 b)) false) (Nat.beq z.1 (inc (2 ^ k) a) && Nat.beq z.2.2.2 b) =
        bx (Nat.beq z.1 (inc (2 ^ k) a) && Nat.beq z.2.2.2 b) (Nat.beq z.1 a && Nat.beq z.2.2.2 b)
      rw [beq_inc]
      generalize (Nat.beq z.1 a && Nat.beq z.2.2.2 b) = x
      generalize (Nat.beq z.1 (inc (2 ^ k) a) && Nat.beq z.2.2.2 b) = y
      cases x <;> cases y <;> rfl) rfl (tw (Nat.beq z.1 (inc (2 ^ k) a) && Nat.beq z.2.2.2 b)) (tw (Nat.beq z.1 (inc (2 ^ k) a) && Nat.beq z.2.2.2 b)) p hp

theorem beq_lst (j x : Nat) (hx : x < 2 ^ (j + 1)) : Nat.beq (re (2 ^ (j + 1)) x) 0 = Nat.beq x (lst j) := by
  cases Nat.decEq x (lst j) with
  | isTrue q =>
    rw [q, RevBlock.beq_rfl]
    unfold lst
    rw [re_re _ 0 (p2 _)]
    rfl
  | isFalse q =>
    rw [SMatLook.beq_f q]
    exact SMatLook.beq_f (fun t => q (by
      have u := re_re (2 ^ (j + 1)) x hx
      rw [t] at u
      exact u.symm))

theorem lo03 (j : Nat) (z : St) (p : Nat × Nat) (h : hb (2 ^ j) z p = true) : sh03 (lst j) 0 z p = false := by
  unfold sh03
  cases e : Nat.beq p.1 0 with
  | false => rfl
  | true =>
    unfold hb at h
    rw [e] at h
    have l : z.1 < 2 ^ j := WSplit.lt_of_blt h
    have b0 : Nat.beq z.1 (lst j) = false := SMatLook.beq_f (fun q => by
      rw [q] at l
      unfold lst at l
      rw [hs] at l
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le l (re_low _ 0 (p2 j))))
    rw [b0]
    cases Nat.beq p.2 3 <;> rfl

theorem hi03 (j : Nat) (z : St) (p : Nat × Nat) (_hz : InB (j + 1) z) (h : hb (2 ^ j) (rz (j + 1) p.1 z) p = true) : sh03 0 0 z p = false := by
  unfold sh03
  cases e : Nat.beq p.1 0 with
  | false => rfl
  | true =>
    unfold hb rz rc at h
    rw [e] at h
    have l : re (2 ^ (j + 1)) z.1 < 2 ^ j := WSplit.lt_of_blt h
    have b0 : Nat.beq z.1 0 = false := SMatLook.beq_f (fun q => by
      rw [q, hs] at l
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le l (re_low _ 0 (p2 j))))
    rw [b0]
    cases Nat.beq p.2 3 <;> rfl

theorem re03 (j : Nat) (z : St) (p : Nat × Nat) (hz : InB (j + 1) z) : sh03 0 0 (rz (j + 1) p.1 z) p = sh03 (lst j) 0 z p := by
  unfold sh03
  cases e : Nat.beq p.1 0 with
  | false => rfl
  | true =>
    have r : (rz (j + 1) p.1 z).1 = re (2 ^ (j + 1)) z.1 := by
      unfold rz rc
      rw [e]
      rfl
    rw [r, beq_lst j z.1 hz.1]
    rfl

theorem two03 (j : Nat) (β : Q) (b : St → Nat × Nat → Bool) (N : Nat) :
    zt SU2 haarSU2 (fun z p => sgB (bx (sh03 0 0 z p) (bx (sh03 (lst j) 0 z p) (b z p)))) (j + 1) β N = zt SU2 haarSU2 (fun z p => sgB (b z p)) (j + 1) β N := by
  apply cancel (qN (factN N)) _ _ (ActLim.fact_cN_pos N).2
  rw [← tl_zt, ← tl_zt, ← tl_cob (j + 1) (et3 (inc (2 ^ (j + 1)) (lst j)) 0) (fun z p => sgB (b z p)) β N]
  refine congrArg (fun l => TL l (j + 1) β N) (plqS_ext _ _ _ (fun z p _ hp => ?_))
  show sgB _ = ratR.mul (sgB (cob (j + 1) (et3 (inc (2 ^ (j + 1)) (lst j)) 0) z p)) (sgB (b z p))
  have i : inc (2 ^ (j + 1)) (lst j) = 0 := ne_zero _ (p2 _)
  rw [cob03 _ _ _ z p hp, i, ← sg_bx]
  cases sh03 0 0 z p <;> cases sh03 (lst j) 0 z p <;> cases b z p <;> rfl

/-! ## the ratio -/

/-- the ratio of the partition functions twisted in the planes (1,2), (0,3) and in the plane (1,2) -/
def ratS (k : Nat) (β : Q) (n : Nat) : Q :=
  qdiv (TZ SU2 haarSU2 HaarOKSU2.haar_ok [(1, 2), (0, 3)] k β n) (TZ SU2 haarSU2 HaarOKSU2.haar_ok [(1, 2)] k β n)

theorem ratS_mul (k : Nat) (β : Q) (m : Nat) :
    ratR.mul (ratS k β (2 * m + 2)) (zt SU2 haarSU2 (sg [(1, 2)]) k β (2 * m + 2)) = zt SU2 haarSU2 (sg [(1, 2), (0, 3)]) k β (2 * m + 2) := by
  have i : ratR.mul (TZ SU2 haarSU2 HaarOKSU2.haar_ok [(1, 2)] k β (2 * m + 2)) (invQ (TZ SU2 haarSU2 HaarOKSU2.haar_ok [(1, 2)] k β (2 * m + 2))) = ratR.one :=
    mul_invQ _ (tz_pos SU2 haarSU2 HaarOKSU2.haar_ok [(1, 2)] k β m).2
  apply cancel (qN (factN (2 * m + 2))) _ _ (ActLim.fact_cN_pos (2 * m + 2)).2
  rw [← tz_zt [(1, 2), (0, 3)]]
  show ratR.mul _ (ratR.mul (ratR.mul (TZ SU2 haarSU2 HaarOKSU2.haar_ok [(1, 2), (0, 3)] k β (2 * m + 2)) (invQ (TZ SU2 haarSU2 HaarOKSU2.haar_ok [(1, 2)] k β (2 * m + 2)))) _) = _
  have t := tz_zt [(1, 2)] k β (2 * m + 2)
  generalize invQ (TZ SU2 haarSU2 HaarOKSU2.haar_ok [(1, 2)] k β (2 * m + 2)) = v at i ⊢
  rw [t] at i
  generalize TZ SU2 haarSU2 HaarOKSU2.haar_ok [(1, 2), (0, 3)] k β (2 * m + 2) = x
  generalize zt SU2 haarSU2 (sg [(1, 2)]) k β (2 * m + 2) = y at i ⊢
  generalize qN (factN (2 * m + 2)) = w at i ⊢
  refine Eq.trans (b := ratR.mul x (ratR.mul (ratR.mul w y) v)) (by lib_ring) ?_
  rw [i]
  lib_ring

theorem sg_two (z : St) (p : Nat × Nat) (hp : p ∈ pls) : sg [(1, 2), (0, 3)] z p = sgB (bx (sh03 0 0 z p) (bF [(1, 2)] z p)) := by
  have f0 : ∀ x : Bool, sgB x = sgB (bx x false) := fun x => by cases x <;> rfl
  exact pls_all (fun p => sg [(1, 2), (0, 3)] z p = sgB (bx (sh03 0 0 z p) (bF [(1, 2)] z p))) rfl rfl (f0 (Nat.beq z.1 0 && Nat.beq z.2.2.2 0)) rfl rfl rfl p hp

/-- **the ratio is positive and at most 1 + δ** for every δ > 0 at all large even orders -/
theorem ratS_bd (j : Nat) (β : Q) (hβ : ratO.le ratR.zero β) (δ : Q) (hδ : ratPos.nn δ) (hδ0 : δ ≠ ratR.zero) :
    ∃ N0, ∀ m, N0 ≤ 2 * m + 2 → YMChain.Pos ratR ratO (ratS (j + 1) β (2 * m + 2)) ∧ ratO.le (ratS (j + 1) β (2 * m + 2)) (ratR.add ratR.one δ) := by
  have bn : ratO.le ratR.zero (bB (j + 1) β) := by
    unfold bB
    induction plqS (fun _ _ => ratR.one) (j + 1) with
    | nil => exact ratO.le_refl _
    | cons a l ih => exact nnadd _ _ hβ ih
  have d2 : ratR.add (ratR.mul δ hf) (ratR.mul δ hf) = δ := by
    refine Eq.trans (b := ratR.mul δ (ratR.add hf hf)) (by lib_ring) ?_
    rw [hf2]
    lib_ring
  obtain ⟨N0, h⟩ := err_small (bB (j + 1) β) (ratR.mul δ hf) (BoxConv.nn0 bn) (ratPos.nn_mul _ _ hδ (BoxConv.nn0 hf_nn)) (fun e => hδ0 (by
    rw [← d2, e]
    lib_ring))
  refine ⟨N0, fun m hm => ?_⟩
  obtain ⟨i, ei⟩ := LibNatSub.le_ex hm
  have t : ratO.le (TT (bB (j + 1) β) (2 * m + 2)) (ratR.mul δ hf) := by
    apply VThetaLo.le_of_sub_nn ratR ratO
    rw [ei]
    exact BoxConv.le0 (h i)
  have t2 := ratO.add_le_add _ _ _ _ t t
  rw [d2] at t2
  have g := tw_sheet SU2 haarSU2 HaarOKSU2.haar_ok SU2Grp.su2_isGroup StrongSU2.su2_only (Nat.succ_pos 1) (Nat.succ_pos 7) j β hβ (sh03 0 0) (sh03 (lst j) 0)
    (bF [(1, 2)]) (fun z p _ hp => pls_all (fun p => bF [(1, 2)] (rz (j + 1) p.1 z) p = bF [(1, 2)] z p) rfl rfl rfl rfl rfl rfl p hp)
    (lo03 j) (hi03 j) (re03 j) (2 * m + 2)
  rw [two03] at g
  have g1 := halve _ _ _ g
  rw [← zt_ext (sg [(1, 2), (0, 3)]) _ (j + 1) β (2 * m + 2) (fun z p _ hp => sg_two z p hp)] at g1
  have g2 : ratO.le (zt SU2 haarSU2 (sg [(1, 2), (0, 3)]) (j + 1) β (2 * m + 2)) (ratR.add (zt SU2 haarSU2 (sg [(1, 2)]) (j + 1) β (2 * m + 2)) δ) :=
    ratO.le_trans _ _ _ g1 (ratO.add_le_add _ _ _ _ (ratO.le_refl _) t2)
  have l1 := zt_low j β (sg [(1, 2)]) m
  have l2 := zt_low j β (sg [(1, 2), (0, 3)]) m
  have r := ratS_mul (j + 1) β m
  have n01 : ∀ x : Q, ratO.le ratR.one x → YMChain.Pos ratR ratO x := fun x hx => ⟨ratO.le_trans _ _ _ one_nn hx, fun e => by
    rw [e] at hx
    exact HaarGenS.one_ne (ratO.le_antisymm _ _ hx one_nn)⟩
  have p1 := n01 _ l1
  have p2' := n01 _ l2
  generalize zt SU2 haarSU2 (sg [(1, 2), (0, 3)]) (j + 1) β (2 * m + 2) = u at *
  generalize zt SU2 haarSU2 (sg [(1, 2)]) (j + 1) β (2 * m + 2) = v at *
  generalize ratS (j + 1) β (2 * m + 2) = x at *
  refine ⟨⟨B2Box.nn_cancel ratR ratO v x p1 (ratO.le_trans _ _ _ p2'.1 (R2aAbs.leq ratR ratO _ _ (by
    rw [← r]
    lib_ring))), fun e => p2'.2 (by
    rw [← r, e]
    lib_ring)⟩, ?_⟩
  apply VThetaLo.le_of_sub_nn ratR ratO
  apply B2Box.nn_cancel ratR ratO v _ p1
  have k := ratO.mul_nonneg _ _ (BoxConv.le0 hδ) (UVRec.to_sub ratR ratO _ _ l1)
  refine ratO.le_trans _ _ _ (nnadd _ _ (UVRec.to_sub ratR ratO _ _ g2) k) (R2aAbs.leq ratR ratO _ _ ?_)
  rw [← r]
  lib_ring

end TwistRat

#print axioms TwistRat.int_w
#print axioms TwistRat.int_YS
#print axioms TwistRat.zt_low
#print axioms TwistRat.tw_sheet
#print axioms TwistRat.cob03
#print axioms TwistRat.two03
#print axioms TwistRat.ratS_mul
#print axioms TwistRat.ratS_bd
