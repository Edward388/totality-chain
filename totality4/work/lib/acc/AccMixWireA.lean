/-
  lib/acc/AccMixWireA.lean — T46 shared library, P vs NP cell 5' (round 463, wall W60: n log n with a modulus-free
  constant). RHardA f n C A: C (s+2) + A <= |P| gives Hard6 of every restriction; MOD_q (q = Q + 1, 6 nonzero mod q)
  is RHardA with C = 12, A = 2Q (rhardA_modq, off_hardA). The per-set step (mix_subA, from the core mix_coreH that takes
  the Hard6 instance directly) and the scale average with additive slack (AccScaleSumE.all_failE, E = 2C + A) give
  4 n J <= 16 C W + n whenever 8 (2C + A) 2^J <= n (mix_nlognA): the modulus only shortens the range of scales. For
  MOD_q: 4 n J <= 192 W + n when 8 (24 + 2Q) 2^J <= n (mix_modqA), so W = Omega(n log(n/q)) with an absolute constant.
    RHardA, off_hardA, rhardA_modq, mix_coreH, mix_subA, no_success_mixA, mix_wiresA, finA, mix_nlognA, mix_modqA
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMixWire
import lib.acc.AccScaleSumE
namespace LibAccMixWireA
set_option autoImplicit false
open LibMod
open LibAccMod2Affine (sw)
open LibAccSignFix (memK cK)
open LibAccDep2Sep (gsum cntS selF cnt_lt)
open LibAccDep2Sub (lnz lnz_lt lnz_spec)
open LibAccDep2Hard (Hard6)
open LibAccDep2Gen (mixF sw_mix)
open LibAccHashAvg (cX)
open LibAccScaleSum (bad)
open LibAccDep2Wire (cnt_two)
open LibAccACLin (Agr memK_app)
open LibAccAOKill (LG aoV occ badL zl KA memK_zl ao_const aoV_congr)
open LibAccAOCount (isBadAO cnt_congr free_ge ka_split)
open LibAccAORep (gen_sep_g md6_congr dep_free)
open LibAccDep2Gen2 (hard_congr)
open LibAccSignLinN (key12)
open LibAccHashAvg (inX)
open LibAccHashSum (fact fact_pos)
open LibAccScaleSum (Sc)
open LibAccDep2Wire (scale_ok)
open LibAccMixSub (lv supp isBadMD Ag hSg tJ Dg tJ_lt single_rep2 two_bad)
open LibAccMixWire (bad_split le_mul_pos)

/-- restriction hardness with a multiplicative constant C and an additive slack A. -/
def RHardA (f : (Nat → Bool) → Bool) (n C A : Nat) : Prop :=
  ∀ (P base : Nat → Bool) (s : Nat), C * (s + 2) + A ≤ cntS P n → Hard6 (fun y => f (mixF P base y)) (cntS P n) (s + 1)

theorem off_hardA (Q : Nat) (h6 : md (Q + 1) 6 ≠ 0) (c k s : Nat) (hk : 12 * (s + 2) + 2 * Q ≤ k) :
    Hard6 (fun y => Nat.beq (md (Q + 1) (c + sw (fun _ => 1) y k)) 0) k (s + 1) := by
  have qp : 0 < Q + 1 := Nat.succ_pos Q
  have he : md (Q + 1) (Q * c) ≤ Q := Nat.le_of_lt_succ (md_lt qp (Q * c))
  have hce : md (Q + 1) (c + md (Q + 1) (Q * c)) = 0 := by
    rw [md_add_r qp]
    exact md_zero_of_dvd qp ⟨c, by lib_nat⟩
  have big : Q + (12 * (s + 1 + 1) + Q) ≤ k := by
    have e : 12 * (s + 2) + 2 * Q = Q + (12 * (s + 1 + 1) + Q) := by lib_nat
    rw [e] at hk
    exact hk
  have ek : md (Q + 1) (Q * c) ≤ k := Nat.le_trans he (Nat.le_trans (Nat.le_add_right Q _) big)
  match Nat.le.dest ek with
  | ⟨k', hk'⟩ =>
    subst hk'
    have hn : 12 * (s + 1 + 1) + Q ≤ k' := by
      match Nat.lt_or_ge k' (12 * (s + 1 + 1) + Q) with
      | .inl l => exact absurd big (Nat.not_le_of_gt (Nat.lt_of_le_of_lt (Nat.add_le_add_right he k') (Nat.add_lt_add_left l Q)))
      | .inr g => exact g
    exact LibAccHardRestrict.hard_offset Q h6 c _ k' (s + 1) (12 * (s + 1 + 1)) hce (key12 (s + 1)) hn


theorem rhardA_modq (Q : Nat) (h6 : md (Q + 1) 6 ≠ 0) (n : Nat) :
    RHardA (fun x => Nat.beq (md (Q + 1) (sw (fun _ => 1) x n)) 0) n 12 (2 * Q) := by
  intro P base s hs
  apply hard_congr _ (fun y => Nat.beq (md (Q + 1) (sw (fun j => cond (P j) 0 1) base n + sw (fun _ => 1) y (cntS P n))) 0) _ _
    (fun y => by show Nat.beq (md (Q + 1) (sw (fun _ => 1) (mixF P base y) n)) 0 = _; rw [sw_mix])
  exact off_hardA Q h6 _ (cntS P n) s hs


theorem mix_coreH (n r : Nat) (G : Nat → LG) (T : Nat → Bool) (f : (Nat → Bool) → Bool)
    (hc : ∀ x, T (md 6 (gsum (fun i => lv n (G i) x) r)) = f x) (X P base : Nat → Bool)
    (hPn : ∀ j, P j = true → j < n) (hPX : ∀ j, P j = true → X j = true)
    (hAgr : ∀ y, Agr (KA X n G r) (mixF P base y))
    (kpos : 0 < cntS P n)
    (hH : Hard6 (fun y => f (mixF P base y)) (cntS P n) (cntS (fun i => isBadMD X n (G i)) r + 1)) : False := by
  apply gen_sep_g (cntS P n) r (fun i => isBadMD X n (G i)) (fun i => Ag P n (G i)) (fun i => hSg P base n (G i))
    (fun i => tJ P (Dg X n (G i)) n) (fun i => lv n (G i) (mixF P base (fun _ => true)))
    (fun i => lv n (G i) (mixF P base (fun _ => false))) (fun i y => lv n (G i) (mixF P base y)) T
    (fun y => f (mixF P base y)) _ (fun i _ _ => tJ_lt P _ n kpos) hH (fun y => hc (mixF P base y))
  intro i hi y
  cases hg : G i with
  | md a h =>
    cases hs : bad (fun j => !(Nat.beq (md 6 (a j)) 0)) X n
    · show lv n (.md a h) (mixF P base y) = cond (bad (fun j => !(Nat.beq (md 6 (a j)) 0)) X n) _
        (cond (y (tJ P (fun j => !(Nat.beq (md 6 (a j)) 0)) n)) (lv n (.md a h) (mixF P base (fun _ => true)))
          (lv n (.md a h) (mixF P base (fun _ => false))))
      rw [hs]
      apply single_rep2 P base _ n (fun x => lv n (.md a h) x) _ _ y
      · intro j j' hj hj' pj pj' dj dj'
        exact two_bad _ X n hs j j' hj hj' (hPX j pj) (hPX j' pj') dj dj'
      · intro y1 y2 hag
        show h (md 6 (sw a (mixF P base y1) n)) = h (md 6 (sw a (mixF P base y2) n))
        rw [md6_congr a _ _ n (fun j hj hne => by
          cases q : Nat.beq (md 6 (a j)) 0
          · exact absurd (hag j hj (by show (!Nat.beq (md 6 (a j)) 0) = true; rw [q]; rfl)) hne
          · exact Nat.eq_of_beq_eq_true q)]
    · show h (md 6 (sw a (mixF P base y) n)) = cond (bad (fun j => !(Nat.beq (md 6 (a j)) 0)) X n)
        (h (md 6 (sw (fun j => cond (P j) 0 (a j)) base n + md 6 (sw (fun t => a (selF P n t)) y (cntS P n))))) _
      rw [hs, sw_mix, md_add_r (by decide : 0 < 6)]
      rfl
  | ao b lits uu vv =>
    show lv n (.ao b lits uu vv) (mixF P base y) = cond false _
      (cond (y (tJ P (Dg X n (.ao b lits uu vv)) n)) (lv n (.ao b lits uu vv) (mixF P base (fun _ => true)))
        (lv n (.ao b lits uu vv) (mixF P base (fun _ => false))))
    apply single_rep2 P base _ n (fun x => lv n (.ao b lits uu vv) x) _ _ y
    · intro j j' hj hj' pj pj' dj dj'
      cases hb : badL X n lits
      · have dj2 : occ lits j = true := by
          have w : cond (badL X n lits) (fun _ => false) (fun j => occ lits j) j = true := dj
          rw [hb] at w; exact w
        have dj2' : occ lits j' = true := by
          have w : cond (badL X n lits) (fun _ => false) (fun j => occ lits j) j' = true := dj'
          rw [hb] at w; exact w
        exact two_bad (fun j => occ lits j) X n hb j j' hj hj' (hPX j pj) (hPX j' pj') dj2 dj2'
      · have w : cond (badL X n lits) (fun _ => false) (fun j => occ lits j) j = true := dj
        rw [hb] at w; exact absurd w (fun z => Bool.noConfusion z)
    · intro y1 y2 hag
      show cond (aoV b (mixF P base y1) lits) uu vv = cond (aoV b (mixF P base y2) lits) uu vv
      cases hb : badL X n lits
      · rw [aoV_congr b _ _ lits (fun j hj => by
          match Nat.lt_or_ge j n with
          | .inl l =>
            exact hag j l (by
              show cond (badL X n lits) (fun _ => false) (fun j => occ lits j) j = true
              rw [hb]; exact hj)
          | .inr g =>
            have pf : P j = false := by
              cases q : P j
              · rfl
              · exact absurd (hPn j q) (Nat.not_lt_of_ge g)
            show cond (P j) _ (base j) = cond (P j) _ (base j)
            rw [pf]; rfl)]
      · rw [ao_const X n G r i hi b lits uu vv hg hb _ _ (hAgr y1) (hAgr y2)]


theorem mix_subA (n r : Nat) (G : Nat → LG) (T : Nat → Bool) (f : (Nat → Bool) → Bool) (C A : Nat) (Cp : 0 < C)
    (hR : RHardA f n C A) (hc : ∀ x, T (md 6 (gsum (fun i => lv n (G i) x) r)) = f x) (X : Nat → Bool)
    (hbig : C * (cntS (fun i => isBadMD X n (G i)) r + 2) + A + cntS (fun t => isBadAO X n (G t)) r ≤ cX X n) : False := by
  let K := KA X n G r
  let P : Nat → Bool := fun j => Nat.blt j n && !memK K j
  have hPn : ∀ j, P j = true → j < n := by
    intro j hp
    cases q : Nat.blt j n
    · have w : (Nat.blt j n && !memK K j) = true := hp
      rw [q] at w; exact absurd w (fun z => Bool.noConfusion z)
    · exact Nat.le_of_ble_eq_true q
  have hmem : ∀ j, P j = true → memK K j = false := by
    intro j hp
    cases q : memK K j
    · rfl
    · have w : (Nat.blt j n && !memK K j) = true := hp
      rw [q] at w
      cases q2 : Nat.blt j n <;> rw [q2] at w <;> exact absurd w (fun z => Bool.noConfusion z)
  have hPX : ∀ j, P j = true → X j = true := by
    intro j hp
    have jn := hPn j hp
    have mk := hmem j hp
    match ka_split X n G r with
    | ⟨M, hM, _⟩ =>
      have mz : memK (zl X n) j = false := by
        cases q : memK (zl X n) j
        · rfl
        · have w := memK_app M j (zl X n) q
          have w2 : memK K j = true := by show memK (KA X n G r) j = true; rw [hM]; exact w
          rw [mk] at w2; exact absurd w2 (fun z => Bool.noConfusion z)
      rw [memK_zl, LibAccSignQ.blt_lt jn] at mz
      cases q : X j
      · rw [q] at mz; exact absurd mz (fun z => Bool.noConfusion z)
      · rfl
  have hP0 : ∀ j, memK K j = true → P j = false := by
    intro j hm
    show (Nat.blt j n && !memK K j) = false
    rw [hm]; cases Nat.blt j n <;> rfl
  have hfree : C * (cntS (fun i => isBadMD X n (G i)) r + 2) + A ≤ cntS P n := by
    have fg := free_ge X n G r
    have ce : cntS P n = cntS (fun j => !memK (KA X n G r) j) n :=
      cnt_congr _ _ n (fun j hj => by show (Nat.blt j n && !memK K j) = _; rw [LibAccSignQ.blt_lt hj]; rfl)
    rw [ce]
    match Nat.lt_or_ge (cntS (fun j => !memK (KA X n G r) j) n) (C * (cntS (fun i => isBadMD X n (G i)) r + 2) + A) with
    | .inl l =>
      exact absurd (Nat.le_trans hbig fg) (Nat.not_le_of_gt (Nat.add_lt_add_right l _))
    | .inr g => exact g
  have kpos : 0 < cntS P n :=
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.mul_pos Cp (Nat.succ_pos _)) (Nat.le_add_right _ A)) hfree
  exact mix_coreH n r G T f hc X P (fun j => cK K j) hPn hPX (fun y => LibAccMixSub.agr_mix K P hP0 y) kpos
    (hR P (fun j => cK K j) _ hfree)


theorem no_success_mixA (n r : Nat) (G : Nat → LG) (T : Nat → Bool) (f : (Nat → Bool) → Bool) (C A : Nat) (Cp : 0 < C)
    (hR : RHardA f n C A) (hc : ∀ x, T (md 6 (gsum (fun i => lv n (G i) x) r)) = f x) (K α β : Nat) :
    cX (inX (fact n) K α β) n + 1 ≤ C * Sc (fun i => supp (G i)) r n K α β + (2 * C + A) := by
  have hs : cntS (fun i => isBadMD (inX (fact n) K α β) n (G i)) r + cntS (fun t => isBadAO (inX (fact n) K α β) n (G t)) r
      = Sc (fun i => supp (G i)) r n K α β := bad_split (inX (fact n) K α β) n G r
  match Nat.lt_or_ge (cX (inX (fact n) K α β) n) (C * (cntS (fun i => isBadMD (inX (fact n) K α β) n (G i)) r + 2) + A
      + cntS (fun t => isBadAO (inX (fact n) K α β) n (G t)) r) with
  | .inl l =>
    refine Nat.le_trans l (Nat.le_trans (Nat.add_le_add_left (le_mul_pos _ C Cp) _) (Nat.le_of_eq ?_))
    rw [← hs]
    generalize cntS (fun i => isBadMD (inX (fact n) K α β) n (G i)) r = a
    generalize cntS (fun t => isBadAO (inX (fact n) K α β) n (G t)) r = b
    lib_nat
  | .inr g => exact absurd (mix_subA n r G T f C A Cp hR hc _ g) (fun z => z)

theorem mix_wiresA (n r : Nat) (G : Nat → LG) (T : Nat → Bool) (f : (Nat → Bool) → Bool) (C A K0 J : Nat) (Cp : 0 < C)
    (hR : RHardA f n C A) (hc : ∀ x, T (md 6 (gsum (fun i => lv n (G i) x) r)) = f x)
    (hK : ∀ j, j < J → K0 * 2 ^ j ≤ fact n + 1) :
    n * K0 * J ≤ 4 * C * K0 * gsum (fun i => cX (supp (G i)) n) r + 2 * (2 * C + A) * (fact n + 1) :=
  LibAccScaleSumE.all_failE (fun i => supp (G i)) r n K0 J C (2 * C + A) hK
    (fun j _ α β _ _ => no_success_mixA n r G T f C A Cp hR hc (K0 * 2 ^ j) α β)

theorem finA (C E m f W J : Nat) (Ep : 0 < E)
    (main : (m + 1) * (8 * E * (f + 1)) * J ≤ 4 * C * (8 * E * (f + 1)) * W + 2 * E * (f * (m + 1) + 1)) :
    4 * (m + 1) * J ≤ 16 * C * W + (m + 1) := by
  have K0pos : 0 < 8 * E * (f + 1) := Nat.mul_pos (Nat.mul_pos (by decide) Ep) (Nat.succ_pos f)
  have big : 2 * E * (f * (m + 1) + 1) * 4 ≤ (m + 1) * (8 * E * (f + 1)) := by
    rw [show (m + 1) * (8 * E * (f + 1)) = 2 * E * (f * (m + 1) + 1) * 4 + 8 * E * m by lib_nat]
    exact Nat.le_add_right _ _
  have m4 := Nat.mul_le_mul_right 4 main
  have m5 : (4 * (m + 1) * J) * (8 * E * (f + 1)) ≤ (16 * C * W + (m + 1)) * (8 * E * (f + 1)) := by
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans m4 ?_)
    · lib_nat
    · rw [show (4 * C * (8 * E * (f + 1)) * W + 2 * E * (f * (m + 1) + 1)) * 4
          = 4 * C * (8 * E * (f + 1)) * W * 4 + 2 * E * (f * (m + 1) + 1) * 4 by lib_nat]
      refine Nat.le_trans (Nat.add_le_add_left big _) (Nat.le_of_eq ?_)
      lib_nat
  exact Nat.le_of_mul_le_mul_right m5 K0pos

/-- **n log n wires with a modulus-free constant.** -/
theorem mix_nlognA (m r : Nat) (G : Nat → LG) (T : Nat → Bool) (f : (Nat → Bool) → Bool) (C A J : Nat) (Cp : 0 < C)
    (hR : RHardA f (m + 1) C A) (hJ : 8 * (2 * C + A) * 2 ^ J ≤ m + 1)
    (hc : ∀ x, T (md 6 (gsum (fun i => lv (m + 1) (G i) x) r)) = f x) :
    4 * (m + 1) * J ≤ 16 * C * gsum (fun i => cX (supp (G i)) (m + 1)) r + (m + 1) := by
  have Ep : 0 < 2 * C + A := Nat.lt_of_lt_of_le (Nat.mul_pos (by decide) Cp) (Nat.le_add_right _ A)
  have main := mix_wiresA (m + 1) r G T f C A (8 * (2 * C + A) * (fact m + 1)) J Cp hR hc
    (scale_ok (2 * C + A) m (fact m) J (fact_pos m) hJ)
  have e : fact (m + 1) = fact m * (m + 1) := rfl
  rw [e] at main
  exact finA C (2 * C + A) m (fact m) _ J Ep main

/-- **MOD_q: 4 n J ≤ 192 W + n once 8 (24 + 2Q) 2^J ≤ n.** -/
theorem mix_modqA (Q : Nat) (h6 : md (Q + 1) 6 ≠ 0) (m r : Nat) (G : Nat → LG) (T : Nat → Bool) (J : Nat)
    (hJ : 8 * (2 * 12 + 2 * Q) * 2 ^ J ≤ m + 1)
    (hc : ∀ x, T (md 6 (gsum (fun i => lv (m + 1) (G i) x) r)) = Nat.beq (md (Q + 1) (sw (fun _ => 1) x (m + 1))) 0) :
    4 * (m + 1) * J ≤ 16 * 12 * gsum (fun i => cX (supp (G i)) (m + 1)) r + (m + 1) :=
  mix_nlognA m r G T _ 12 (2 * Q) J (by decide) (rhardA_modq Q h6 (m + 1)) hJ hc

end LibAccMixWireA

#print axioms LibAccMixWireA.off_hardA
#print axioms LibAccMixWireA.rhardA_modq
#print axioms LibAccMixWireA.mix_coreH
#print axioms LibAccMixWireA.mix_subA
#print axioms LibAccMixWireA.no_success_mixA
#print axioms LibAccMixWireA.mix_wiresA
#print axioms LibAccMixWireA.finA
#print axioms LibAccMixWireA.mix_nlognA
#print axioms LibAccMixWireA.mix_modqA
