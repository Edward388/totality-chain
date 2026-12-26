/-
  lib/acc/AccSepLB2L.lean — T46 shared library, P vs NP cell 5' (round 1392, the b2 separation chain made linear).
  AccSepLB2 and AccFailB2 with the quadratic hard-point supply AccZs4Quad.zs4_quad ((28 F + 11)(10 F + 1) inputs)
  replaced by the linear one AccW65ZsPf.w65zs_23 (500 (F + 1) inputs): sepL_b2L, sepLX_b2L, sepLXR_b2L (separation),
  failDZ_b2L, failDT_b2L (a MOD_6 circuit of any depth computing the second count bit has
  |X| + 1 <= 500 (F + 1) + |X ∩ E| for every input set X; F = separating forms, E = inputs reached by band gates).
  This is AccFailDT.failDT (OR, |X| <= 10 F + |X ∩ E|) for b2 with the constant 10 replaced by 500.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFailB2
import lib.acc.AccW65ZsPf
namespace LibAccSepLB2L
set_option autoImplicit false
open LibMod
open LibAccMod2Affine (sw)
open LibAccDep2Sep (gsum gsum_congr cntS selF)
open LibAccDep2Sub (emb sw_emb sel_mem)
open LibAccSep3X (sel_inj)
open LibAccDep3Red (bv)
open LibAccDepGen (Lay lay up up_congr)
open LibAccHashAvg (cX)
open LibAccScaleSum (bad)
open LibAccDep2Wire (Ns cntS_eq)
open LibAccDep3Fail (orR orR_intro bad_two ns_of and_t cX_split)
open LibAccLayAff (SLay lays cnt0)
open LibAccSepL (FB FG NGood Z)
open LibAccReachN (RN)
open LibAccFailD (rnext rn_mono)
open LibAccFailDB (or_ff)
open LibAccFailDZ (ZLay zl mkLZ ZOK lays_mkLZ rn_mkLZ)
open LibAccFailDT (TLay tl tc mkZ B0 Z0 Q1 Et EZ zl_mkZ band_lt zok_mkZ)
open LibAccSepLB2 (b2v b2v_sep)
open LibAccFailB2 (shift)

theorem cnt_sw (z : Nat → Bool) : ∀ n, LibAccSubXor.cntB z n = sw (fun _ => 1) z n
  | 0 => rfl
  | n + 1 => by
    show LibAccSubXor.cntB z n + cond (z n) 1 0 = sw (fun _ => 1) z n + cond (z n) 1 0
    rw [cnt_sw z n]

/-- **Separation for count-bit targets, linear.** -/
theorem sepL_b2L (n r : Nat) (L : List SLay) (T : Nat → Bool) (f : (Nat → Bool) → Bool)
    (h0 : cnt0 r L ≤ n)
    (hN : NGood n r L (fun _ => 0) LibAccDep2OrW.eb)
    (hn : 500 * (FB r L + 1) ≤ n)
    (hf : ∀ x : Nat → Bool, (md 4 (sw (fun _ => 1) x n) = 2 ∨ md 4 (sw (fun _ => 1) x n) = 3) →
      f x ≠ f (fun _ => false))
    (hc : ∀ x, T (md 6 (gsum (LibAccDepGen.up (lays L) (fun t => cond (x t) 1 0)) r)) = f x) : False := by
  obtain ⟨z, hz, h23⟩ := LibAccW65ZsPf.w65zs_23 (FB r L) n (fun k j => FG r L (fun _ => 0) LibAccDep2OrW.eb k j) hn
  rw [cnt_sw] at h23
  exact LibAccSepLH.sepL_hard n r L T f h0 hN ⟨z, fun k hk => hz k hk, hf z h23⟩ hc

/-- **The subcube form, linear.** -/
theorem sepLX_b2L (n r : Nat) (ab hb : Nat → Nat → Nat) (S1 : Nat → Bool) (L : List SLay) (T : Nat → Bool)
    (P : Nat → Bool)
    (hN : NGood (cntS P n) r ((((cntS P n), (fun t i => ab t (selF P n i)), hb), S1) :: L) (fun _ => 0)
      LibAccDep2OrW.eb)
    (hn : 500 * (FB r ((((cntS P n), (fun t i => ab t (selF P n i)), hb), S1) :: L) + 1) ≤ cntS P n)
    (hc : ∀ x, T (md 6 (gsum (up (lays L) (fun t => bv n ab hb t x)) r)) = b2v x n) : False := by
  refine sepL_b2L (cntS P n) r ((((cntS P n), (fun t i => ab t (selF P n i)), hb), S1) :: L) T
    (fun y => b2v (emb P y) n) (Nat.le_refl _) hN hn (fun y hy => ?_) (fun y => ?_)
  · have e0 : sw (fun _ => 1) (emb P y) n = sw (fun _ => 1) y (cntS P n) := sw_emb P (fun _ => 1) y n
    have e1 : sw (fun _ => 1) (emb P (fun _ => false)) n = sw (fun _ => 1) (fun _ => false) (cntS P n) :=
      sw_emb P (fun _ => 1) (fun _ => false) n
    show Nat.ble 2 (md 4 (sw (fun _ => 1) (emb P y) n)) ≠ Nat.ble 2 (md 4 (sw (fun _ => 1) (emb P (fun _ => false)) n))
    rw [e0, e1]
    exact b2v_sep y (cntS P n) hy
  · show T (md 6 (gsum (up (lays L) (lay (cntS P n) (fun t i => ab t (selF P n i)) hb (fun s => cond (y s) 1 0))) r)) = _
    have hv : ∀ t, lay (cntS P n) (fun t i => ab t (selF P n i)) hb (fun s => cond (y s) 1 0) t = bv n ab hb t (emb P y) :=
      fun t => by
        rw [LibAccSepLX.lay_bv]
        show hb t (md 6 (sw (fun i => ab t (selF P n i)) y (cntS P n))) = hb t (md 6 (sw (ab t) (emb P y) n))
        rw [sw_emb P (ab t) y n]
    rw [gsum_congr _ _ r (fun i _ => up_congr (lays L) _ _ hv i)]
    exact hc (emb P y)

theorem sepLXR_b2L (n r : Nat) (ab hb : Nat → Nat → Nat) (S1 : Nat → Bool) (L : List SLay) (T : Nat → Bool)
    (P : Nat → Bool)
    (hR : LibAccReachN.RN (cntS P n) r ((((cntS P n), (fun t i => ab t (selF P n i)), hb), S1) :: L) (fun t j => j = t))
    (hn : 500 * (FB r ((((cntS P n), (fun t i => ab t (selF P n i)), hb), S1) :: L) + 1) ≤ cntS P n)
    (hc : ∀ x, T (md 6 (gsum (up (lays L) (fun t => bv n ab hb t x)) r)) = b2v x n) : False :=
  sepLX_b2L n r ab hb S1 L T P
    (LibAccReachN.ngood_of _ r _ _ _ _ (fun t j hz => LibAccReachN.eb_supp t j hz) hR) hn hc

/-- **Failure count with big and excluded gates, second count bit, linear.** -/
theorem failDZ_b2L (n r : Nat) (ab hb : Nat → Nat → Nat) (B0 Z0 : Nat → Bool) (L : List ZLay) (T : Nat → Bool)
    (P : Nat → Bool)
    (hz0 : ∀ t j, j < n → Z0 t = true → Ns ab t j = true → P j = false)
    (hZ : ZOK P n L (fun t j => !(B0 t || Z0 t) && Ns ab t j))
    (hc : ∀ x, T (md 6 (gsum (up (zl L) (fun t => bv n ab hb t x)) r)) = b2v x n) :
    cX P n + 1 ≤ 500 * (FB r ((((cntS P n), (fun t i => ab t (selF P n i)), hb), fun t => B0 t || bad (Ns ab t) P n) ::
      mkLZ P n L (fun t j => !(B0 t || Z0 t) && Ns ab t j)) + 1) := by
  show gsum (fun j => LibAccHashCnt.ind (P j)) n + 1 ≤ _
  rw [← cntS_eq P n]
  match Nat.lt_or_ge (cntS P n) (500 * (FB r ((((cntS P n), (fun t i => ab t (selF P n i)), hb), fun t => B0 t || bad (Ns ab t) P n) ::
      mkLZ P n L (fun t j => !(B0 t || Z0 t) && Ns ab t j)) + 1)) with
  | .inl l => exact l
  | .inr g =>
    exfalso
    refine sepLXR_b2L n r ab hb (fun t => B0 t || bad (Ns ab t) P n)
      (mkLZ P n L (fun t j => !(B0 t || Z0 t) && Ns ab t j)) T P ?_ g ?_
    · refine ⟨fun t _ e j j' hj hj' ⟨s, _, a, b⟩ ⟨s', _, a', b'⟩ => ?_, ?_⟩
      · have e2 := (or_ff _ _ e).2
        have m := sel_mem P n j hj
        have m' := sel_mem P n j' hj'
        rw [← b] at a
        rw [← b'] at a'
        exact sel_inj P n j j' hj hj' (bad_two _ P n _ _ e2 m.1 m'.1 (and_t _ _ (ns_of ab t _ a) m.2.1)
          (and_t _ _ (ns_of ab t _ a') m'.2.1))
      · refine rn_mono _ r _ _ _ (fun t j ⟨e, s, _, a, b⟩ hjj => ?_) (rn_mkLZ P n r L _ hZ)
        rw [← b] at a
        have m := sel_mem P n j hjj
        have g : Ns ab t (selF P n j) = true := ns_of ab t _ a
        show (!(B0 t || Z0 t) && Ns ab t (selF P n j)) = true
        rw [(or_ff _ _ e).1, g]
        cases ez : Z0 t with
        | false => rfl
        | true =>
          have := hz0 t (selF P n j) m.1 ez g
          rw [m.2.1] at this
          exact absurd this (fun q => Bool.noConfusion q)
    · intro x
      rw [lays_mkLZ]
      exact hc x

/-- **Failure count at any depth with thresholds, second count bit, linear.** -/
theorem failDT_b2L (n r lo0 hi0 : Nat) (ab hb : Nat → Nat → Nat) (L : List TLay) (T : Nat → Bool) (X : Nat → Bool)
    (hc : ∀ x, T (md 6 (gsum (up (tl L) (fun t => bv n ab hb t x)) r)) = b2v x n) :
    cX X n + 1 ≤ 500 * (FB r ((((cntS (fun j => X j && !(Et n r lo0 hi0 ab L j)) n),
        (fun t i => ab t (selF (fun j => X j && !(Et n r lo0 hi0 ab L j)) n i)), hb),
        fun t => B0 n hi0 ab t || bad (Ns ab t) (fun j => X j && !(Et n r lo0 hi0 ab L j)) n) ::
      mkLZ (fun j => X j && !(Et n r lo0 hi0 ab L j)) n (mkZ n r L (Q1 n (tc r L) lo0 hi0 ab))
        (Q1 n (tc r L) lo0 hi0 ab)) + 1) +
      cX (fun j => Et n r lo0 hi0 ab L j && X j) n := by
  rw [cX_split X (Et n r lo0 hi0 ab L) n]
  refine shift _ _ _ ?_
  have pf : ∀ j, Et n r lo0 hi0 ab L j = true → (X j && !(Et n r lo0 hi0 ab L j)) = false := by
    intro j e; rw [e]; cases X j <;> rfl
  refine failDZ_b2L n r ab hb (B0 n hi0 ab) (Z0 n (tc r L) lo0 hi0 ab) (mkZ n r L (Q1 n (tc r L) lo0 hi0 ab)) T _
    (fun t j _ hz hn => pf j ?_) (zok_mkZ _ n r L _ (fun j _ e => pf j ?_)) ?_
  · show (orR _ (tc r L) || _) = true
    rw [orR_intro _ (tc r L) t (band_lt _ _ _ _ _ t hz) (by rw [hz, hn]; rfl)]; rfl
  · show (orR _ (tc r L) || EZ n r L _ j) = true
    rw [e]; cases orR (fun t => Z0 n (tc r L) lo0 hi0 ab t && Ns ab t j) (tc r L) <;> rfl
  · intro x; rw [zl_mkZ]; exact hc x

end LibAccSepLB2L

#print axioms LibAccSepLB2L.cnt_sw
#print axioms LibAccSepLB2L.sepL_b2L
#print axioms LibAccSepLB2L.sepLX_b2L
#print axioms LibAccSepLB2L.sepLXR_b2L
#print axioms LibAccSepLB2L.failDZ_b2L
#print axioms LibAccSepLB2L.failDT_b2L
