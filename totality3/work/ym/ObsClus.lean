/-
  ym/ObsClus — T45C-g5 step g5-8 (clustering of families): the strong-coupling clustering bound of
  ym/GapWilsonLimG for two members of the time-indexed family of a local observable F₀ (ym/FamObs.O):
  O a = S^a F₀ below the reflection plane and O t = θ S^{a′} F₀ above it (a′ + t + 1 = 2K + 2).  F₀ is |F₀| ≤ 1 and
  lives on the links of a finite list Lk at times ≤ m (ym/LinkShift.LinkP); the two members are supported on the
  plaquette sets shSet a, mirSet a′ (ym/LinkMask), which lie in the time slabs [a, a + m + 1] and [a + D, a + D + m + 1]
  (lo′ = a + D, lo′ + m + a′ + 1 = 2H).  For 2R + 2 + m + 1 < D and D + m + 1 + 2R + 2 < 2H and every ε > 0:
      ∃ N0, ∀ j,  |2 (Z(O a O t) Z(1) − Z(O a) Z(O t))| ≤ (B*_n + ε) Z(1)²     (Z = Z_{N0+j}),
  with B*_n = 4 (κ²)^{s_n} (1 + y)^{s_n} u^R, s_n = (4n + 4n)·24, n = |Lk|: a constant independent of the box and of
  the pair.
    BstarL         the constant B*_n
    bs_mono        the factorwise comparison of the constants
    len_zadd, mask_len   the union mask of a nonempty plaquette set has length L
    far_disjM      plaquette sets at distance > 2R + 2 have disjoint masks
    inbox_plaq     the plaquette of a link of the box is in the box
    clus_O         the clustering bound above
  Lean 4 core only, no axioms.
-/
import ym.GapWilsonLimG
import ym.CertSubL
import ym.LinkMask
import ym.STouchS
import ym.PwExp
import ym.MemSite

namespace ObsClus

open YMChain hiding Site sites up planes tsh
open Closure Factor Degree LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
  HaarGenP GapWilson TorusFar TorusDeg SiteSum TorusSlab LinkShift LinkMask TorusSh

/-- the uniform clustering constant 4 (κ²)^{s_n} ((1 + y)^{s_n} u^R), s_n = (4n + 4n)·24 -/
def BstarL (n : Nat) (κs y u : Q) (Rr : Nat) : Q :=
  ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one))
    (LinkIntegral.pwR ratR (ratR.mul κs κs) ((4 * n + 4 * n) * 24)))
    (ratR.mul (LinkIntegral.pwR ratR (ratR.add ratR.one y) ((4 * n + 4 * n) * 24)) (LinkIntegral.pwR ratR u Rr))

/-- the factorwise comparison of the two constants (pure algebra) -/
theorem bs_mono (A A' B B' U zz ε : Q) (hA : ratO.le ratR.zero A) (hAA : ratO.le A A') (hB : ratO.le ratR.zero B)
    (hBB : ratO.le B B') (hU : ratO.le ratR.zero U) (hzz : ratO.le ratR.zero zz) :
    ratO.le ratR.zero
      (ratR.add (ratR.mul (ratR.add (ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) A')
          (ratR.mul B' U)) ε) zz)
        (ratR.neg (ratR.mul (ratR.add (ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) A)
          (ratR.mul B U)) ε) zz))) := by
  have h2 : ratO.le ratR.zero (ratR.add ratR.one ratR.one) := TMZ.nn_add ratR ratO _ _ one_nn one_nn
  have h4 := ratO.mul_nonneg _ _ h2 h2
  have hB' : ratO.le ratR.zero B' := ratO.le_trans _ _ _ hB hBB
  have d := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ h4 hU)
    (TMZ.nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ (TMZ.nn_sub_of_le ratR ratO _ _ hAA) hB')
      (ratO.mul_nonneg _ _ hA (TMZ.nn_sub_of_le ratR ratO _ _ hBB)))) hzz
  refine TMZ.nn_eq ratR ratO _ _ ?_ d
  lib_ring

theorem len_zadd : ∀ n m : List Nat, m.length ≤ n.length → (GKS.zadd n m).length = n.length
  | [], [], _ => rfl
  | [], _ :: _, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: _, [], _ => rfl
  | _ :: n, _ :: m, h => congrArg Nat.succ (len_zadd n m (Nat.le_of_succ_le_succ h))

theorem mask_le (H L : Nat) : ∀ S : List (Site × (Dir × Dir)), (maskOf H L S).length ≤ L
  | [] => Nat.zero_le L
  | b :: S => by
    show (GKS.zadd (vecT L (quadOf H b)) (maskOf H L S)).length ≤ L
    rw [len_zadd _ _ (by rw [vecT_len]; exact mask_le H L S), vecT_len]
    exact Nat.le_refl L

theorem mask_len (H L : Nat) (b : Site × (Dir × Dir)) (S : List (Site × (Dir × Dir))) :
    (maskOf H L (b :: S)).length = L := by
  show (GKS.zadd (vecT L (quadOf H b)) (maskOf H L S)).length = L
  rw [len_zadd _ _ (by rw [vecT_len]; exact mask_le H L S), vecT_len]

/-- **plaquette sets at distance > 2R + 2 have disjoint masks** -/
theorem far_disjM (H R : Nat) (S S' : List (Site × (Dir × Dir))) (hB : ∀ b, memL b S → InBoxB H b.1)
    (hB' : ∀ b, memL b S' → InBoxB H b.1)
    (hsep : ∀ b b', memL b S → memL b' S' → ¬ dT H (2 * R + 2) b.1 b'.1) :
    disjN (maskOf H (nLinks H) S) (maskOf H (nLinks H) S') := by
  refine disj_of_touch _ _ ?_
  cases e : touch (maskOf H (nLinks H) S) (maskOf H (nLinks H) S') with
  | false => rfl
  | true =>
    obtain ⟨b', hb', t1⟩ := touch_mask H (nLinks H) _ S' e
    rw [touch_comm] at t1
    obtain ⟨b, hb, t2⟩ := touch_mask H (nLinks H) _ S t1
    have d := touch_dT H (nLinks H) b' b (hB' b' hb') (hB b hb) t2
    exact absurd (dT_mono H 2 (2 * R + 2) _ _ (Nat.le_add_left 2 (2 * R)) (dT_symm H 2 _ _ d)) (hsep b b' hb hb')

/-- the plaquette of a link of the box is in the box -/
theorem inbox_plaq (H : Nat) (l : Lnk) (ht : l.1 < 2 * H) (h1 : l.2.1 < 2 * H) (h2 : l.2.2.1 < 2 * H)
    (h3 : l.2.2.2.1 < 2 * H) : InBoxB H (plaqOf H l).1 :=
  TorusSites.mem_sites H _ (MemSite.mem_site H l.1 l.2.1 l.2.2.1 l.2.2.2.1 ht h1 h2 h3)

/-- the mirror time of a link at a time 0 < x ≤ 2H − 1 is below 2H -/
theorem mirT_lt (H : Nat) (l : Lnk) (h0 : 0 < l.1) (h1 : l.1 + 1 ≤ 2 * H) : mirT H l < 2 * H := by
  unfold mirT
  cases Nat.beq l.2.2.2.2 0 with
  | true =>
    show 2 * H - 1 - l.1 < 2 * H
    rw [LibNatSub.sub_sub']
    exact LibNatSub.sub_lt_self' (Nat.lt_of_lt_of_le (Nat.succ_pos 0) (Nat.le_add_right 1 l.1)) (by rw [Nat.add_comm]; exact h1)
  | false =>
    show 2 * H - l.1 < 2 * H
    exact LibNatSub.sub_lt_self' h0 (Nat.le_trans (Nat.le_succ _) h1)

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
/-- **clustering of two members of the family of a local observable, with a uniform constant** -/
theorem clus_O (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (hN : 0 < G.N) (K : Nat)
    (hL : 0 < nLinks (K + 1)) (P : Nat) (hP : (WilsonMatch.plaqL (K + 1)).length = P + 1) (β : Q) (hβ : ratO.le ratR.zero β)
    (F0 : MP) (l0 : Lnk) (Lk0 : List Lnk) (m : Nat)
    (hT : ∀ l, memL l (l0 :: Lk0) → l.1 ≤ m)
    (hC : ∀ l, memL l (l0 :: Lk0) → l.2.1 < 2 * (K + 1) ∧ l.2.2.1 < 2 * (K + 1) ∧ l.2.2.2.1 < 2 * (K + 1))
    (hF0 : ThetaDep.VarsIn (LinkP G.N (K + 1) (shP (fun x => memL x (l0 :: Lk0)) 0)) F0)
    (hF0b : BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks (K + 1))) ratR.one F0)
    (a a' t D Rr : Nat) (ham : a + m < K + 1) (ha' : 0 < a') (ham' : a' + m < K + 1) (et : a' + t + 1 = 2 * K + 2)
    (elo : a + D + m + a' + 1 = 2 * (K + 1))
    (hD1 : 2 * Rr + 2 + (m + 1) < D) (hD2 : D + (m + 1) + (2 * Rr + 2) < 2 * (K + 1))
    (mf κf : Nat → Q) (u x y ms κs : Q)
    (hmε : ∀ N, ratR.add (mf N) (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1)) = ratR.one)
    (hm1 : ∀ N, ratO.le (mf N) ratR.one) (hκ1 : ∀ N, ratO.le ratR.one (κf N)) (hκm : ∀ N, ratR.mul (κf N) (mf N) = ratR.one)
    (hms : ratO.le ratR.zero ms) (hms0 : ms ≠ ratR.zero) (hmsN : ∀ N, ratO.le ms (mf N)) (hκs : ∀ N, ratO.le (κf N) κs)
    (hu0 : ratO.le ratR.zero u) (hu1 : ratO.le u ratR.one) (hx : ratO.le ratR.zero x) (hy : ratO.le ratR.zero y)
    (hsmall : ∀ N, ratO.le (ratR.mul (ratR.add (ratR.add (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1))
        (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1))) (ratR.mul (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1))
        (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1)))) (LinkIntegral.pwR ratR (ratR.mul (κf N) (κf N)) (4 * 24 + 1))) (ratR.mul u x))
    (hxy : ratO.le (ratR.mul x (LinkIntegral.pwR ratR (ratR.add ratR.one y) (4 * 24))) y)
    (ε : Q) (hε : ratO.le ratR.zero ε) (hε0 : ε ≠ ratR.zero) :
    ∃ N0, ∀ j, TMZ.AbsLe ratR ratO
      (ratR.mul (ratR.add (BstarL (l0 :: Lk0).length κs y u Rr) ε)
        (ratR.mul (ZNG G h (K + 1) β (mpC ratR.one) (N0 + j)) (ZNG G h (K + 1) β (mpC ratR.one) (N0 + j))))
      (ratR.add
        (ratR.add (ratR.mul (ZNG G h (K + 1) β (mpMul (FamObs.O G.N K F0 a) (FamObs.O G.N K F0 t)) (N0 + j))
            (ZNG G h (K + 1) β (mpC ratR.one) (N0 + j)))
          (ratR.neg (ratR.mul (ZNG G h (K + 1) β (FamObs.O G.N K F0 a) (N0 + j))
            (ZNG G h (K + 1) β (FamObs.O G.N K F0 t) (N0 + j)))))
        (ratR.add (ratR.mul (ZNG G h (K + 1) β (mpMul (FamObs.O G.N K F0 a) (FamObs.O G.N K F0 t)) (N0 + j))
            (ZNG G h (K + 1) β (mpC ratR.one) (N0 + j)))
          (ratR.neg (ratR.mul (ZNG G h (K + 1) β (FamObs.O G.N K F0 a) (N0 + j))
            (ZNG G h (K + 1) β (FamObs.O G.N K F0 t) (N0 + j)))))) := by
  -- the times
  have hK1 : K + 1 ≤ 2 * K + 2 := Nat.le.intro (show K + 1 + (K + 1) = 2 * K + 2 by lib_nat)
  have haK : a < K + 1 := Nat.lt_of_le_of_lt (Nat.le_add_right a m) ham
  have ha'K : a' < K + 1 := Nat.lt_of_le_of_lt (Nat.le_add_right a' m) ham'
  have hma : m + a < 2 * K + 2 := Nat.lt_of_lt_of_le (by rw [Nat.add_comm]; exact ham) hK1
  have hma' : m + a' < 2 * K + 2 := Nat.lt_of_lt_of_le (by rw [Nat.add_comm]; exact ham') hK1
  -- the supports
  have vA : ThetaDep.VarsIn (LinkP G.N (K + 1) (shP (fun x => memL x (l0 :: Lk0)) a)) (FamObs.O G.N K F0 a) := by
    rw [FamObs.O_lo G.N K F0 a haK]
    exact vars_sPow_P G.N K _ m hT a F0 hma hF0
  have vB0 := vars_sPow_P G.N K _ m hT a' F0 hma' hF0
  have hpos : ∀ l, shP (fun x => memL x (l0 :: Lk0)) a' l → 0 < l.1 ∧ l.1 < K + 1 := by
    intro l hl
    obtain ⟨t0, hm0, e0⟩ := hl
    have h0 : t0 ≤ m := hT _ hm0
    have e1 : l.1 = t0 + a' := e0
    rw [e1]
    refine ⟨Nat.lt_of_lt_of_le ha' (Nat.le_add_left a' t0), Nat.lt_of_le_of_lt ?_ ham'⟩
    rw [Nat.add_comm t0 a']
    exact Nat.add_le_add_left h0 a'
  have vB : ThetaDep.VarsIn (LinkP G.N (K + 1) (mirP (K + 1) (shP (fun x => memL x (l0 :: Lk0)) a')))
      (FamObs.O G.N K F0 t) := by
    rw [FamObs.O_hi G.N K F0 a' t ha'K et]
    exact ThetaDep.vars_subst _ _ _ (fun tt htt v hv => vars_θ_P G.N (K + 1) _ hpos v (vB0 tt htt v hv))
  -- the plaquette sets
  have hUp := link_dep G.N (K + 1) _ (shSet (K + 1) a (l0 :: Lk0)) (shSet_cov (K + 1) a (l0 :: Lk0)) _ vA
  have hUq := link_dep G.N (K + 1) _ (mirSet (K + 1) a' (l0 :: Lk0)) (mirSet_cov (K + 1) a' (l0 :: Lk0)) _ vB
  have hS : ∀ b, memL b (shSet (K + 1) a (l0 :: Lk0)) → SlabSepW.AtTimeW (K + 1) a (m + 1) b := fun b hb => by
    obtain ⟨i, hi, hat⟩ := shSet_time (K + 1) a m (l0 :: Lk0) hT b hb
    exact ⟨i, Nat.le_succ_of_le hi, hat⟩
  have hS' : ∀ b, memL b (mirSet (K + 1) a' (l0 :: Lk0)) → SlabSepW.AtTimeW (K + 1) (a + D) (m + 1) b :=
    mirSet_time (K + 1) a' m (a + D) (l0 :: Lk0) hT elo
  have hB : ∀ b, memL b (shSet (K + 1) a (l0 :: Lk0)) → InBoxB (K + 1) b.1 := fun b hb => by
    obtain ⟨l, hl, e⟩ := memL_map_inv _ (l0 :: Lk0) b hb
    rw [e]
    have hc := hC l hl
    refine inbox_plaq (K + 1) (l.1 + a, l.2) ?_ hc.1 hc.2.1 hc.2.2
    show l.1 + a < 2 * (K + 1)
    have k1 : l.1 + a ≤ m + a := Nat.add_le_add_right (hT l hl) a
    exact Nat.lt_of_le_of_lt k1 hma
  have hB' : ∀ b, memL b (mirSet (K + 1) a' (l0 :: Lk0)) → InBoxB (K + 1) b.1 := fun b hb => by
    obtain ⟨l, hl, e⟩ := memL_map_inv _ (l0 :: Lk0) b hb
    rw [e]
    have hc := hC l hl
    refine inbox_plaq (K + 1) (mirT (K + 1) (l.1 + a', l.2), l.2) ?_ hc.1 hc.2.1 hc.2.2
    show mirT (K + 1) (l.1 + a', l.2) < 2 * (K + 1)
    have k1 : l.1 + a' ≤ m + a' := Nat.add_le_add_right (hT l hl) a'
    exact mirT_lt (K + 1) (l.1 + a', l.2) (Nat.lt_of_lt_of_le ha' (Nat.le_add_left a' l.1))
      (Nat.le_trans (Nat.succ_le_succ k1) hma')
  have hsep := SlabSepW.slab_sepW (K + 1) a D Rr (m + 1) _ _ hS hS' hD1 hD2
  have hfar := SlabSepW.slab_farW (K + 1) a D Rr (m + 1) (site (K + 1) 0 0 0 0, (Dir.d0, Dir.d1)) _ _ hB hB' hS hS'
    hD1 hD2
  have hpq := far_disjM (K + 1) Rr _ _ hB hB' hsep
  have g := GapWilsonLimG.gap_wilson_limG G h hh hN (K + 1) hL P hP β hβ
    (maskOf (K + 1) (nLinks (K + 1)) (shSet (K + 1) a (l0 :: Lk0)))
    (maskOf (K + 1) (nLinks (K + 1)) (mirSet (K + 1) a' (l0 :: Lk0)))
    (mask_len _ _ _ _) (mask_len _ _ _ _) hpq
    (FamObs.O G.N K F0 a) (FamObs.O G.N K F0 t)
    (CertSubL.bd_O G h hh hgrp hOX hN K F0 hF0b a) (CertSubL.bd_O G h hh hgrp hOX hN K F0 hF0b t) hUp hUq
    mf κf u x y ms κs Rr hmε hm1 hκ1 hκm hms hms0 hmsN hκs hu0 hu1 hx hy hsmall hxy hfar ε hε hε0
  obtain ⟨N0, hN0⟩ := g
  have hs := STouchS.s_boundS (K + 1) (shSet (K + 1) a (l0 :: Lk0)) (mirSet (K + 1) a' (l0 :: Lk0))
  rw [shSet_len, mirSet_len] at hs
  have hκ : ratO.le ratR.one κs := ratO.le_trans _ _ _ (hκ1 0) (hκs 0)
  have hκ0 : ratO.le ratR.zero κs := ratO.le_trans _ _ _ one_nn hκ
  have hκ2 : ratO.le ratR.one (ratR.mul κs κs) :=
    RatioGap.le_of_sub ratR ratO _ _ (TMZ.nn_eq ratR ratO _ _ (by lib_ring)
      (TMZ.nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ (TMZ.nn_sub_of_le ratR ratO _ _ hκ) hκ0)
        (TMZ.nn_sub_of_le ratR ratO _ _ hκ)))
  have hy1 : ratO.le ratR.one (ratR.add ratR.one y) :=
    RatioGap.le_of_sub ratR ratO _ _ (TMZ.nn_eq ratR ratO _ _ (by lib_ring) hy)
  refine ⟨N0, fun j => TMZ.abs_mono ratR ratO _ _ _ (hN0 j) ?_⟩
  unfold BstarL
  generalize cnt ((PV (K + 1)).map (fun r => touch r (GKS.zadd
    (maskOf (K + 1) (nLinks (K + 1)) (shSet (K + 1) a (l0 :: Lk0)))
    (maskOf (K + 1) (nLinks (K + 1)) (mirSet (K + 1) a' (l0 :: Lk0)))))) = s at hs ⊢
  exact bs_mono _ _ _ _ _ _ ε
    (GapWilsonLim.pw_nnG ratR ratO one_nn _ (ratO.le_trans _ _ _ one_nn hκ2) s)
    (PwExp.pw_exp_mono ratR ratO one_nn _ hκ2 s _ hs)
    (GapWilsonLim.pw_nnG ratR ratO one_nn _ (ratO.le_trans _ _ _ one_nn hy1) s)
    (PwExp.pw_exp_mono ratR ratO one_nn _ hy1 s _ hs)
    (GapWilsonLim.pw_nnG ratR ratO one_nn u hu0 Rr)
    (HaarGenS.sq_nn _)

end

end ObsClus

#print axioms ObsClus.bs_mono
#print axioms ObsClus.len_zadd
#print axioms ObsClus.mask_len
#print axioms ObsClus.far_disjM
#print axioms ObsClus.mirT_lt
#print axioms ObsClus.clus_O
