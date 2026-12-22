/-
  ym/LocVac — T45C-g5 step g5-9f: the infinite-volume gap inequality with the vacuum part in the form of the clause
  MassGapG of stmt/clay/YMClay.  In every periodic box the time translation and the reflection preserve the Wilson
  measure (ym/ZShift, ym/ThetaAgree), so ⟨S^a F⟩ = ⟨θ S^a F⟩ = ⟨F⟩ and the disconnected part of the correlation of
  S^a F with θ S^b F is ⟨F⟩² for all a and b.  Hence, with V(a, b) = ⟨S^a F · θ S^b F⟩ in infinite volume,
      ρ^t (V(a, a) − ⟨F⟩²) ≥ V(a, a + t) − ⟨F⟩²,        a ≥ 2, t ≥ 0,
  at strong coupling, for every finite family F = Σ c_i Π F_ij of local observables and every gauge group.
    lat_lo, lat_mir   the two invariances in a box
    Cvac, conv_vac    the correlation minus ⟨F⟩² and its convergence
    vac_inf           the inequality for one local observable
    cvac_smul         Cvac is quadratic in the observable
    gap_vac           **the gap at strong coupling in the form of MassGapG, for finite families**
  Lean 4 core only, no axioms.
-/
import ym.LocLin

namespace LocVac

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP LinkIntegral
  Indep WilsonMatch BoxLim BoxComp BoxConv ThetaShiftP LinkShift LinkMask LocBox LocFam LocInf LocAlg LocLin GapInf

theorem conv_ext (A B : Nat → RS) (S : RS) (K0 : Nat) (e : ∀ k, K0 ≤ k → ∀ N, A k N = B k N) (hA : Conv A S) : Conv B S := by
  intro ε hε
  obtain ⟨K, hK⟩ := hA ε hε
  refine ⟨K0 + K, fun k hk => ?_⟩
  obtain ⟨N0, h0⟩ := hK k (Nat.le_trans (Nat.le_add_left _ _) hk)
  refine ⟨N0, fun N hN => ?_⟩
  have t := h0 N hN
  rw [e k (Nat.le_trans (Nat.le_add_right _ _) hk) N] at t
  exact t

theorem linkP_low (N H m : Nat) (P : Lnk → Prop) (hP : ∀ l, P l → l.1 ≤ m) (v : Nat) (hv : LinkP N H P v) : LowV N H m v := by
  obtain ⟨t, c1, c2, c3, μ, r, hp, _, h1, h2, h3, hμ, hr, e⟩ := hv
  exact ⟨t, c1, c2, c3, μ, r, hP _ hp, h1, h2, h3, hμ, hr, e⟩

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
/-- ⟨S^a F⟩ = ⟨F⟩ in every box -/
theorem lat_lo (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (β : Q) (F0 : Nat → MP) (a K N : Nat) :
    latSeqG G h (K + 1) β (lo G F0 a (K + 1)) N = latSeqG G h (K + 1) β (lo G F0 0 (K + 1)) N := by
  show qdiv (ZNG G h (K + 1) β (sPow G.N K a (F0 (K + 1))) N) _ = qdiv (ZNG G h (K + 1) β (F0 (K + 1)) N) _
  rw [FamObs.zsPow G h hh hgrp hOX K β (F0 (K + 1)) N a]

include hh in
/-- ⟨θ S^a F⟩ = ⟨F⟩ in every box that contains the observable in its lower half -/
theorem lat_mir (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (hB : 0 < 2 * G.N * G.N) (β : Q)
    (w m : Nat) (Lk : List Lnk) (F0 : Nat → MP) (lc : Loc G h hh w m Lk F0) (a K N : Nat) (hw : w ≤ K + 1) (hma : m + a < K + 1) :
    latSeqG G h (K + 1) β (mir G F0 a (K + 1)) N = latSeqG G h (K + 1) β (lo G F0 0 (K + 1)) N := by
  rw [← lat_lo G h hh hgrp hOX β F0 a K N]
  have hK2 : K + 1 ≤ 2 * K + 2 := Nat.le.intro (show K + 1 + (K + 1) = 2 * K + 2 by lib_nat)
  have v1 := vars_sPow_P G.N K _ m lc.lb.tm a (F0 (K + 1)) (Nat.lt_of_lt_of_le hma hK2) (lc.vars K hw)
  have v2 : ThetaDep.VarsIn (LatVars.PL G.N (K + 1)) (sPow G.N K a (F0 (K + 1))) := fun t ht v hv => by
    refine FamObs.lowV_PL G.N K (m + a) hma v (linkP_low G.N (K + 1) (m + a) _ (fun l hl => ?_) v (v1 t ht v hv))
    obtain ⟨t0, hm0, e0⟩ := hl
    rw [e0]
    exact Nat.add_le_add_right (lc.lb.tm _ hm0) a
  show qdiv (ZNG G h (K + 1) β (subst (LatLim.sθL G.N (K + 1)) (sPow G.N K a (F0 (K + 1)))) N) _ =
    qdiv (ZNG G h (K + 1) β (sPow G.N K a (F0 (K + 1))) N) _
  have e : ZNG G h (K + 1) β (subst (LatLim.sθL G.N (K + 1)) (sPow G.N K a (F0 (K + 1)))) N =
      ZNG G h (K + 1) β (sPow G.N K a (F0 (K + 1))) N := ThetaAgree.zng_reflL G h hh hgrp hOX (K + 1) hB β _ v2 N
  rw [e]

/-- ⟨XY⟩ − ⟨F⟩² in infinite volume -/
def Cvac (β : Q) (h0 : Nat) (X Y F : Nat → MP) : RS := fun N =>
  ratR.add (Slim G h hh β h0 (fun H => mpMul (X H) (Y H)) N)
    (ratR.neg (ratR.mul (Slim G h hh β h0 F N) (Slim G h hh β h0 F N)))

include hh in
/-- **convergence of the connected correlation to the form with ⟨F⟩²** -/
theorem conv_vac (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (hN : 0 < G.N) (hB : 0 < 2 * G.N * G.N)
    (β : Q) (mf κf : Nat → Q) (ms κs u x y : Q) (sm : Sm β mf κf ms κs u x y)
    (w m : Nat) (Lk : List Lnk) (F0 : Nat → MP) (lc : Loc G h hh w m Lk F0)
    (n n' n0 h0 D : Nat) (h00 : 0 < h0) (S S' S0 : Nat → List (Site × (Dir × Dir))) (a b : Nat)
    (pc : Pc G h hh n h0 D S (lo G F0 a)) (pc' : Pc G h hh n' h0 D S' (mir G F0 b)) (pc0 : Pc G h hh n0 h0 D S0 (lo G F0 0)) :
    Conv (fun K => GapRnn.conn G h (K + 1) β (lo G F0 a (K + 1)) (mir G F0 b (K + 1)))
      (Cvac G h hh β h0 (lo G F0 a) (mir G F0 b) (lo G F0 0)) := by
  have f0 := conv_fam G h hh hN β mf κf ms κs u x y sm h0 D h00 _ _ (fam_pc G h hh n0 h0 D S0 (lo G F0 0) pc0)
  have f3 := conv_fam G h hh hN β mf κf ms κs u x y sm h0 D h00 _ _ (fam_pc2 G h hh n n' h0 D S S' (lo G F0 a) (mir G F0 b) pc pc')
  have c := conv_sub _ _ _ _ f3.1 (conv_mul _ _ _ _ f0.2 f0.2 f0.1 f0.1)
  refine conv_ext _ _ _ (w + (m + b)) (fun K hK N => ?_) c
  have hw : w ≤ K + 1 := Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) hK) (Nat.le_succ K)
  have hb : m + b < K + 1 := Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_left _ _) hK)
  show ratR.add (latSeqG G h (K + 1) β (mpMul (lo G F0 a (K + 1)) (mir G F0 b (K + 1))) N)
      (ratR.neg (ratR.mul (latSeqG G h (K + 1) β (lo G F0 0 (K + 1)) N) (latSeqG G h (K + 1) β (lo G F0 0 (K + 1)) N))) =
    ratR.add (latSeqG G h (K + 1) β (mpMul (lo G F0 a (K + 1)) (mir G F0 b (K + 1))) N)
      (ratR.neg (ratR.mul (latSeqG G h (K + 1) β (lo G F0 a (K + 1)) N) (latSeqG G h (K + 1) β (mir G F0 b (K + 1)) N)))
  rw [lat_lo G h hh hgrp hOX β F0 a K N, lat_mir G h hh hgrp hOX hB β w m Lk F0 lc b K N hw hb]

include hh in
/-- **the gap inequality with ⟨F⟩², for one local observable** -/
theorem vac_inf (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (hN : 0 < G.N) (hB : 0 < 2 * G.N * G.N)
    (β : Q) (mf κf : Nat → Q) (ms κs u x y : Q) (sm : Sm β mf κf ms κs u x y)
    (w m : Nat) (hw0 : 0 < w) (l0 : Lnk) (Lk0 : List Lnk) (F0 : Nat → MP) (lc : Loc G h hh w m (l0 :: Lk0) F0) (a0 st : Nat)
    (r : Q) (hr : ratO.le ratR.zero r) (hr1 : ratPos.nn (sub ratR ratR.one r)) (hur : ratO.le (pwR ratR u st) (ratR.mul r r)) :
    RNonneg (rSub (rScale r (Cvac G h hh β (w + m + (a0 + 2) + st + 2) (lo G F0 (a0 + 2)) (mir G F0 (a0 + 2)) (lo G F0 0)))
      (Cvac G h hh β (w + m + (a0 + 2) + st + 2) (lo G F0 (a0 + 2)) (mir G F0 (a0 + 2 + st)) (lo G F0 0))) := by
  obtain ⟨p0, p1, p2⟩ := pcs G h hh hgrp hOX hN w m hw0 l0 Lk0 F0 lc (a0 + 2) st (Nat.succ_pos _) _ rfl
  have hw : w ≤ w + m + (a0 + 2) + st + 2 := Nat.le.intro (show w + (m + (a0 + 2) + st + 2) = w + m + (a0 + 2) + st + 2 by lib_nat)
  have l1 : m + 0 + 1 ≤ w + m + (a0 + 2) + st + 2 :=
    Nat.le.intro (show m + 0 + 1 + (w + (a0 + 2) + st + 1) = w + m + (a0 + 2) + st + 2 by lib_nat)
  have pz := pc_lo G h hh w m (w + m + (a0 + 2) + st + 2) (w + m + (a0 + 2) + st + 2) 0 l0 Lk0 F0 hgrp hOX hN lc hw0 hw hw l1
    (Nat.le_of_lt l1)
  exact loc_lim G h hh hgrp hOX hN hB β mf κf ms κs u x y sm w m l0 Lk0 F0 lc a0 st r hr hr1 hur _ _
    (conv_vac G h hh hgrp hOX hN hB β mf κf ms κs u x y sm w m _ F0 lc _ _ _ _ _ (Nat.succ_pos _) _ _ _ _ _ p0 p1 pz)
    (conv_vac G h hh hgrp hOX hN hB β mf κf ms κs u x y sm w m _ F0 lc _ _ _ _ _ (Nat.succ_pos _) _ _ _ _ _ p0 p2 pz)

/-- **Cvac is quadratic in the observable** -/
theorem cvac_smul (β : Q) (h0 : Nat) (a : Q) (X Y F X' Y' F' : Nat → MP) (eX : ∀ H, PEq (X H) (mpMul (mpC a) (X' H)))
    (eY : ∀ H, PEq (Y H) (mpMul (mpC a) (Y' H))) (eF : ∀ H, PEq (F H) (mpMul (mpC a) (F' H))) (N : Nat) :
    Cvac G h hh β h0 X Y F N = ratR.mul (ratR.mul a a) (Cvac G h hh β h0 X' Y' F' N) := by
  have e2 : PEq (mpMul (X (h0 + N)) (Y (h0 + N))) (mpMul (mpC (ratR.mul a a)) (mpMul (X' (h0 + N)) (Y' (h0 + N)))) := fun ρ => by
    rw [evP_mul, eX, eY, evP_mul, evP_mul, evP_mul, evP_mul, evP_C, evP_C]
    show ratR.mul (ratR.mul a (evP ρ (X' (h0 + N)))) (ratR.mul a (evP ρ (Y' (h0 + N)))) =
      ratR.mul (ratR.mul a a) (ratR.mul (evP ρ (X' (h0 + N))) (evP ρ (Y' (h0 + N))))
    generalize evP ρ (X' (h0 + N)) = p
    generalize evP ρ (Y' (h0 + N)) = q
    lib_ring
  show ratR.add (Ew G h hh (h0 + N) β N (full (h0 + N)) (mpMul (X (h0 + N)) (Y (h0 + N))))
      (ratR.neg (ratR.mul (Ew G h hh (h0 + N) β N (full (h0 + N)) (F (h0 + N))) (Ew G h hh (h0 + N) β N (full (h0 + N)) (F (h0 + N))))) =
    ratR.mul (ratR.mul a a) (ratR.add (Ew G h hh (h0 + N) β N (full (h0 + N)) (mpMul (X' (h0 + N)) (Y' (h0 + N))))
      (ratR.neg (ratR.mul (Ew G h hh (h0 + N) β N (full (h0 + N)) (F' (h0 + N))) (Ew G h hh (h0 + N) β N (full (h0 + N)) (F' (h0 + N))))))
  rw [ew_smul G h hh _ β N _ _ _ _ e2, ew_smul G h hh _ β N _ _ _ _ (eF (h0 + N))]
  generalize Ew G h hh (h0 + N) β N (full (h0 + N)) (mpMul (X' (h0 + N)) (Y' (h0 + N))) = p
  generalize Ew G h hh (h0 + N) β N (full (h0 + N)) (F' (h0 + N)) = q
  lib_ring

end

/-- **the mass gap at strong coupling in infinite volume, in the form of the clause MassGapG, for every finite family of
    local observables and every gauge group** -/
theorem gap_vac (u ρ : Q) (hu : qpos u) (hu1 : ratO.le u ratR.one)
    (h98 : qpos (sub ratR ratR.one (ratR.mul u (natR ratR (4 * 24 + 2))))) (hρ0 : ratO.le ratR.zero ρ)
    (hρ1 : ratO.le ρ ratR.one) (huρ : ratO.le u (ratR.mul ρ ρ)) :
    ∃ β0, qpos β0 ∧ ∀ β, ratO.le ratR.zero β → ratO.le β β0 → ∀ (G : GG) (h : MP → Q) (hh : HaarOK G h),
      IsGroup G → (∀ f, f ∈ G.all → OnlyX G.N f) → 0 < G.N → 0 < 2 * G.N * G.N →
      ∀ fam : List (Q × List (Nat → MP)), (∀ t, t ∈ fam → ∀ F, F ∈ t.2 → IsLoc G h hh F) →
        ∃ w m : Nat, ∀ a0 st : Nat,
          let F : Nat → MP := fun H => famF H fam
          RNonneg (rSub (rScale (pwR ratR ρ st)
              (Cvac G h hh β (w + m + (a0 + 2) + st + 2) (lo G F (a0 + 2)) (mir G F (a0 + 2)) (lo G F 0)))
            (Cvac G h hh β (w + m + (a0 + 2) + st + 2) (lo G F (a0 + 2)) (mir G F (a0 + 2 + st)) (lo G F 0))) := by
  obtain ⟨β0, hβ0, H⟩ := StrongC.strong_ex u hu hu1 h98
  refine ⟨β0, hβ0, fun β hβ hββ G h hh hgrp hOX hN hB fam hfam => ?_⟩
  obtain ⟨mf, κf, ms, κs, x, y, sm⟩ := H β hβ hββ
  obtain ⟨a, w, m, l0, Lk0, ha, hw, lc⟩ := il_norm G h hh _ (il_fam G h hh fam hfam)
  refine ⟨w, m, fun a0 st => ?_⟩
  have g := vac_inf G h hh hgrp hOX hN hB β mf κf ms κs u x y sm w m hw l0 Lk0 _ lc a0 st (pwR ratR ρ st)
    (GapWilsonLim.pw_nnG ratR ratO one_nn ρ hρ0 st) (GapWilsonLim.pw_le1 ratR ratO one_nn ρ hρ0 hρ1 st)
    (FamLim.hur_pow u ρ (le0 hu.1) huρ st)
  refine rnn_unscale (ratR.mul a a) ⟨ratPos.nn_mul _ _ ha.1 ha.1, LibCRealOrd.mul_ne_zero' ratR ratPos ratOF ha.2 ha.2⟩ _ _
    (fun n => ?_) g
  have c1 := cvac_smul G h hh β (w + m + (a0 + 2) + st + 2) a _ _ _ _ _ _ (lo_smul G a (fun H => famF H fam) (a0 + 2))
    (mir_smul G a (fun H => famF H fam) (a0 + 2)) (lo_smul G a (fun H => famF H fam) 0) n
  have c2 := cvac_smul G h hh β (w + m + (a0 + 2) + st + 2) a _ _ _ _ _ _ (lo_smul G a (fun H => famF H fam) (a0 + 2))
    (mir_smul G a (fun H => famF H fam) (a0 + 2 + st)) (lo_smul G a (fun H => famF H fam) 0) n
  show ratR.add (ratR.mul (pwR ratR ρ st) (Cvac G h hh β (w + m + (a0 + 2) + st + 2)
      (lo G (fun H => mpMul (mpC a) (famF H fam)) (a0 + 2)) (mir G (fun H => mpMul (mpC a) (famF H fam)) (a0 + 2))
      (lo G (fun H => mpMul (mpC a) (famF H fam)) 0) n))
      (ratR.neg (Cvac G h hh β (w + m + (a0 + 2) + st + 2)
        (lo G (fun H => mpMul (mpC a) (famF H fam)) (a0 + 2)) (mir G (fun H => mpMul (mpC a) (famF H fam)) (a0 + 2 + st))
        (lo G (fun H => mpMul (mpC a) (famF H fam)) 0) n)) =
    ratR.mul (ratR.mul a a) (ratR.add (ratR.mul (pwR ratR ρ st) (Cvac G h hh β (w + m + (a0 + 2) + st + 2)
      (lo G (fun H => famF H fam) (a0 + 2)) (mir G (fun H => famF H fam) (a0 + 2)) (lo G (fun H => famF H fam) 0) n))
      (ratR.neg (Cvac G h hh β (w + m + (a0 + 2) + st + 2)
        (lo G (fun H => famF H fam) (a0 + 2)) (mir G (fun H => famF H fam) (a0 + 2 + st)) (lo G (fun H => famF H fam) 0) n)))
  rw [c1, c2]
  generalize Cvac G h hh β (w + m + (a0 + 2) + st + 2) (lo G (fun H => famF H fam) (a0 + 2)) (mir G (fun H => famF H fam) (a0 + 2))
    (lo G (fun H => famF H fam) 0) n = p
  generalize Cvac G h hh β (w + m + (a0 + 2) + st + 2) (lo G (fun H => famF H fam) (a0 + 2))
    (mir G (fun H => famF H fam) (a0 + 2 + st)) (lo G (fun H => famF H fam) 0) n = q
  generalize pwR ratR ρ st = r
  lib_ring

end LocVac

#print axioms LocVac.lat_lo
#print axioms LocVac.lat_mir
#print axioms LocVac.conv_vac
#print axioms LocVac.vac_inf
#print axioms LocVac.cvac_smul
#print axioms LocVac.gap_vac
