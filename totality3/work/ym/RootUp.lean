/-
  ym/RootUp — T45, CL1-b3 (Band0, region of BandP, step 47m-15at): the scalar form with a mass against the Laplacian off the root.
    top_up   if a form is ≤ c |y|² on the functions which live on the first r numbers, then ∏ p(form) ≤ c^r ∏ p(restriction to the functions which are 0 there)
    sq_up    if ψ_i² ≤ e F(ψ) for every i, then ∏ p(F + μ |ψ|²) ≤ (1 + μ e)^a ∏ p(F)
    dl_w     for the maps, the numbering and the tree of ym/TreeMass: **W ≤ (4 n + μ)^r (1 + μ a²)^a ∏ p(L)**, W = ∏ p(Δ + μ), L the Laplacian off the root
  With ym/GaugeUp and μ a³ ≤ 1 the gauge-fixed form is bounded from above by W².  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.TreeMass

namespace RootUp

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open YMChain (Pos)
open OrthSys OpHodge SiteForm LinkBox GaugeLow TreeMass
open PivAdd PivMove
open PivFun (tv Is su sur sf ff nr_tv)
open ModeSum (su_ext su_add su_mul su_nn su_zero)
open BoxPiv (su_le su_spl)
open GaugePiv (Lm)
open RootLow (cj o1)
open RootTop (tp lw tp_ok lw_ok tp_s split dg_pd cz)
open NumSys (Nm' bas bas_s kr)
open SU2Char (cN)

/-! ## the root -/

/-- the inner part is the least value -/
theorem lw_le (r : Nat) (y : Nat → Q) : ∀ (a : Nat) (D : PD (r + a)), ok (r + a) D → ratO.le (S r (lw r a D) (tv r y)) (S (r + a) D (tv (r + a) y))
  | 0, _, _ => ratO.le_refl _
  | a + 1, D, h => by
    refine ratO.le_trans _ _ _ (lw_le r y a D.2 h.2) (of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ h.1.1 (TwistGap.sq0 ratR ratO (ratR.add (y (r + a)) (ev (r + a) D.1.2 (tv (r + a) y))))) ?_)
    show ratR.add (ratR.add (ratR.mul D.1.1 (ratR.mul (ratR.add (y (r + a)) (ev (r + a) D.1.2 (tv (r + a) y))) (ratR.add (y (r + a)) (ev (r + a) D.1.2 (tv (r + a) y))))) (S (r + a) D.2 (tv (r + a) y))) (ratR.neg (S (r + a) D.2 (tv (r + a) y))) = _
    generalize S (r + a) D.2 (tv (r + a) y) = z
    lib_ring

/-- **the root from above** -/
theorem top_up (r a : Nat) (D : PD (r + a)) (G : (Nat → Q) → Q) (hD : Is (r + a) D G) (c : Q) (hc : Pos ratR ratO c) (h : ∀ y, ratO.le (G (cj r y (fun _ => ratR.zero))) (ratR.mul c (su r (fun i => ratR.mul (y i) (y i))))) :
    ∃ D1 : PD a, Is a D1 (fun ψ => G (cj r (fun _ => ratR.zero) ψ)) ∧ ratO.le (pd (r + a) D) (ratR.mul (PivGau.pc c r) (pd a D1)) := by
  refine ⟨tp r a D, ⟨tp_ok r a D hD.1, fun ψ => ?_⟩, ?_⟩
  · have e := tp_s r (cj r (fun _ => ratR.zero) ψ) (fun j hj => BoxPiv.pick_t _ _ hj _) a D
    rw [hD.2, PivFun.tv_ext a (fun i => cj r (fun _ => ratR.zero) ψ (r + i)) ψ (fun i _ => (BoxPiv.pick_f _ _ (Nat.not_lt_of_ge (Nat.le_add_right r i)) _).trans (congrArg ψ (PivCat.sb_ad r i)))] at e
    exact e.symm
  · have m := mono r (lw r a D) (dg c r) (lw_ok r a D hD.1) (dg_ok c hc r) (fun x => by
      have k := lw_le r (cj r (PivFun.fe r x) (fun _ => ratR.zero)) a D hD.1
      rw [PivFun.tv_ext r (cj r (PivFun.fe r x) (fun _ => ratR.zero)) (PivFun.fe r x) (fun i hi => BoxPiv.pick_t _ _ hi _), sur, hD.2] at k
      refine ratO.le_trans _ _ _ k (ratO.le_trans _ _ _ (h (PivFun.fe r x)) (R2aAbs.leq ratR ratO _ _ ?_))
      rw [dg_s, ← nr_tv, sur])
    rw [dg_pd] at m
    rw [split]
    refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (pd_nn a (tp r a D) (tp_ok r a D hD.1)) (to_sub ratR ratO _ _ m)) ?_
    generalize pd a (tp r a D) = z
    lib_ring

/-! ## the mass -/

/-- the squares of the values -/
def bl (μ e : Q) : Nat → List ((Nat → Q) × Q × Q)
  | 0 => []
  | q + 1 => (bas q, μ, e) :: bl μ e q

theorem bl_mem (μ e : Q) (P : (Nat → Q) × Q × Q → Prop) : ∀ m, (∀ q, q < m → P (bas q, μ, e)) → ∀ x, x ∈ bl μ e m → P x
  | 0, _, _, h => nomatch h
  | q + 1, k, x, h => by
    cases h with
    | head => exact k q (Nat.lt_succ_self q)
    | tail _ h' => exact bl_mem μ e P q (fun i hi => k i (Nat.lt_succ_of_lt hi)) x h'

theorem bas_su (n q : Nat) (hq : q < n) (f : Nat → Q) : su n (fun i => ratR.mul (bas q i) (f i)) = f q := by
  rw [← kr q f n hq]
  exact su_ext n _ _ (fun i _ => by rw [bas_s q i, ratR.mul_comm])

theorem bl_sf (μ e : Q) (n : Nat) (f : Nat → Q) : ∀ m, m ≤ n → sf n f (bl μ e m) = ratR.mul μ (su m (fun i => ratR.mul (f i) (f i)))
  | 0, _ => by
    show ratR.zero = ratR.mul μ ratR.zero
    lib_ring
  | q + 1, h => by
    show ratR.add (ratR.mul μ (ratR.mul (su n (fun i => ratR.mul (bas q i) (f i))) (su n (fun i => ratR.mul (bas q i) (f i))))) (sf n f (bl μ e q)) = ratR.mul μ (ratR.add (ratR.mul (f q) (f q)) (su q (fun i => ratR.mul (f i) (f i))))
    rw [bas_su n q h f, bl_sf μ e n f q (Nat.le_of_succ_le h)]
    generalize su q (fun i => ratR.mul (f i) (f i)) = z
    lib_ring

theorem bl_ff (μ e : Q) : ∀ m, ff (bl μ e m) = PivGau.pc (ratR.add ratR.one (ratR.mul μ e)) m
  | 0 => rfl
  | q + 1 => congrArg (ratR.mul (ratR.add ratR.one (ratR.mul μ e))) (bl_ff μ e q)

/-- **the mass from above** -/
theorem sq_up (a : Nat) (D E : PD a) (F FE : (Nat → Q) → Q) (hD : Is a D F) (hE : Is a E FE) (μ e : Q) (μ0 : ratO.le ratR.zero μ) (e0 : ratO.le ratR.zero e)
    (hF : ∀ ψ, FE ψ = ratR.add (F ψ) (ratR.mul μ (su a (fun i => ratR.mul (ψ i) (ψ i))))) (h : ∀ ψ i, i < a → ratO.le (ratR.mul (ψ i) (ψ i)) (ratR.mul e (F ψ))) :
    ratO.le (pd a E) (ratR.mul (PivGau.pc (ratR.add ratR.one (ratR.mul μ e)) a) (pd a D)) := by
  rw [← bl_ff]
  refine RootLow.many a D E F FE hD hE (bl μ e a) (bl_mem μ e _ a (fun q hq => ⟨μ0, e0, fun f => ?_⟩)) (fun f => ?_)
  · show ratO.le (ratR.mul (su a (fun i => ratR.mul (bas q i) (f i))) (su a (fun i => ratR.mul (bas q i) (f i)))) (ratR.mul e (F f))
    rw [bas_su a q hq f]
    exact h f q hq
  · rw [hF, bl_sf μ e a f a (Nat.le_refl a)]
    exact ratO.le_refl _

/-! ## the box -/

section
variable {X : Type} {s : (X → Q) → Q} (hs : Sm s) (U R : Nat → (X → Q) → X → Q) (o : ∀ i, Ob s s (U i) (R i) ratR.one) (n r a b : Nat)
  (κ : Nat → X) (κ' : X → Nat) (hN : Nm' s (r + a) κ κ') (σ t1 t2 : Nat → Nat) (hb : Nb n (r + a) (a + b) σ t1 t2)
  (p : Nat → Nat → Q) (hp : ∀ φ i, i < a → dd' U r κ κ' t1 t2 φ i = ratR.add (φ i) (su i (fun j => ratR.mul (p i j) (φ j))))
  (hq : ∀ i, i < a → (∀ φ : Nat → Q, su i (fun j => ratR.mul (p i j) (φ j)) = ratR.zero) ∨ ∃ q, q < i ∧ ∀ φ : Nat → Q, su i (fun j => ratR.mul (p i j) (φ j)) = ratR.neg (φ q))

/-- 4 n + μ -/
def Cr (n : Nat) (μ : Q) : Q := ratR.add (ratR.mul (cN ratR n) (ratR.mul OpHodge.t2 OpHodge.t2)) μ

theorem cr_pos (μ : Q) (hμ : Pos ratR ratO μ) : Pos ratR ratO (Cr n μ) := by
  have z := ratO.mul_nonneg _ _ (SU2CharExp.cN_nn ratR ratO o1 n) (ratO.mul_nonneg _ _ two_nn two_nn)
  refine PivAdd.pos_up _ _ hμ (of_cert ratR ratO _ _ _ z ?_)
  unfold Cr
  generalize ratR.mul (cN ratR n) (ratR.mul OpHodge.t2 OpHodge.t2) = w
  lib_ring

include hs o hN hb hp hq in
/-- **the scalar form with a mass from above** -/
theorem dl_w (μ : Q) (hμ : Pos ratR ratO μ) (DW : PD (r + a)) (hW : Is (r + a) DW (Ws U R n (r + a) κ κ' μ)) (DL : PD a)
    (hL : Is a DL (fun φ => su a (fun i => ratR.mul (Lm a (fun i j => Lp U R n κ κ' (r + i) (r + j)) φ i) (φ i)))) :
    ratO.le (pd (r + a) DW) (ratR.mul (PivGau.pc (Cr n μ) r) (ratR.mul (PivGau.pc (ratR.add ratR.one (ratR.mul μ (ratR.mul (cN ratR a) (cN ratR a)))) a) (pd a DL))) := by
  have ca := SU2CharExp.cN_nn ratR ratO o1 a
  obtain ⟨D1, h1, e1⟩ := top_up r a DW _ hW (Cr n μ) (cr_pos n μ hμ) (fun y => by
    have z : su (r + a) (fun i => ratR.mul (cj r y (fun _ => ratR.zero) i) (cj r y (fun _ => ratR.zero) i)) = su r (fun i => ratR.mul (y i) (y i)) := by
      rw [su_spl, su_ext a _ (fun _ => ratR.zero) (fun i _ => by
        have q : cj r y (fun _ => ratR.zero) (r + i) = ratR.zero := BoxPiv.pick_f _ _ (Nat.not_lt_of_ge (Nat.le_add_right r i)) _
        rw [q]
        lib_ring), su_zero, su_ext r _ (fun i => ratR.mul (y i) (y i)) (fun i hi => by
        have q : cj r y (fun _ => ratR.zero) i = y i := BoxPiv.pick_t _ _ hi _
        rw [q])]
      generalize su r (fun i => ratR.mul (y i) (y i)) = w
      lib_ring
    show ratO.le (ratR.add (su (r + a) (fun i => ratR.mul (Lm (r + a) (Lp U R n κ κ') (cj r y (fun _ => ratR.zero)) i) (cj r y (fun _ => ratR.zero) i))) (ratR.mul μ (su (r + a) (fun i => ratR.mul (cj r y (fun _ => ratR.zero) i) (cj r y (fun _ => ratR.zero) i))))) _
    rw [lp_e hs U R o n (r + a) κ κ' hN, z]
    have k : ratO.le (su n (fun i => nm (s := s) (df U i (fun x => cj r y (fun _ => ratR.zero) (κ' x))))) (ratR.mul (ratR.mul (cN ratR n) (ratR.mul OpHodge.t2 OpHodge.t2)) (nm (s := s) (fun x => cj r y (fun _ => ratR.zero) (κ' x)))) := by
      refine ratO.le_trans _ _ _ (su_le n _ _ (fun i _ => df_le hs U R o r a κ κ' hN i _)) (R2aAbs.leq ratR ratO _ _ ?_)
      rw [su_c]
      exact (ratR.mul_assoc _ _ _).symm
    have w : nm (s := s) (fun x => cj r y (fun _ => ratR.zero) (κ' x)) = su r (fun i => ratR.mul (y i) (y i)) := (s_n (r + a) κ κ' hN _ (fun i => ratR.mul (cj r y (fun _ => ratR.zero) i) (cj r y (fun _ => ratR.zero) i)) (fun i hi => by
      show ratR.mul (cj r y (fun _ => ratR.zero) (κ' (κ i))) (cj r y (fun _ => ratR.zero) (κ' (κ i))) = _
      rw [hN.2.2.1 i hi])).trans z
    rw [w] at k
    refine of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ k) ?_
    unfold Cr nm
    generalize su n (fun i => s (fun x => ratR.mul (df U i (fun x => cj r y (fun _ => ratR.zero) (κ' x)) x) (df U i (fun x => cj r y (fun _ => ratR.zero) (κ' x)) x))) = u1
    generalize su r (fun i => ratR.mul (y i) (y i)) = u2
    generalize ratR.mul (cN ratR n) (ratR.mul OpHodge.t2 OpHodge.t2) = u3
    lib_ring)
  have e2 := sq_up a DL D1 _ _ hL h1 μ (ratR.mul (cN ratR a) (cN ratR a)) hμ.1 (ratO.mul_nonneg _ _ ca ca) (fun ψ => by
    show ratR.add (su (r + a) (fun i => ratR.mul (Lm (r + a) (Lp U R n κ κ') (cj r (fun _ => ratR.zero) ψ) i) (cj r (fun _ => ratR.zero) ψ i))) (ratR.mul μ (su (r + a) (fun i => ratR.mul (cj r (fun _ => ratR.zero) ψ i) (cj r (fun _ => ratR.zero) ψ i)))) = _
    rw [cz r a (Lm (r + a) (Lp U R n κ κ') (cj r (fun _ => ratR.zero) ψ)) ψ, cz r a (cj r (fun _ => ratR.zero) ψ) ψ]
    refine congr (congrArg ratR.add (su_ext a _ _ (fun i _ => ?_))) (congrArg (ratR.mul μ) (su_ext a _ _ (fun i _ => ?_)))
    · have q : Lm (r + a) (Lp U R n κ κ') (cj r (fun _ => ratR.zero) ψ) (r + i) = su a (fun j => ratR.mul (Lp U R n κ κ' (r + i) (r + j)) (ψ j)) := cz r a (Lp U R n κ κ' (r + i)) ψ
      rw [q]
      rfl
    · have q : cj r (fun _ => ratR.zero) ψ (r + i) = ψ i := (BoxPiv.pick_f _ _ (Nat.not_lt_of_ge (Nat.le_add_right r i)) _).trans (congrArg ψ (PivCat.sb_ad r i))
      rw [q]) (fun ψ i hi => by
    have p1 := ModeSum.su_one a (fun i => ratR.mul (ψ i) (ψ i)) (fun _ _ => TwistGap.sq0 ratR ratO _) i hi
    have p2 := poin a p hq ψ (dd' U r κ κ' t1 t2 ψ) (hp ψ)
    have p3 := su_mono (fun l => ratR.mul (dd' U r κ κ' t1 t2 ψ l) (dd' U r κ κ' t1 t2 ψ l)) (fun _ => TwistGap.sq0 ratR ratO _) a (a + b) (Nat.le_add_right a b)
    show ratO.le _ (ratR.mul _ (su a (fun i => ratR.mul (Lm a (fun i j => Lp U R n κ κ' (r + i) (r + j)) ψ i) (ψ i))))
    rw [lp_l hs U R o n r a b κ κ' hN σ t1 t2 hb ψ]
    refine ratO.le_trans _ _ _ p1 (ratO.le_trans _ _ _ p2 ?_)
    refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ ca ca) (to_sub ratR ratO _ _ p3)) ?_
    generalize su (a + b) (fun l => ratR.mul (dd' U r κ κ' t1 t2 ψ l) (dd' U r κ κ' t1 t2 ψ l)) = u1
    generalize su a (fun l => ratR.mul (dd' U r κ κ' t1 t2 ψ l) (dd' U r κ κ' t1 t2 ψ l)) = u2
    generalize cN ratR a = u3
    lib_ring)
  refine ratO.le_trans _ _ _ e1 ?_
  refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (pc_nn _ (cr_pos n μ hμ) r) (to_sub ratR ratO _ _ e2)) ?_
  lib_ring
end

end RootUp
#print axioms RootUp.lw_le
#print axioms RootUp.top_up
#print axioms RootUp.bl_mem
#print axioms RootUp.bas_su
#print axioms RootUp.bl_sf
#print axioms RootUp.bl_ff
#print axioms RootUp.sq_up
#print axioms RootUp.cr_pos
#print axioms RootUp.dl_w
