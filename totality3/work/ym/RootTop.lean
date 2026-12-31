/-
  ym/RootTop — T45, CL1-b3 (Band0, region of BandP, step 47m-15ak): the form of the gauge transformations which are 0 at the root.
  The variables are numbered so that 0, …, r − 1 belong to the root and r, …, r + a − 1 to the other sites.
    split    the pivots of a form are those of its restriction to the functions which are 0 on the first r numbers, times those of a form on r numbers
    top      if the form is ≥ c |f|², then **c^r ∏ p(restriction) ≤ ∏ p(form)**
    site     for a symmetric matrix ℓ ≥ 0 on all sites and μ > 0: **μ^(2 r) ∏ p(S) ≤ (∏ p(ℓ + μ))²**, S the form of ym/RootLow with L the part of ℓ off the root and
             ro its rows at the root
  With ym/RootLow the gauge-fixed form is bounded from below by the scalar form with the mass μ.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.RootLow
import ym.NumSys

namespace RootTop

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open YMChain (Pos)
open PivAdd PivMove
open PivFun (tv tv_ext Is su sur fe ev_tv nr_tv)
open ModeSum (su_ext su_add su_mul su_nn su_zero)
open BoxPiv (pick pick_t pick_f su_spl)
open PivCat (sb_ad)
open GaugePiv (Lm)
open RootLow (cj Sg ip t2 o1)
open NumSys (bas bas_s kr)

/-! ## the restriction -/

theorem tv_z : ∀ (n : Nat) (f : Nat → Q), (∀ i, i < n → f i = ratR.zero) → tv n f = zc n
  | 0, _, _ => rfl
  | n + 1, f, h => by
    show (f n, tv n f) = (ratR.zero, zc n)
    rw [h n (Nat.lt_succ_self n), tv_z n f (fun i hi => h i (Nat.lt_succ_of_lt hi))]

section
variable (r : Nat)

/-- the outer part -/
def tp : (a : Nat) → PD (r + a) → PD a
  | 0, _ => ()
  | a + 1, D => ((D.1.1, tv a (fun i => fe (r + a) D.1.2 (r + i))), tp a D.2)

/-- the inner part -/
def lw : (a : Nat) → PD (r + a) → PD r
  | 0, D => D
  | a + 1, D => lw a D.2

theorem tp_ok : ∀ (a : Nat) (D : PD (r + a)), ok (r + a) D → ok a (tp r a D)
  | 0, _, _ => trivial
  | a + 1, D, h => ⟨h.1, tp_ok a D.2 h.2⟩

theorem lw_ok : ∀ (a : Nat) (D : PD (r + a)), ok (r + a) D → ok r (lw r a D)
  | 0, _, h => h
  | a + 1, D, h => lw_ok a D.2 h.2

theorem split : ∀ (a : Nat) (D : PD (r + a)), pd (r + a) D = ratR.mul (pd a (tp r a D)) (pd r (lw r a D))
  | 0, _ => (ratR.one_mul _).symm
  | a + 1, D => by
    show ratR.mul D.1.1 (pd (r + a) D.2) = ratR.mul (ratR.mul D.1.1 (pd a (tp r a D.2))) (pd r (lw r a D.2))
    rw [split a D.2]
    exact (ratR.mul_assoc _ _ _).symm

theorem ev_fe (n : Nat) (c : Vc n) (f : Nat → Q) : ev n c (tv n f) = su n (fun i => ratR.mul (fe n c i) (f i)) := by
  rw [← ev_tv, sur]

theorem tp_s (f : Nat → Q) (h : ∀ j, j < r → f j = ratR.zero) : ∀ (a : Nat) (D : PD (r + a)), S (r + a) D (tv (r + a) f) = S a (tp r a D) (tv a (fun i => f (r + i)))
  | 0, D => by
    show S r D (tv r f) = ratR.zero
    rw [tv_z r f h]
    exact s_zc r D
  | a + 1, D => by
    have e : ev (r + a) D.1.2 (tv (r + a) f) = ev a (tv a (fun i => fe (r + a) D.1.2 (r + i))) (tv a (fun i => f (r + i))) := by
      rw [ev_fe, ev_tv, su_spl, su_ext r (fun i => ratR.mul (fe (r + a) D.1.2 i) (f i)) (fun _ => ratR.zero) (fun i hi => by
        rw [h i hi]
        lib_ring), su_zero]
      generalize su a (fun i => ratR.mul (fe (r + a) D.1.2 (r + i)) (f (r + i))) = z
      lib_ring
    show ratR.add (ratR.mul D.1.1 (ratR.mul (ratR.add (f (r + a)) (ev (r + a) D.1.2 (tv (r + a) f))) (ratR.add (f (r + a)) (ev (r + a) D.1.2 (tv (r + a) f))))) (S (r + a) D.2 (tv (r + a) f)) =
      ratR.add (ratR.mul D.1.1 (ratR.mul (ratR.add (f (r + a)) (ev a (tv a (fun i => fe (r + a) D.1.2 (r + i))) (tv a (fun i => f (r + i))))) (ratR.add (f (r + a)) (ev a (tv a (fun i => fe (r + a) D.1.2 (r + i))) (tv a (fun i => f (r + i)))))))
        (S a (tp r a D.2) (tv a (fun i => f (r + i))))
    rw [e, tp_s f h a D.2]

/-- the least value for given values on the first r numbers -/
theorem lw_s (y : Nat → Q) : ∀ (a : Nat) (D : PD (r + a)), ∃ f : Nat → Q, (∀ j, j < r → f j = y j) ∧ S (r + a) D (tv (r + a) f) = S r (lw r a D) (tv r y)
  | 0, _ => ⟨y, fun _ _ => rfl, rfl⟩
  | a + 1, D => by
    obtain ⟨f, h1, h2⟩ := lw_s y a D.2
    have g1 : ∀ i, i < r + a → pick (f i) (ratR.neg (ev (r + a) D.1.2 (tv (r + a) f))) (Nat.decLt i (r + a)) = f i := fun i hi => pick_t _ _ hi _
    have g2 : pick (f (r + a)) (ratR.neg (ev (r + a) D.1.2 (tv (r + a) f))) (Nat.decLt (r + a) (r + a)) = ratR.neg (ev (r + a) D.1.2 (tv (r + a) f)) := pick_f _ _ (Nat.lt_irrefl _) _
    refine ⟨fun i => pick (f i) (ratR.neg (ev (r + a) D.1.2 (tv (r + a) f))) (Nat.decLt i (r + a)), fun j hj => (g1 j (Nat.lt_of_lt_of_le hj (Nat.le_add_right r a))).trans (h1 j hj), ?_⟩
    have t := tv_ext (r + a) (fun i => pick (f i) (ratR.neg (ev (r + a) D.1.2 (tv (r + a) f))) (Nat.decLt i (r + a))) f g1
    show ratR.add (ratR.mul D.1.1 (ratR.mul (ratR.add (pick (f (r + a)) (ratR.neg (ev (r + a) D.1.2 (tv (r + a) f))) (Nat.decLt (r + a) (r + a))) (ev (r + a) D.1.2 (tv (r + a) (fun i => pick (f i) (ratR.neg (ev (r + a) D.1.2 (tv (r + a) f))) (Nat.decLt i (r + a))))))
      (ratR.add (pick (f (r + a)) (ratR.neg (ev (r + a) D.1.2 (tv (r + a) f))) (Nat.decLt (r + a) (r + a))) (ev (r + a) D.1.2 (tv (r + a) (fun i => pick (f i) (ratR.neg (ev (r + a) D.1.2 (tv (r + a) f))) (Nat.decLt i (r + a)))))))) (S (r + a) D.2 (tv (r + a) (fun i => pick (f i) (ratR.neg (ev (r + a) D.1.2 (tv (r + a) f))) (Nat.decLt i (r + a))))) = S r (lw r a D.2) (tv r y)
    rw [t, g2, h2]
    generalize ev (r + a) D.1.2 (tv (r + a) f) = z
    lib_ring

theorem dg_pd (c : Q) : ∀ n, pd n (dg c n) = PivGau.pc c n
  | 0 => rfl
  | n + 1 => congrArg (ratR.mul c) (dg_pd c n)

/-- **the restriction to the functions which are 0 at the root** -/
theorem top (a : Nat) (D : PD (r + a)) (G : (Nat → Q) → Q) (hD : Is (r + a) D G) (c : Q) (hc : Pos ratR ratO c) (h : ∀ f, ratO.le (ratR.mul c (su (r + a) (fun i => ratR.mul (f i) (f i)))) (G f)) :
    ∃ D1 : PD a, Is a D1 (fun ψ => G (cj r (fun _ => ratR.zero) ψ)) ∧ ratO.le (ratR.mul (PivGau.pc c r) (pd a D1)) (pd (r + a) D) := by
  have c0 : ∀ j ψ, j < r → cj r (fun _ => ratR.zero) ψ j = ratR.zero := fun j ψ hj => pick_t _ _ hj _
  have c1 : ∀ (i : Nat) (ψ : Nat → Q), cj r (fun _ => ratR.zero) ψ (r + i) = ψ i := fun i ψ => (pick_f _ _ (Nat.not_lt_of_ge (Nat.le_add_right r i)) _).trans (congrArg ψ (sb_ad r i))
  refine ⟨tp r a D, ⟨tp_ok r a D hD.1, fun ψ => ?_⟩, ?_⟩
  · have e := tp_s r (cj r (fun _ => ratR.zero) ψ) (fun j hj => c0 j ψ hj) a D
    rw [hD.2, tv_ext a (fun i => cj r (fun _ => ratR.zero) ψ (r + i)) ψ (fun i _ => c1 i ψ)] at e
    exact e.symm
  · have m := mono r (dg c r) (lw r a D) (dg_ok c hc r) (lw_ok r a D hD.1) (fun x => by
      obtain ⟨f, f1, f2⟩ := lw_s r (fe r x) a D
      have k := h f
      have s : ratO.le ratR.zero (su a (fun i => ratR.mul (f (r + i)) (f (r + i)))) := su_nn a _ (fun _ _ => TwistGap.sq0 ratR ratO _)
      rw [← hD.2, f2, su_spl, su_ext r (fun i => ratR.mul (f i) (f i)) (fun i => ratR.mul (fe r x i) (fe r x i)) (fun i hi => by rw [f1 i hi]), ← nr_tv r (fe r x), sur] at k
      rw [dg_s]
      refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ k) (ratO.mul_nonneg _ _ hc.1 s)) ?_
      generalize su a (fun i => ratR.mul (f (r + i)) (f (r + i))) = z
      generalize nr r x = z'
      lib_ring)
    rw [dg_pd] at m
    rw [split]
    refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (pd_nn a (tp r a D) (tp_ok r a D hD.1)) (to_sub ratR ratO _ _ m)) ?_
    generalize pd a (tp r a D) = z
    lib_ring
end

/-! ## the sites -/

section
variable (r a : Nat) (l : Nat → Nat → Q) (ls : ∀ i j, i < r + a → j < r + a → l i j = l j i) (μ : Q)

/-- ℓ + μ -/
def lm (i j : Nat) : Q := ratR.add (l i j) (ratR.mul μ (bas i j))

theorem lm_e (f : Nat → Q) (i : Nat) (hi : i < r + a) : Lm (r + a) (lm l μ) f i = ratR.add (Lm (r + a) l f i) (ratR.mul μ (f i)) := by
  have k := kr i f (r + a) hi
  unfold Lm lm
  rw [← k, ← su_mul, ← su_add]
  refine su_ext (r + a) _ _ (fun j _ => ?_)
  rw [bas_s i j]
  lib_ring

/-- a sum against a function which is 0 at the root -/
theorem cz (c ψ : Nat → Q) : su (r + a) (fun j => ratR.mul (c j) (cj r (fun _ => ratR.zero) ψ j)) = su a (fun j => ratR.mul (c (r + j)) (ψ j)) := by
  rw [su_spl, su_ext r _ (fun _ => ratR.zero) (fun j hj => by
    have q : cj r (fun _ => ratR.zero) ψ j = ratR.zero := pick_t _ _ hj _
    rw [q]
    lib_ring), su_zero, su_ext a _ (fun j => ratR.mul (c (r + j)) (ψ j)) (fun j _ => by
    have q : cj r (fun _ => ratR.zero) ψ (r + j) = ψ j := (pick_f _ _ (Nat.not_lt_of_ge (Nat.le_add_right r j)) _).trans (congrArg ψ (sb_ad r j))
    rw [q])]
  generalize su a (fun j => ratR.mul (c (r + j)) (ψ j)) = z
  lib_ring

include ls in
/-- **the sites with the root** -/
theorem site (hμ : Pos ratR ratO μ) (l0 : ∀ f : Nat → Q, ratO.le ratR.zero (su (r + a) (fun i => ratR.mul (Lm (r + a) l f i) (f i)))) (DW : PD (r + a))
    (hW : Is (r + a) DW (fun f => ratR.add (su (r + a) (fun i => ratR.mul (Lm (r + a) l f i) (f i))) (ratR.mul μ (su (r + a) (fun i => ratR.mul (f i) (f i))))))
    (DS : PD a) (hS : Is a DS (Sg a r (fun i j => l (r + i) (r + j)) (fun q i => l q (r + i)) μ)) :
    ratO.le (ratR.mul (PivGau.pc (ratR.mul μ μ) r) (pd a DS)) (ratR.mul (pd (r + a) DW) (pd (r + a) DW)) := by
  have hW' : Is (r + a) DW (fun f => su (r + a) (fun i => ratR.mul (Lm (r + a) (lm l μ) f i) (f i))) := ⟨hW.1, fun f => (hW.2 f).trans (by
    show ratR.add (su (r + a) (fun i => ratR.mul (Lm (r + a) l f i) (f i))) (ratR.mul μ (su (r + a) (fun i => ratR.mul (f i) (f i)))) = su (r + a) (fun i => ratR.mul (Lm (r + a) (lm l μ) f i) (f i))
    rw [← su_mul, ← su_add]
    refine su_ext (r + a) _ _ (fun i hi => ?_)
    rw [lm_e r a l μ f i hi]
    lib_ring)⟩
  obtain ⟨E, hE, eE⟩ := GaugePiv.sqx (r + a) (lm l μ) (fun i j hi hj => by
    unfold lm
    rw [ls i j hi hj, bas_s i j]) DW hW'
  -- |(ℓ + μ) f|²
  have ex : ∀ f : Nat → Q, su (r + a) (fun i => ratR.mul (Lm (r + a) (lm l μ) f i) (Lm (r + a) (lm l μ) f i)) =
      ratR.add (su (r + a) (fun i => ratR.mul (Lm (r + a) l f i) (Lm (r + a) l f i))) (ratR.add (ratR.mul (ratR.mul t2 μ) (su (r + a) (fun i => ratR.mul (Lm (r + a) l f i) (f i))))
        (ratR.mul (ratR.mul μ μ) (su (r + a) (fun i => ratR.mul (f i) (f i))))) := fun f => by
    rw [← su_mul, ← su_mul, ← su_add, ← su_add]
    refine su_ext (r + a) _ _ (fun i hi => ?_)
    rw [lm_e r a l μ f i hi]
    unfold t2
    lib_ring
  have t0 : ratO.le ratR.zero t2 := nn_add ratR ratO _ _ o1 o1
  obtain ⟨D1, h1, e1⟩ := top r a E _ hE (ratR.mul μ μ) (HomPos.pos_mul _ _ hμ hμ) (fun f => by
    rw [ex f]
    have p1 := su_nn (r + a) (fun i => ratR.mul (Lm (r + a) l f i) (Lm (r + a) l f i)) (fun _ _ => TwistGap.sq0 ratR ratO _)
    have p2 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ t0 hμ.1) (l0 f)
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ p1 p2) ?_
    generalize su (r + a) (fun i => ratR.mul (Lm (r + a) l f i) (Lm (r + a) l f i)) = x1
    generalize su (r + a) (fun i => ratR.mul (Lm (r + a) l f i) (f i)) = x2
    generalize su (r + a) (fun i => ratR.mul (f i) (f i)) = x3
    lib_ring)
  rw [eE] at e1
  refine ratO.le_trans _ _ _ ?_ e1
  have m := mono a DS D1 hS.1 h1.1 (fun x => by
    rw [← sur a x, hS.2, h1.2]
    generalize fe a x = ψ
    show ratO.le (Sg a r (fun i j => l (r + i) (r + j)) (fun q i => l q (r + i)) μ ψ) (su (r + a) (fun i => ratR.mul (Lm (r + a) (lm l μ) (cj r (fun _ => ratR.zero) ψ) i) (Lm (r + a) (lm l μ) (cj r (fun _ => ratR.zero) ψ) i)))
    rw [ex]
    have z : ∀ i, Lm (r + a) l (cj r (fun _ => ratR.zero) ψ) i = su a (fun j => ratR.mul (l i (r + j)) (ψ j)) := fun i => cz r a (l i) ψ
    have p1 : su (r + a) (fun i => ratR.mul (Lm (r + a) l (cj r (fun _ => ratR.zero) ψ) i) (Lm (r + a) l (cj r (fun _ => ratR.zero) ψ) i)) =
        ratR.add (su a (fun i => ratR.mul (Lm a (fun i j => l (r + i) (r + j)) ψ i) (Lm a (fun i j => l (r + i) (r + j)) ψ i))) (su r (fun q => ratR.mul (su a (fun i => ratR.mul (l q (r + i)) (ψ i))) (su a (fun i => ratR.mul (l q (r + i)) (ψ i))))) := by
      rw [su_spl]
      refine congr (congrArg ratR.add (su_ext a _ _ (fun i _ => ?_))) (su_ext r _ _ (fun i _ => ?_))
      · show ratR.mul (Lm (r + a) l (cj r (fun _ => ratR.zero) ψ) (r + i)) (Lm (r + a) l (cj r (fun _ => ratR.zero) ψ) (r + i)) = _
        rw [z]
        rfl
      · show ratR.mul (Lm (r + a) l (cj r (fun _ => ratR.zero) ψ) i) (Lm (r + a) l (cj r (fun _ => ratR.zero) ψ) i) = _
        rw [z]
    have p2 : su (r + a) (fun i => ratR.mul (Lm (r + a) l (cj r (fun _ => ratR.zero) ψ) i) (cj r (fun _ => ratR.zero) ψ i)) = ip a (Lm a (fun i j => l (r + i) (r + j)) ψ) ψ := by
      rw [cz r a (Lm (r + a) l (cj r (fun _ => ratR.zero) ψ)) ψ]
      refine su_ext a _ _ (fun i _ => ?_)
      rw [z]
      rfl
    have n1 := l0 (cj r (fun _ => ratR.zero) ψ)
    have n2 := su_nn (r + a) (fun i => ratR.mul (cj r (fun _ => ratR.zero) ψ i) (cj r (fun _ => ratR.zero) ψ i)) (fun _ _ => TwistGap.sq0 ratR ratO _)
    rw [p2] at n1
    rw [p1, p2]
    unfold Sg
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ hμ.1 n1) (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ hμ.1 hμ.1) n2)) ?_
    generalize su (r + a) (fun i => ratR.mul (cj r (fun _ => ratR.zero) ψ i) (cj r (fun _ => ratR.zero) ψ i)) = x1
    generalize ip a (Lm a (fun i j => l (r + i) (r + j)) ψ) ψ = x2
    generalize su a (fun i => ratR.mul (Lm a (fun i j => l (r + i) (r + j)) ψ i) (Lm a (fun i j => l (r + i) (r + j)) ψ i)) = x3
    generalize su r (fun q => ratR.mul (su a (fun i => ratR.mul (l q (r + i)) (ψ i))) (su a (fun i => ratR.mul (l q (r + i)) (ψ i)))) = x4
    unfold t2
    lib_ring)
  have p : ratO.le ratR.zero (PivGau.pc (ratR.mul μ μ) r) := by
    rw [← dg_pd]
    exact pd_nn r _ (dg_ok _ (HomPos.pos_mul _ _ hμ hμ) r)
  refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ p (to_sub ratR ratO _ _ m)) ?_
  lib_ring
end

end RootTop
#print axioms RootTop.tv_z
#print axioms RootTop.tp_ok
#print axioms RootTop.lw_ok
#print axioms RootTop.split
#print axioms RootTop.ev_fe
#print axioms RootTop.tp_s
#print axioms RootTop.lw_s
#print axioms RootTop.dg_pd
#print axioms RootTop.top
#print axioms RootTop.lm_e
#print axioms RootTop.cz
#print axioms RootTop.site
