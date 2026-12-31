/-
  ym/GridCon — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, part 19): the two conditions of ym/BumpErr on the count of
  the grid points, for all points of the group.
    pp, t3, I_t3   the list of the grid points, and the sum over it as a threefold sum
    ha_01          the bump of the group is between 0 and 1 at unit quaternions
    Sm             the small set of ym/GridPt
    con            **if f ≥ 0 is at most ε outside the small set, then for every x
                     f(x) J(k x) ≤ n1 f(x) + e'  and  n0 f(x) ≤ f(x) J(k x) + e',
                   n0 = (1 − δ) Rf, p³ n1 = q³ (1 + 3 δ) Rf, with m ε ≤ e' and n0 ε ≤ e', where J ≤ m at all points**
  These are the fields cu and cl of ym/BumpErr.Be for one group variable.  The fields up and lo (the change of f under the bump) are not treated here.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.GridPt
import ym.BumpErr

namespace GridCon

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open SU2Char (cN)
open BlockSum GridCmp GridBump CayLink BumpIn GridCount GridBe GridCnt GridPt
open TwistGap (V3 H4 nr qn)
open RadMom (ab)
open YMChain (Pos)
open CubeMono (I)
open StepCost (S)
open GaussSum (sm)

/-! ## the list of the grid points -/

def pp {A : Type} (f : Nat → List A) : Nat → List A
  | 0 => []
  | n + 1 => pp f n ++ f n

theorem sm_ap {A : Type} (g : A → Q) (m : List A) : ∀ l : List A, sm ratR g (l ++ m) = ratR.add (sm ratR g l) (sm ratR g m)
  | [] => by
    show sm ratR g m = ratR.add ratR.zero (sm ratR g m)
    lib_ring
  | a :: l => by
    show ratR.add (g a) (sm ratR g (l ++ m)) = ratR.add (ratR.add (g a) (sm ratR g l)) (sm ratR g m)
    rw [sm_ap g m l]
    lib_ring

theorem sN_cg (f g : Nat → Q) (h : ∀ i, f i = g i) : ∀ n, sN ratR f n = sN ratR g n
  | 0 => rfl
  | n + 1 => by
    show ratR.add (sN ratR f n) (f n) = ratR.add (sN ratR g n) (g n)
    rw [sN_cg f g h n, h n]

theorem sm_pp {A : Type} (g : A → Q) (f : Nat → List A) : ∀ n, sm ratR g (pp f n) = sN ratR (fun i => sm ratR g (f i)) n
  | 0 => rfl
  | n + 1 => by
    show sm ratR g (pp f n ++ f n) = ratR.add (sN ratR (fun i => sm ratR g (f i)) n) (sm ratR g (f n))
    rw [sm_ap, sm_pp g f n]

def t3 (n : Nat) : List (Nat × Nat × Nat) := pp (fun a => pp (fun b => pp (fun c => [(a, b, c)]) n) n) n

theorem I_t3 (F : Nat → Nat → Nat → Q) (n : Nat) : I ratR (fun _ => ratR.one) (t3 n) (fun t => F t.1 t.2.1 t.2.2) = GridCmp.s3 ratR F n := by
  unfold CubeMono.I t3 GridCmp.s3
  rw [sm_pp]
  refine sN_cg _ _ (fun a => ?_) n
  rw [sm_pp]
  refine sN_cg _ _ (fun b => ?_) n
  rw [sm_pp]
  refine sN_cg _ _ (fun c => ?_) n
  show ratR.add (ratR.mul ratR.one (F a b c)) ratR.zero = F a b c
  lib_ring

/-! ## the bump of the group -/

theorem two_S (a b : H4 Q) (ua : qn ratR a = ratR.one) (ub : qn ratR b = ratR.one) (s : Q) (hs : ratR.mul s s = ratR.one) :
    ratO.le ratR.zero (ratR.add (ratR.add ratR.one ratR.one) (ratR.mul s (ratR.add (S ratR a b) (S ratR a b)))) := by
  obtain ⟨aw, ⟨ax, ay, az⟩⟩ := a
  obtain ⟨bw, ⟨bx, bz, bt⟩⟩ := b
  have u1 : ratR.add (ratR.mul aw aw) (nr ratR (⟨ax, ay, az⟩ : V3 Q)) = ratR.one := ua
  have u2 : ratR.add (ratR.mul bw bw) (nr ratR (⟨bx, bz, bt⟩ : V3 Q)) = ratR.one := ub
  rw [nr_e] at u1 u2
  have v1 : ratR.add (ratR.mul aw aw) (ratR.add (ratR.add (ratR.mul ax ax) (ratR.mul ay ay)) (ratR.mul az az)) = ratR.one := u1
  have v2 : ratR.add (ratR.mul bw bw) (ratR.add (ratR.add (ratR.mul bx bx) (ratR.mul bz bz)) (ratR.mul bt bt)) = ratR.one := u2
  rw [S_e]
  show ratO.le ratR.zero (ratR.add (ratR.add ratR.one ratR.one) (ratR.mul s (ratR.add
    (ratR.add (ratR.mul aw bw) (ratR.add (ratR.add (ratR.mul ax bx) (ratR.mul ay bz)) (ratR.mul az bt)))
    (ratR.add (ratR.mul aw bw) (ratR.add (ratR.add (ratR.mul ax bx) (ratR.mul ay bz)) (ratR.mul az bt))))))
  have q := fun x y => SphPos.sq0 (ratR.add x (ratR.mul s y))
  refine ratO.le_trans _ _ _ (nn_add ratR ratO _ _ (q aw bw) (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (q ax bx) (q ay bz)) (q az bt))) (R2aAbs.leq ratR ratO _ _ ?_)
  have e : ratR.add (ratR.add ratR.one ratR.one) (ratR.mul s (ratR.add
    (ratR.add (ratR.mul aw bw) (ratR.add (ratR.add (ratR.mul ax bx) (ratR.mul ay bz)) (ratR.mul az bt)))
    (ratR.add (ratR.mul aw bw) (ratR.add (ratR.add (ratR.mul ax bx) (ratR.mul ay bz)) (ratR.mul az bt))))) =
    ratR.add (ratR.add (ratR.add (ratR.mul aw aw) (ratR.add (ratR.add (ratR.mul ax ax) (ratR.mul ay ay)) (ratR.mul az az)))
      (ratR.mul (ratR.mul s s) (ratR.add (ratR.mul bw bw) (ratR.add (ratR.add (ratR.mul bx bx) (ratR.mul bz bz)) (ratR.mul bt bt))))) (ratR.mul s (ratR.add
    (ratR.add (ratR.mul aw bw) (ratR.add (ratR.add (ratR.mul ax bx) (ratR.mul ay bz)) (ratR.mul az bt)))
    (ratR.add (ratR.mul aw bw) (ratR.add (ratR.add (ratR.mul ax bx) (ratR.mul ay bz)) (ratR.mul az bt))))) := by
    rw [v1, v2, hs, ratR.one_mul]
  rw [e]
  lib_ring

theorem ha_01 (l : Q) (hl : ratR.add l l = ratR.one) (l0 : ratO.le ratR.zero l) (a b : H4 Q) (ua : qn ratR a = ratR.one) (ub : qn ratR b = ratR.one) :
    ratO.le ratR.zero (ha l a b) ∧ ratO.le (ha l a b) ratR.one := by
  have p := two_S a b ua ub ratR.one (ratR.one_mul _)
  have m := two_S a b ua ub (ratR.neg ratR.one) (by lib_ring)
  have l2 := ratO.mul_nonneg _ _ l0 l0
  have p' := ratO.mul_nonneg _ _ l2 p
  have m' := ratO.mul_nonneg _ _ l2 m
  unfold ha
  generalize S ratR a b = t at p' m' ⊢
  have e1 : ratR.mul (ratR.mul l l) (ratR.add (ratR.add ratR.one ratR.one) (ratR.mul ratR.one (ratR.add t t))) = ratR.mul (ratR.add l l) (ratR.mul l (ratR.add ratR.one t)) := by lib_ring
  have e2 : ratR.mul (ratR.mul l l) (ratR.add (ratR.add ratR.one ratR.one) (ratR.mul (ratR.neg ratR.one) (ratR.add t t))) = ratR.mul (ratR.add l l) (ratR.add (ratR.add l l) (ratR.neg (ratR.mul l (ratR.add ratR.one t)))) := by lib_ring
  rw [e1, hl, ratR.one_mul] at p'
  rw [e2, hl, ratR.one_mul] at m'
  exact ⟨p', of_cert ratR ratO _ _ _ m' (by lib_ring)⟩

theorem pw_1 (x : Q) (h : ratO.le ratR.zero x ∧ ratO.le x ratR.one) (M : Nat) : ratO.le ratR.zero (PolyCut.pw ratR x M) ∧ ratO.le (PolyCut.pw ratR x M) ratR.one := by
  have a := pw_m x ratR.one h.1 h.2 M
  have o : ∀ M, PolyCut.pw ratR ratR.one M = ratR.one := fun M => by
    induction M with
    | zero => rfl
    | succ M ih =>
      show ratR.mul ratR.one (PolyCut.pw ratR ratR.one M) = ratR.one
      rw [ih, ratR.one_mul]
  rw [o] at a
  exact ⟨a.2, a.1⟩

theorem gp_un (η h : Q) (a b c : Nat) : qn ratR (gp η h a b c) = ratR.one := cy_un ratR _ _ (LibRat.mul_invQ _ (sv_pos (gv η h a b c)).2)

/-- the number of the grid points near x is between 0 and N³ -/
theorem J_01 (η h l : Q) (hl : ratR.add l l = ratR.one) (l0 : ratO.le ratR.zero l) (x : H4 Q) (u : qn ratR x = ratR.one) (M N : Nat) :
    ratO.le ratR.zero (GridCmp.s3 ratR (fun b c d => PolyCut.pw ratR (ha l (gp η h b c d) x) M) N) ∧
      ratO.le (GridCmp.s3 ratR (fun b c d => PolyCut.pw ratR (ha l (gp η h b c d) x) M) N) (cu N ratR.one) := by
  have k := fun b c d => pw_1 _ (ha_01 l hl l0 (gp η h b c d) x (gp_un η h b c d) u) M
  constructor
  · exact sN_nn _ (fun b => sN_nn _ (fun c => sN_nn _ (fun d => (k b c d).1) N) N) N
  · have t := s3_ae (fun b c d => PolyCut.pw ratR (ha l (gp η h b c d) x) M) (fun _ _ _ => ratR.zero) ratR.one N
      (fun b c d _ _ _ => ratO.le_trans _ _ _ (k b c d).2 (R2aAbs.leq ratR ratO _ _ (by lib_ring)))
    have z : GridCmp.s3 ratR (fun _ _ _ => ratR.zero) N = ratR.zero := by
      have s0 : ∀ (f : Nat → Q), (∀ i, f i = ratR.zero) → ∀ n, sN ratR f n = ratR.zero := fun f hf n => by
        induction n with
        | zero => rfl
        | succ n ih =>
          show ratR.add (sN ratR f n) (f n) = ratR.zero
          rw [ih, hf n]
          lib_ring
      exact s0 _ (fun _ => s0 _ (fun _ => s0 _ (fun _ => rfl) N) N) N
    rw [z] at t
    exact ratO.le_trans _ _ _ t (R2aAbs.leq ratR ratO _ _ (by lib_ring))

/-! ## the conditions -/

/-- the small set -/
def Sm (η : Q) (x : H4 Q) : Prop := ratO.le ratR.zero (ratR.add ratR.one x.w) ∧ ∃ j, ratR.mul j (ratR.add ratR.one x.w) = ratR.one ∧
  ab ratR ratO (ratR.mul j x.v.x) (ratR.add η η) ∧ ab ratR ratO (ratR.mul j x.v.y) (ratR.add η η) ∧ ab ratR ratO (ratR.mul j x.v.z) (ratR.add η η)

/-- one point: the count is between n0 and n1, or f is small -/
theorem one (f s n0 n1 m ε e' : Q) (f0 : ratO.le ratR.zero f) (s0 : ratO.le ratR.zero s) (sm : ratO.le s m) (n1p : ratO.le ratR.zero n1) (n0p : ratO.le ratR.zero n0)
    (ep : ratO.le ratR.zero e') (h1 : ratO.le (ratR.mul m ε) e') (h2 : ratO.le (ratR.mul n0 ε) e')
    (h : (ratO.le n0 s ∧ ratO.le s n1) ∨ ratO.le f ε) :
    ratO.le (ratR.mul f s) (ratR.add (ratR.mul n1 f) (ratR.mul e' ratR.one)) ∧ ratO.le (ratR.mul n0 f) (ratR.add (ratR.mul f s) (ratR.mul e' ratR.one)) := by
  cases h with
  | inl k =>
    have a := ratO.mul_nonneg _ _ f0 (to_sub ratR ratO _ _ k.2)
    have b := ratO.mul_nonneg _ _ f0 (to_sub ratR ratO _ _ k.1)
    exact ⟨of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ a ep) (by lib_ring), of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ b ep) (by lib_ring)⟩
  | inr k =>
    have m0 := ratO.le_trans _ _ _ s0 sm
    have a1 := ratO.mul_nonneg _ _ f0 (to_sub ratR ratO _ _ sm)
    have a2 := ratO.mul_nonneg _ _ m0 (to_sub ratR ratO _ _ k)
    have a3 := ratO.mul_nonneg _ _ n1p f0
    have b1 := ratO.mul_nonneg _ _ n0p (to_sub ratR ratO _ _ k)
    have b2 := ratO.mul_nonneg _ _ f0 s0
    exact ⟨of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ a1 a2) (nn_add ratR ratO _ _ a3 (to_sub ratR ratO _ _ h1))) (by lib_ring),
      of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ b1 b2) (to_sub ratR ratO _ _ h2)) (by lib_ring)⟩

theorem cu_can (p : Nat) (hp : 1 ≤ p) (x y : Q) (h : ratO.le (cu p x) (cu p y)) : ratO.le x y := by
  have p0 : Pos ratR ratO (cN ratR p) := BallMass.pos_up _ _ LimLe.one_pos (by
    have t := cn_le hp
    rw [n1] at t
    exact t)
  have c := fun x y => B3Box.cancelN ratR ratO (cN ratR p) x y p0
  exact c _ _ (c _ _ (c _ _ h))

/-- **the two conditions on the count** -/
theorem con (M : Nat) (η δ μ l : Q) (p q : Nat) (e0 : Pos ratR ratO η) (d0 : Pos ratR ratO δ) (d1 : ratO.le δ ratR.one) (m0 : ratO.le ratR.zero μ)
    (m1 : ratO.le (ratR.mul μ (ratR.add ratR.one (rr η))) ratR.one) (em : ratR.mul μ (cN ratR q) = cN ratR p) (hp : 1 ≤ p) (hpq : p ≤ q)
    (hl : ratR.add l l = ratR.one) (l0 : ratO.le ratR.zero l)
    (h3 : ratO.le (ratR.add (ratR.add (ratR.mul (D8 η) (D8 η)) (ratR.mul (D8 η) (D8 η))) (ratR.mul (D8 η) (D8 η))) ratR.one) (hM : Gd η δ M) :
    ∃ s, Pos ratR ratO s ∧ ∀ (h : Q) (a N : Nat), ratO.le ratR.zero h → Ah η h a → ratO.le h η → a * 8 = q * N → ratO.le (ratR.mul (cN ratR p) h) s →
      ∀ (m : Q), (∀ x : H4 Q, qn ratR x = ratR.one → ratO.le (GridCmp.s3 ratR (fun b c d => PolyCut.pw ratR (ha l (gp η h b c d) x) (M + M)) (a * 8)) m) →
      ∀ (n1 ε e' : Q), cu p n1 = cu q (ratR.mul (ratR.add ratR.one (ratR.add δ (ratR.add δ δ))) (Rf η h a (M + M))) → ratO.le ratR.zero e' →
        ratO.le (ratR.mul m ε) e' → ratO.le (ratR.mul (ratR.mul (ratR.add ratR.one (ratR.neg δ)) (Rf η h a (M + M))) ε) e' →
      ∀ {A : Type} (u : A → H4 Q) (f : A → Q), (∀ x, qn ratR (u x) = ratR.one) → (∀ x, ratO.le ratR.zero (f x)) → (∀ x, Sm η (u x) ∨ ratO.le (f x) ε) → ∀ x,
        ratO.le (ratR.mul (f x) (I ratR (fun _ => ratR.one) (t3 (a * 8)) (fun t => PolyCut.pw ratR (ha l (gp η h t.1 t.2.1 t.2.2) (u x)) (M + M))))
          (ratR.add (ratR.mul n1 (f x)) (ratR.mul e' ratR.one)) ∧
        ratO.le (ratR.mul (ratR.mul (ratR.add ratR.one (ratR.neg δ)) (Rf η h a (M + M))) (f x))
          (ratR.add (ratR.mul (f x) (I ratR (fun _ => ratR.one) (t3 (a * 8)) (fun t => PolyCut.pw ratR (ha l (gp η h t.1 t.2.1 t.2.2) (u x)) (M + M)))) (ratR.mul e' ratR.one)) := by
  obtain ⟨s, s0, H⟩ := pt_cnt M η δ μ l p q e0 d0 m0 m1 em hp hpq hl l0 h3 hM
  refine ⟨s, s0, fun h a N h0 g hη eN hh m hJ n1 ε e' hn ep h1 h2 A u f un f0 hs x => ?_⟩
  rw [I_t3 (fun b c d => PolyCut.pw ratR (ha l (gp η h b c d) (u x)) (M + M)) (a * 8)]
  have j := J_01 η h l hl l0 (u x) (un x) (M + M) (a * 8)
  have R0 : ratO.le ratR.zero (Rf η h a (M + M)) := sN_nn _ (fun _ => sN_nn _ (fun _ => sN_nn _ (fun _ => pw_even _ M) _) _) _
  have dd := nn_add ratR ratO _ _ LimLe.one_pos.1 (nn_add ratR ratO _ _ d0.1 (nn_add ratR ratO _ _ d0.1 d0.1))
  have n1p : ratO.le ratR.zero n1 := cu_can p hp _ _ (by
    rw [hn]
    have c := cn_nn q
    have z : cu p ratR.zero = ratR.zero := by
      unfold cu
      lib_ring
    rw [z]
    exact ratO.mul_nonneg _ _ c (ratO.mul_nonneg _ _ c (ratO.mul_nonneg _ _ c (ratO.mul_nonneg _ _ dd R0))))
  refine one (f x) _ _ n1 _ ε e' (f0 x) j.1 (hJ (u x) (un x)) n1p (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ d1) R0) ep h1 h2 ?_
  cases hs x with
  | inr k => exact Or.inr k
  | inl k =>
    obtain ⟨w0, i, hi, k1, k2, k3⟩ := k
    have t := H h a N h0 g hη eN hh (u x) i (un x) w0 hi k1 k2 k3
    refine Or.inl ⟨t.1, cu_can p hp _ _ ?_⟩
    rw [hn]
    exact t.2

end GridCon
#print axioms GridCon.sm_ap
#print axioms GridCon.sN_cg
#print axioms GridCon.sm_pp
#print axioms GridCon.I_t3
#print axioms GridCon.two_S
#print axioms GridCon.ha_01
#print axioms GridCon.pw_1
#print axioms GridCon.gp_un
#print axioms GridCon.J_01
#print axioms GridCon.one
#print axioms GridCon.cu_can
#print axioms GridCon.con
