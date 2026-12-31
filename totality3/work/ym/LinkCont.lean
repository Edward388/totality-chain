/-
  ym/LinkCont — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, part 32): functions of n links which change little when
  one link is moved a little, uniformly in a parameter.
    Uc F       the family F i is bounded, and for every ε > 0 there is t < 1 such that no F i changes by more than ε under ym/GridUn.Dn t
    uc_i, uc_ad, uc_ng, uc_mu, uc_sm, uc_pw   constants, sums, products, finite sums and powers
    uc_vl      **the coordinates of the links**
    uh_qm, uh_qc   products and conjugates of quaternions
  So every polynomial in the coordinates of the links is in the class.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.GridUn

namespace LinkCont

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open YMChain (Pos)
open RadMom (ab ab_add ab_mul ab_le ab_nn ab_zero)
open TwistGap (H4 V3 qm qc qn dot nr cr ad ng sc)
open StepCost (S)
open SliceGp (Un Cf vl vl_un)
open GaussSum (sm)
open GridUn
open LinkIntegral (pwR)

theorem dn_mo (t t' : Q) (h : ratO.le t t') : ∀ n (x y : Cf ratR n), Dn t' n x y → Dn t n x y
  | 0, _, _, k => k
  | n + 1, x, y, k => k.elim (fun a => Or.inl ⟨a.1, ratO.le_trans _ _ _ h a.2⟩) (fun a => Or.inr ⟨a.1, dn_mo t t' h n x.2 y.2 a.2⟩)

variable {ι : Type} {n : Nat}

/-- the change is at most ε for some t < 1 -/
def Um (F : ι → Cf ratR n → Q) (ε : Q) : Prop :=
  ∃ t, ratO.le ratR.zero t ∧ Pos ratR ratO (ratR.add ratR.one (ratR.neg t)) ∧ ∀ i x y, Dn t n x y → ab ratR ratO (ratR.add (F i y) (ratR.neg (F i x))) ε

structure Uc (F : ι → Cf ratR n → Q) : Prop where
  bd : ∃ B, ratO.le ratR.zero B ∧ ∀ i x, ab ratR ratO (F i x) B
  mo : ∀ ε, Pos ratR ratO ε → Um F ε

theorem two (F G : ι → Cf ratR n → Q) (ε ε' : Q) (a : Um F ε) (b : Um G ε') :
    ∃ t, ratO.le ratR.zero t ∧ Pos ratR ratO (ratR.add ratR.one (ratR.neg t)) ∧ ∀ i x y, Dn t n x y →
      ab ratR ratO (ratR.add (F i y) (ratR.neg (F i x))) ε ∧ ab ratR ratO (ratR.add (G i y) (ratR.neg (G i x))) ε' := by
  obtain ⟨t, t0, t1, ha⟩ := a
  obtain ⟨s, s0, s1, hb⟩ := b
  cases ratO.le_total t s with
  | inl h => exact ⟨s, s0, s1, fun i x y d => ⟨ha i x y (dn_mo t s h n x y d), hb i x y d⟩⟩
  | inr h => exact ⟨t, t0, t1, fun i x y d => ⟨ha i x y d, hb i x y (dn_mo s t h n x y d)⟩⟩

/-- a part of ε -/
theorem prt (D ε : Q) (hD : Pos ratR ratO D) (e0 : Pos ratR ratO ε) : ∃ e, Pos ratR ratO e ∧ ratR.mul D e = ε := by
  have i := LibRat.mul_invQ _ hD.2
  have i' : ratR.mul D (invQ D) = ratR.one := i
  refine ⟨ratR.mul (invQ D) ε, B2Box.pos_mul ratR ratO _ _ (SphPos.inv_pos _ hD) e0, ?_⟩
  rw [← ratR.mul_assoc, i', ratR.one_mul]

theorem uc_cg (F G : ι → Cf ratR n → Q) (h : ∀ i x, G i x = F i x) (a : Uc F) : Uc G := by
  obtain ⟨⟨B, B0, hB⟩, m⟩ := a
  refine ⟨⟨B, B0, fun i x => by
    rw [h]
    exact hB i x⟩, fun ε e0 => ?_⟩
  obtain ⟨t, t0, t1, k⟩ := m ε e0
  exact ⟨t, t0, t1, fun i x y d => by
    rw [h, h]
    exact k i x y d⟩

/-- the parameter only -/
theorem uc_i (c : ι → Q) (B : Q) (B0 : ratO.le ratR.zero B) (h : ∀ i, ab ratR ratO (c i) B) : Uc (n := n) (fun i _ => c i) :=
  ⟨⟨B, B0, fun i _ => h i⟩, fun ε e0 => ⟨ratR.zero, ratO.le_refl _, by
    have e : ratR.add ratR.one (ratR.neg ratR.zero) = ratR.one := by lib_ring
    rw [e]
    exact LimLe.one_pos, fun i x y _ => by
    have e : ratR.add (c i) (ratR.neg (c i)) = ratR.zero := by lib_ring
    show ab ratR ratO (ratR.add (c i) (ratR.neg (c i))) ε
    rw [e]
    exact ab_zero ratR ratO ε e0.1⟩⟩

theorem uc_c (c : Q) : Uc (ι := ι) (n := n) (fun _ _ => c) := by
  cases ratO.le_total ratR.zero c with
  | inl h => exact uc_i (fun _ => c) c h (fun _ => ⟨ratO.le_refl _, of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ h h) (by lib_ring)⟩)
  | inr h =>
    have h' : ratO.le ratR.zero (ratR.neg c) := of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ h) (by lib_ring)
    exact uc_i (fun _ => c) (ratR.neg c) h' (fun _ => ⟨of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ h' h') (by lib_ring), ratO.le_refl _⟩)

theorem uc_ad (F G : ι → Cf ratR n → Q) (a : Uc F) (b : Uc G) : Uc (fun i x => ratR.add (F i x) (G i x)) := by
  obtain ⟨B, B0, hB⟩ := a.bd
  obtain ⟨C, C0, hC⟩ := b.bd
  refine ⟨⟨ratR.add B C, nn_add ratR ratO _ _ B0 C0, fun i x => ab_add ratR ratO _ _ _ _ (hB i x) (hC i x)⟩, fun ε e0 => ?_⟩
  obtain ⟨e, e1, he⟩ := prt (ratR.add ratR.one ratR.one) ε (BallMass.pos_up _ _ LimLe.one_pos (of_cert ratR ratO _ _ _ LimLe.one_pos.1 (by lib_ring))) e0
  obtain ⟨t, t0, t1, k⟩ := two F G e e (a.mo e e1) (b.mo e e1)
  refine ⟨t, t0, t1, fun i x y d => ?_⟩
  have h := ab_add ratR ratO _ _ _ _ (k i x y d).1 (k i x y d).2
  have e2 : ratR.add e e = ε := by
    rw [← he]
    lib_ring
  have e3 : ratR.add (ratR.add (F i y) (G i y)) (ratR.neg (ratR.add (F i x) (G i x))) = ratR.add (ratR.add (F i y) (ratR.neg (F i x))) (ratR.add (G i y) (ratR.neg (G i x))) := by lib_ring
  rw [e2] at h
  show ab ratR ratO (ratR.add (ratR.add (F i y) (G i y)) (ratR.neg (ratR.add (F i x) (G i x)))) ε
  rw [e3]
  exact h

theorem uc_mu (F G : ι → Cf ratR n → Q) (a : Uc F) (b : Uc G) : Uc (fun i x => ratR.mul (F i x) (G i x)) := by
  obtain ⟨B, B0, hB⟩ := a.bd
  obtain ⟨C, C0, hC⟩ := b.bd
  refine ⟨⟨ratR.mul B C, ratO.mul_nonneg _ _ B0 C0, fun i x => TrunProd.ab_mul2 _ _ _ _ (hB i x) (hC i x)⟩, fun ε e0 => ?_⟩
  obtain ⟨e, e1, he⟩ := prt (ratR.add ratR.one (ratR.add B C)) ε (BallMass.pos_up _ _ LimLe.one_pos (of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ B0 C0) (by lib_ring))) e0
  obtain ⟨t, t0, t1, k⟩ := two F G e e (a.mo e e1) (b.mo e e1)
  refine ⟨t, t0, t1, fun i x y d => ?_⟩
  have h := ab_add ratR ratO _ _ _ _ (TrunProd.ab_mul2 _ _ _ _ (hB i y) (k i x y d).2) (TrunProd.ab_mul2 _ _ _ _ (k i x y d).1 (hC i x))
  have e3 : ratR.add (ratR.mul (F i y) (G i y)) (ratR.neg (ratR.mul (F i x) (G i x))) =
      ratR.add (ratR.mul (F i y) (ratR.add (G i y) (ratR.neg (G i x)))) (ratR.mul (ratR.add (F i y) (ratR.neg (F i x))) (G i x)) := by lib_ring
  show ab ratR ratO (ratR.add (ratR.mul (F i y) (G i y)) (ratR.neg (ratR.mul (F i x) (G i x)))) ε
  rw [e3, ← he]
  exact ab_le ratR ratO _ _ _ h (of_cert ratR ratO _ _ _ e1.1 (by lib_ring))

theorem uc_ng (F : ι → Cf ratR n → Q) (a : Uc F) : Uc (fun i x => ratR.neg (F i x)) :=
  uc_cg _ _ (fun i x => (by lib_ring : ratR.neg (F i x) = ratR.mul (ratR.neg ratR.one) (F i x))) (uc_mu _ _ (uc_c (ratR.neg ratR.one)) a)

theorem uc_sm {B : Type} (F : B → ι → Cf ratR n → Q) (h : ∀ b, Uc (F b)) : ∀ l : List B, Uc (fun i x => sm ratR (fun b => F b i x) l)
  | [] => uc_c ratR.zero
  | b :: l => uc_ad (F b) (fun i x => sm ratR (fun b => F b i x) l) (h b) (uc_sm F h l)

theorem uc_pw (F : ι → Cf ratR n → Q) (a : Uc F) : ∀ k, Uc (fun i x => PolyCut.pw ratR (F i x) k)
  | 0 => uc_c ratR.one
  | k + 1 => uc_mu F (fun i x => PolyCut.pw ratR (F i x) k) a (uc_pw F a k)

theorem uc_pr (F : ι → Cf ratR n → Q) (a : Uc F) : ∀ k, Uc (fun i x => pwR ratR (F i x) k)
  | 0 => uc_c ratR.one
  | k + 1 => uc_mu (fun i x => pwR ratR (F i x) k) F (uc_pr F a k) a

/-! ## the coordinates of the links -/

/-- a square -/
theorem sq_ab (d ε : Q) (e0 : Pos ratR ratO ε) (h : ratO.le (ratR.mul d d) (ratR.mul ε ε)) : ab ratR ratO d ε := by
  have e2 : Pos ratR ratO (ratR.add ε ε) := BallMass.pos_up _ _ e0 (of_cert ratR ratO _ _ _ e0.1 (by lib_ring))
  constructor
  · exact B3Box.cancelN ratR ratO _ _ _ e2 (of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ h) (SphPos.sq0 (ratR.add d (ratR.neg ε)))) (by lib_ring))
  · exact B3Box.cancelN ratR ratO _ _ _ e2 (of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ h) (SphPos.sq0 (ratR.add d ε))) (by lib_ring))

theorem crd (x y : H4 Q) (ux : qn ratR x = ratR.one) (uy : qn ratR y = ratR.one) (ε : Q) (e0 : Pos ratR ratO ε)
    (h : ratO.le (ratR.add (ratR.add ratR.one (ratR.neg (S ratR x y))) (ratR.add ratR.one (ratR.neg (S ratR x y)))) (ratR.mul ε ε)) :
    ab ratR ratO (ratR.add y.w (ratR.neg x.w)) ε ∧ ab ratR ratO (ratR.add y.v.x (ratR.neg x.v.x)) ε ∧
    ab ratR ratO (ratR.add y.v.y (ratR.neg x.v.y)) ε ∧ ab ratR ratO (ratR.add y.v.z (ratR.neg x.v.z)) ε := by
  obtain ⟨x0, ⟨x1, x2, x3⟩⟩ := x
  obtain ⟨y0, ⟨y1, y2, y3⟩⟩ := y
  have e : ratR.add (ratR.add ratR.one (ratR.neg (S ratR ⟨x0, ⟨x1, x2, x3⟩⟩ ⟨y0, ⟨y1, y2, y3⟩⟩))) (ratR.add ratR.one (ratR.neg (S ratR ⟨x0, ⟨x1, x2, x3⟩⟩ ⟨y0, ⟨y1, y2, y3⟩⟩))) =
      ratR.add (ratR.add (ratR.mul (ratR.add y0 (ratR.neg x0)) (ratR.add y0 (ratR.neg x0))) (ratR.mul (ratR.add y1 (ratR.neg x1)) (ratR.add y1 (ratR.neg x1))))
        (ratR.add (ratR.mul (ratR.add y2 (ratR.neg x2)) (ratR.add y2 (ratR.neg x2))) (ratR.mul (ratR.add y3 (ratR.neg x3)) (ratR.add y3 (ratR.neg x3)))) := by
    have a : ∀ s : Q, ratR.add (ratR.add ratR.one (ratR.neg s)) (ratR.add ratR.one (ratR.neg s)) = ratR.add (ratR.add ratR.one ratR.one) (ratR.neg (ratR.add s s)) := fun s => by lib_ring
    rw [a, show ratR.add ratR.one ratR.one = ratR.add (qn ratR ⟨x0, ⟨x1, x2, x3⟩⟩) (qn ratR ⟨y0, ⟨y1, y2, y3⟩⟩) by rw [ux, uy]]
    dsimp only [StepCost.S, TwistGap.qn, TwistGap.nr, TwistGap.dot, TwistGap.qm, TwistGap.qc, TwistGap.ng]
    lib_ring
  rw [e] at h
  have h' := to_sub ratR ratO _ _ h
  have s0 := SphPos.sq0 (ratR.add y0 (ratR.neg x0))
  have s1 := SphPos.sq0 (ratR.add y1 (ratR.neg x1))
  have s2 := SphPos.sq0 (ratR.add y2 (ratR.neg x2))
  have s3 := SphPos.sq0 (ratR.add y3 (ratR.neg x3))
  show ab ratR ratO (ratR.add y0 (ratR.neg x0)) ε ∧ ab ratR ratO (ratR.add y1 (ratR.neg x1)) ε ∧ ab ratR ratO (ratR.add y2 (ratR.neg x2)) ε ∧ ab ratR ratO (ratR.add y3 (ratR.neg x3)) ε
  exact ⟨sq_ab _ ε e0 (of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ h' (nn_add ratR ratO _ _ s1 (nn_add ratR ratO _ _ s2 s3))) (by lib_ring)),
    sq_ab _ ε e0 (of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ h' (nn_add ratR ratO _ _ s0 (nn_add ratR ratO _ _ s2 s3))) (by lib_ring)),
    sq_ab _ ε e0 (of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ h' (nn_add ratR ratO _ _ s0 (nn_add ratR ratO _ _ s1 s3))) (by lib_ring)),
    sq_ab _ ε e0 (of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ h' (nn_add ratR ratO _ _ s0 (nn_add ratR ratO _ _ s1 s2))) (by lib_ring))⟩

theorem un1 (x : H4 Q) (ux : qn ratR x = ratR.one) : ab ratR ratO x.w ratR.one ∧ ab ratR ratO x.v.x ratR.one ∧ ab ratR ratO x.v.y ratR.one ∧ ab ratR ratO x.v.z ratR.one := by
  obtain ⟨x0, ⟨x1, x2, x3⟩⟩ := x
  have u : ratR.add (ratR.mul x0 x0) (ratR.add (ratR.add (ratR.mul x1 x1) (ratR.mul x2 x2)) (ratR.mul x3 x3)) = ratR.one := ux
  have s0 := SphPos.sq0 x0
  have s1 := SphPos.sq0 x1
  have s2 := SphPos.sq0 x2
  have s3 := SphPos.sq0 x3
  have o : ratR.mul ratR.one ratR.one = ratR.one := by lib_ring
  show ab ratR ratO x0 ratR.one ∧ ab ratR ratO x1 ratR.one ∧ ab ratR ratO x2 ratR.one ∧ ab ratR ratO x3 ratR.one
  refine ⟨sq_ab _ _ LimLe.one_pos ?_, sq_ab _ _ LimLe.one_pos ?_, sq_ab _ _ LimLe.one_pos ?_, sq_ab _ _ LimLe.one_pos ?_⟩
  all_goals rw [o, ← u]
  · exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ s1 (nn_add ratR ratO _ _ s2 s3)) (by lib_ring)
  · exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ s0 (nn_add ratR ratO _ _ s2 s3)) (by lib_ring)
  · exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ s0 (nn_add ratR ratO _ _ s1 s3)) (by lib_ring)
  · exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ s0 (nn_add ratR ratO _ _ s1 s2)) (by lib_ring)

/-- one link of two such configurations -/
theorem dn_vl (t : Q) : ∀ n (x y : Cf ratR n), Dn t n x y → ∀ j, vl ratR n x j = vl ratR n y j ∨ ratO.le t (S ratR (vl ratR n x j) (vl ratR n y j))
  | 0, _, _, k, _ => k.elim
  | n + 1, x, y, k, 0 => k.elim (fun a => Or.inr a.2) (fun a => Or.inl (congrArg Subtype.val a.1))
  | n + 1, x, y, k, j + 1 => k.elim (fun a => Or.inl (congrArg (fun z => vl ratR n z j) a.1)) (fun a => dn_vl t n x.2 y.2 a.2 j)

theorem tpk (ε : Q) (e0 : Pos ratR ratO ε) : ∃ t, ratO.le ratR.zero t ∧ Pos ratR ratO (ratR.add ratR.one (ratR.neg t)) ∧
    ratO.le (ratR.add (ratR.add ratR.one (ratR.neg t)) (ratR.add ratR.one (ratR.neg t))) (ratR.mul ε ε) := by
  have ee := B2Box.pos_mul ratR ratO _ _ e0 e0
  have D : Pos ratR ratO (ratR.add (ratR.add ratR.one ratR.one) (ratR.mul ε ε)) :=
    BallMass.pos_up _ _ LimLe.one_pos (of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ LimLe.one_pos.1 ee.1) (by lib_ring))
  obtain ⟨s, s0, hs⟩ := prt _ _ D ee
  -- (2 + ε²) s = ε²
  have a := ratO.mul_nonneg _ _ ee.1 s0.1
  have h2 : ratO.le (ratR.add s s) (ratR.mul ε ε) := by
    rw [← hs] 
    exact of_cert ratR ratO _ _ _ a (by lib_ring)
  have i0 := (SphPos.inv_pos _ D).1
  have s1 : ratO.le s ratR.one := B3Box.cancelN ratR ratO _ _ _ D (by
    rw [hs]
    exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ LimLe.one_pos.1 LimLe.one_pos.1) (by lib_ring))
  have e : ratR.add ratR.one (ratR.neg (ratR.add ratR.one (ratR.neg s))) = s := by lib_ring
  refine ⟨ratR.add ratR.one (ratR.neg s), to_sub ratR ratO _ _ s1, ?_, ?_⟩
  · rw [e]
    exact s0
  · rw [e]
    exact h2

/-- families of quaternions -/
structure Uh (F : ι → Cf ratR n → H4 Q) : Prop where
  w : Uc (fun i x => (F i x).w)
  x : Uc (fun i x => (F i x).v.x)
  y : Uc (fun i x => (F i x).v.y)
  z : Uc (fun i x => (F i x).v.z)

/-- **the links** -/
theorem uc_vl (j : Nat) : Uh (ι := ι) (n := n) (fun _ x => vl ratR n x j) := by
  have b := fun x : Cf ratR n => un1 _ (vl_un ratR n x j)
  have o := LimLe.one_pos.1
  have k : ∀ ε, Pos ratR ratO ε → ∃ t, ratO.le ratR.zero t ∧ Pos ratR ratO (ratR.add ratR.one (ratR.neg t)) ∧ ∀ x y : Cf ratR n, Dn t n x y →
      ratO.le (ratR.add (ratR.add ratR.one (ratR.neg (S ratR (vl ratR n x j) (vl ratR n y j)))) (ratR.add ratR.one (ratR.neg (S ratR (vl ratR n x j) (vl ratR n y j))))) (ratR.mul ε ε) := fun ε e0 => by
    obtain ⟨t, t0, t1, h⟩ := tpk ε e0
    refine ⟨t, t0, t1, fun x y d => ?_⟩
    cases dn_vl t n x y d j with
    | inl e =>
      have s : S ratR (vl ratR n x j) (vl ratR n y j) = ratR.one := by
        rw [e]
        refine Eq.trans ?_ (vl_un ratR n y j)
        generalize vl ratR n y j = u
        obtain ⟨y0, ⟨y1, y2, y3⟩⟩ := u
        dsimp only [StepCost.S, TwistGap.qn, TwistGap.nr, TwistGap.dot, TwistGap.qm, TwistGap.qc, TwistGap.ng]
        lib_ring
      rw [s]
      exact of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ e0.1 e0.1) (by lib_ring)
    | inr e =>
      have e' := to_sub ratR ratO _ _ e
      exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ h) (nn_add ratR ratO _ _ e' e')) (by lib_ring)
  have c := fun ε e0 x y h => crd _ _ (vl_un ratR n x j) (vl_un ratR n y j) ε e0 h
  exact ⟨⟨⟨_, o, fun _ x => (b x).1⟩, fun ε e0 => (k ε e0).elim fun t h => ⟨t, h.1, h.2.1, fun _ x y d => (c ε e0 x y (h.2.2 x y d)).1⟩⟩,
    ⟨⟨_, o, fun _ x => (b x).2.1⟩, fun ε e0 => (k ε e0).elim fun t h => ⟨t, h.1, h.2.1, fun _ x y d => (c ε e0 x y (h.2.2 x y d)).2.1⟩⟩,
    ⟨⟨_, o, fun _ x => (b x).2.2.1⟩, fun ε e0 => (k ε e0).elim fun t h => ⟨t, h.1, h.2.1, fun _ x y d => (c ε e0 x y (h.2.2 x y d)).2.2.1⟩⟩,
    ⟨⟨_, o, fun _ x => (b x).2.2.2⟩, fun ε e0 => (k ε e0).elim fun t h => ⟨t, h.1, h.2.1, fun _ x y d => (c ε e0 x y (h.2.2 x y d)).2.2.2⟩⟩⟩

/-- a unit quaternion which depends on the parameter only -/
theorem uh_i (c : ι → H4 Q) (h : ∀ i, qn ratR (c i) = ratR.one) : Uh (n := n) (fun i _ => c i) :=
  ⟨uc_i _ _ LimLe.one_pos.1 (fun i => (un1 _ (h i)).1), uc_i _ _ LimLe.one_pos.1 (fun i => (un1 _ (h i)).2.1),
    uc_i _ _ LimLe.one_pos.1 (fun i => (un1 _ (h i)).2.2.1), uc_i _ _ LimLe.one_pos.1 (fun i => (un1 _ (h i)).2.2.2)⟩

theorem uh_qc (F : ι → Cf ratR n → H4 Q) (a : Uh F) : Uh (fun i x => qc ratR (F i x)) := ⟨a.w, uc_ng _ a.x, uc_ng _ a.y, uc_ng _ a.z⟩

theorem uh_qm (F G : ι → Cf ratR n → H4 Q) (a : Uh F) (b : Uh G) : Uh (fun i x => qm ratR (F i x) (G i x)) :=
  ⟨uc_ad _ _ (uc_mu _ _ a.w b.w) (uc_ng _ (uc_ad _ _ (uc_ad _ _ (uc_mu _ _ a.x b.x) (uc_mu _ _ a.y b.y)) (uc_mu _ _ a.z b.z))),
    uc_ad _ _ (uc_ad _ _ (uc_mu _ _ a.w b.x) (uc_mu _ _ b.w a.x)) (uc_ad _ _ (uc_mu _ _ a.y b.z) (uc_ng _ (uc_mu _ _ a.z b.y))),
    uc_ad _ _ (uc_ad _ _ (uc_mu _ _ a.w b.y) (uc_mu _ _ b.w a.y)) (uc_ad _ _ (uc_mu _ _ a.z b.x) (uc_ng _ (uc_mu _ _ a.x b.z))),
    uc_ad _ _ (uc_ad _ _ (uc_mu _ _ a.w b.z) (uc_mu _ _ b.w a.z)) (uc_ad _ _ (uc_mu _ _ a.x b.y) (uc_ng _ (uc_mu _ _ a.y b.x)))⟩

end LinkCont
#print axioms LinkCont.dn_mo
#print axioms LinkCont.two
#print axioms LinkCont.prt
#print axioms LinkCont.uc_cg
#print axioms LinkCont.uc_i
#print axioms LinkCont.uc_c
#print axioms LinkCont.uc_ad
#print axioms LinkCont.uc_mu
#print axioms LinkCont.uc_ng
#print axioms LinkCont.uc_sm
#print axioms LinkCont.uc_pw
#print axioms LinkCont.uc_pr
#print axioms LinkCont.sq_ab
#print axioms LinkCont.crd
#print axioms LinkCont.un1
#print axioms LinkCont.dn_vl
#print axioms LinkCont.tpk
#print axioms LinkCont.uc_vl
#print axioms LinkCont.uh_i
#print axioms LinkCont.uh_qc
#print axioms LinkCont.uh_qm
