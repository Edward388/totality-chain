/-
  lib/acc/AccPairBlock.lean — T46 shared library, P vs NP cell 5' (round 914, toward W65pand). **Circuit-level block
  rule, pair version.** As AccPrivBlock.priv_gen, but the other gates may each read one of the four inputs i, j1,
  j2, j3 (weight 0 at the other three): on the points pt such a gate is a function of one bit, hence affine (one_aff),
  an XOR of affine functions is affine (aff_xor), and the block test absorbs affine terms (okG_block). So in an
  XOR-of-MOD_6 circuit computing a target that is c + x (b1 + b2 + b3) on pt, no gate g0 with weights in {1, 2, 4, 5}
  at i, j1, j2, j3 can be the only gate reading two of these four inputs together (pair_gen; pair_pand for the
  half-parity AND). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccPrivBlock
namespace LibAccPairBlock
set_option autoImplicit false
open LibMod (md)
open LibAccMod2Affine (sw)
open LibAccBlockRule (wt)
open LibAccBlockGen (okG pt sw_pt)
open LibAccSubXorTop (xsF)
open LibAccPandCoef (pandF)
open LibAccPrivBlock (bltT bltF pand_pt)

/-- The affine function with constant c and coefficients l0..l3. -/
def afn (c l0 l1 l2 l3 x b1 b2 b3 : Bool) : Bool :=
  xor c (xor (xor (xor (x && l0) (b1 && l1)) (b2 && l2)) (b3 && l3))

theorem and_xor' (x l m : Bool) : xor (x && l) (x && m) = (x && xor l m) := by
  cases x <;> cases l <;> cases m <;> rfl

theorem x4 (c d L M : Bool) : xor (xor c L) (xor d M) = xor (xor c d) (xor L M) := by
  cases c <;> cases d <;> cases L <;> cases M <;> rfl

/-- A function of four bits is affine. -/
def Aff (φ : Bool → Bool → Bool → Bool → Bool) : Prop :=
  ∃ c l0 l1 l2 l3 : Bool, ∀ x b1 b2 b3 : Bool, φ x b1 b2 b3 = afn c l0 l1 l2 l3 x b1 b2 b3

theorem aff_xor (φ ψ : Bool → Bool → Bool → Bool → Bool) (hφ : Aff φ) (hψ : Aff ψ) :
    Aff (fun x b1 b2 b3 => xor (φ x b1 b2 b3) (ψ x b1 b2 b3)) :=
  match hφ, hψ with
  | ⟨c, l0, l1, l2, l3, e⟩, ⟨d, m0, m1, m2, m3, f⟩ =>
    ⟨xor c d, xor l0 m0, xor l1 m1, xor l2 m2, xor l3 m3, fun x b1 b2 b3 => by
      show xor (φ x b1 b2 b3) (ψ x b1 b2 b3) = _
      rw [e, f]; unfold afn
      rw [x4, LibAccBlockXs.shuffle, and_xor', and_xor', and_xor', and_xor']⟩

theorem aff_const (c : Bool) : Aff (fun _ _ _ _ => c) :=
  ⟨c, false, false, false, false, fun x b1 b2 b3 => by
    unfold afn; cases c <;> cases x <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl⟩

/-- Functions of a single bit are affine. -/
theorem one_aff0 (u : Bool → Bool) : Aff (fun x _ _ _ => u x) :=
  ⟨u false, xor (u true) (u false), false, false, false, fun x b1 b2 b3 => by
    show u x = _; unfold afn
    cases x <;> cases b1 <;> cases b2 <;> cases b3 <;>
      (generalize u true = p; generalize u false = q; cases p <;> cases q <;> rfl)⟩

theorem one_aff1 (u : Bool → Bool) : Aff (fun _ b1 _ _ => u b1) :=
  ⟨u false, false, xor (u true) (u false), false, false, fun x b1 b2 b3 => by
    show u b1 = _; unfold afn
    cases x <;> cases b1 <;> cases b2 <;> cases b3 <;>
      (generalize u true = p; generalize u false = q; cases p <;> cases q <;> rfl)⟩

theorem one_aff2 (u : Bool → Bool) : Aff (fun _ _ b2 _ => u b2) :=
  ⟨u false, false, false, xor (u true) (u false), false, fun x b1 b2 b3 => by
    show u b2 = _; unfold afn
    cases x <;> cases b1 <;> cases b2 <;> cases b3 <;>
      (generalize u true = p; generalize u false = q; cases p <;> cases q <;> rfl)⟩

theorem one_aff3 (u : Bool → Bool) : Aff (fun _ _ _ b3 => u b3) :=
  ⟨u false, false, false, false, xor (u true) (u false), fun x b1 b2 b3 => by
    show u b3 = _; unfold afn
    cases x <;> cases b1 <;> cases b2 <;> cases b3 <;>
      (generalize u true = p; generalize u false = q; cases p <;> cases q <;> rfl)⟩

/-- A gate reading at most one of the four inputs is affine on pt. -/
theorem gate_aff (h : Nat → Bool) (a : Nat → Nat) (n i j1 j2 j3 : Nat) (hi : i < n) (h1 : j1 < n) (h2 : j2 < n)
    (h3 : j3 < n) (e1 : j1 ≠ i) (e2 : j2 ≠ i) (e3 : j3 ≠ i) (e12 : j2 ≠ j1) (e13 : j3 ≠ j1) (e23 : j3 ≠ j2)
    (hz : (a j1 = 0 ∧ a j2 = 0 ∧ a j3 = 0) ∨ (a i = 0 ∧ a j2 = 0 ∧ a j3 = 0) ∨ (a i = 0 ∧ a j1 = 0 ∧ a j3 = 0)
      ∨ (a i = 0 ∧ a j1 = 0 ∧ a j2 = 0)) :
    Aff (fun x b1 b2 b3 => h (md 6 (sw a (pt i j1 j2 j3 x b1 b2 b3) n))) := by
  have sp := sw_pt a n i j1 j2 j3 hi h1 h2 h3 e1 e2 e3 e12 e13 e23
  match hz with
  | Or.inl ⟨z1, z2, z3⟩ =>
    have q := one_aff0 (fun v => h (md 6 (cond v (a i) 0)))
    match q with
    | ⟨c, l0, l1, l2, l3, e⟩ => exact ⟨c, l0, l1, l2, l3, fun x b1 b2 b3 => by
        show h (md 6 (sw a (pt i j1 j2 j3 x b1 b2 b3) n)) = _
        rw [sp, z1, z2, z3, ← e x b1 b2 b3]; cases b1 <;> cases b2 <;> cases b3 <;> rfl⟩
  | Or.inr (Or.inl ⟨z0, z2, z3⟩) =>
    have q := one_aff1 (fun v => h (md 6 (0 + cond v (a j1) 0)))
    match q with
    | ⟨c, l0, l1, l2, l3, e⟩ => exact ⟨c, l0, l1, l2, l3, fun x b1 b2 b3 => by
        show h (md 6 (sw a (pt i j1 j2 j3 x b1 b2 b3) n)) = _
        rw [sp, z0, z2, z3, ← e x b1 b2 b3]; cases x <;> cases b2 <;> cases b3 <;> cases b1 <;> rfl⟩
  | Or.inr (Or.inr (Or.inl ⟨z0, z1, z3⟩)) =>
    have q := one_aff2 (fun v => h (md 6 (0 + 0 + cond v (a j2) 0)))
    match q with
    | ⟨c, l0, l1, l2, l3, e⟩ => exact ⟨c, l0, l1, l2, l3, fun x b1 b2 b3 => by
        show h (md 6 (sw a (pt i j1 j2 j3 x b1 b2 b3) n)) = _
        rw [sp, z0, z1, z3, ← e x b1 b2 b3]; cases x <;> cases b1 <;> cases b3 <;> cases b2 <;> rfl⟩
  | Or.inr (Or.inr (Or.inr ⟨z0, z1, z2⟩)) =>
    have q := one_aff3 (fun v => h (md 6 (0 + 0 + 0 + cond v (a j3) 0)))
    match q with
    | ⟨c, l0, l1, l2, l3, e⟩ => exact ⟨c, l0, l1, l2, l3, fun x b1 b2 b3 => by
        show h (md 6 (sw a (pt i j1 j2 j3 x b1 b2 b3) n)) = _
        rw [sp, z0, z1, z2, ← e x b1 b2 b3]; cases x <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl⟩

/-- The circuit minus g0 is affine on pt. -/
theorem rest_aff (F : Nat → (Nat → Bool) → Bool) (g0 i j1 j2 j3 : Nat) :
    ∀ r, (∀ g, g < r → g ≠ g0 → Aff (fun x b1 b2 b3 => F g (pt i j1 j2 j3 x b1 b2 b3))) →
      Aff (fun x b1 b2 b3 => xor (xsF F r (pt i j1 j2 j3 x b1 b2 b3))
        (Nat.blt g0 r && F g0 (pt i j1 j2 j3 x b1 b2 b3)))
  | 0, _ => match aff_const false with
    | ⟨c, l0, l1, l2, l3, e⟩ => ⟨c, l0, l1, l2, l3, fun x b1 b2 b3 => by
        show xor false (Nat.blt g0 0 && _) = _
        rw [bltF (Nat.zero_le g0)]; exact e x b1 b2 b3⟩
  | r + 1, h => by
    have ih := rest_aff F g0 i j1 j2 j3 r (fun g hg ne => h g (Nat.lt_succ_of_lt hg) ne)
    match Nat.decEq r g0 with
    | isTrue e =>
      subst e
      match ih with
      | ⟨c, l0, l1, l2, l3, f⟩ => exact ⟨c, l0, l1, l2, l3, fun x b1 b2 b3 => by
          show xor (xor (xsF F r (pt i j1 j2 j3 x b1 b2 b3)) (F r (pt i j1 j2 j3 x b1 b2 b3)))
            (Nat.blt r (r + 1) && F r (pt i j1 j2 j3 x b1 b2 b3)) = _
          have f1 : xor (xsF F r (pt i j1 j2 j3 x b1 b2 b3)) (Nat.blt r r && F r (pt i j1 j2 j3 x b1 b2 b3))
              = afn c l0 l1 l2 l3 x b1 b2 b3 := f x b1 b2 b3
          rw [bltF (Nat.le_refl r)] at f1
          rw [bltT (Nat.lt_succ_self r), ← f1]
          generalize xsF F r (pt i j1 j2 j3 x b1 b2 b3) = p; generalize F r (pt i j1 j2 j3 x b1 b2 b3) = q
          cases p <;> cases q <;> rfl⟩
    | isFalse ne =>
      have hx := aff_xor _ _ ih (h r (Nat.lt_succ_self r) ne)
      match hx with
      | ⟨c, l0, l1, l2, l3, f⟩ => exact ⟨c, l0, l1, l2, l3, fun x b1 b2 b3 => by
          show xor (xor (xsF F r (pt i j1 j2 j3 x b1 b2 b3)) (F r (pt i j1 j2 j3 x b1 b2 b3)))
            (Nat.blt g0 (r + 1) && F g0 (pt i j1 j2 j3 x b1 b2 b3)) = _
          have f2 : xor (xor (xsF F r (pt i j1 j2 j3 x b1 b2 b3)) (Nat.blt g0 r && F g0 (pt i j1 j2 j3 x b1 b2 b3)))
              (F r (pt i j1 j2 j3 x b1 b2 b3)) = afn c l0 l1 l2 l3 x b1 b2 b3 := f x b1 b2 b3
          rw [← f2]
          have bb : Nat.blt g0 (r + 1) = Nat.blt g0 r := by
            match Nat.lt_or_ge g0 r with
            | Or.inl l => rw [bltT l, bltT (Nat.lt_succ_of_lt l)]
            | Or.inr ge =>
              have gt : r < g0 := Nat.lt_of_le_of_ne ge (fun e => ne e)
              rw [bltF ge, bltF (Nat.succ_le_of_lt gt)]
          rw [bb]
          generalize xsF F r (pt i j1 j2 j3 x b1 b2 b3) = p; generalize F r (pt i j1 j2 j3 x b1 b2 b3) = q
          generalize (Nat.blt g0 r && F g0 (pt i j1 j2 j3 x b1 b2 b3)) = s
          cases p <;> cases q <;> cases s <;> rfl⟩

/-- **pair_gen.** -/
theorem pair_gen (hG : Nat → Nat → Bool) (a : Nat → Nat → Nat) (n r : Nat) (T : (Nat → Bool) → Bool)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => hG g (md 6 (sw (a g) y n))) r y = T y)
    (i j1 j2 j3 : Nat) (hi : i < n) (h1 : j1 < n) (h2 : j2 < n) (h3 : j3 < n)
    (e1 : j1 ≠ i) (e2 : j2 ≠ i) (e3 : j3 ≠ i) (e12 : j2 ≠ j1) (e13 : j3 ≠ j1) (e23 : j3 ≠ j2)
    (c : Bool) (hT : ∀ x b1 b2 b3 : Bool, T (pt i j1 j2 j3 x b1 b2 b3) = xor c (x && xor (xor b1 b2) b3))
    (g0 : Nat) (hg0 : g0 < r)
    (hz : ∀ g, g < r → g ≠ g0 → (a g j1 = 0 ∧ a g j2 = 0 ∧ a g j3 = 0) ∨ (a g i = 0 ∧ a g j2 = 0 ∧ a g j3 = 0)
      ∨ (a g i = 0 ∧ a g j1 = 0 ∧ a g j3 = 0) ∨ (a g i = 0 ∧ a g j1 = 0 ∧ a g j2 = 0))
    (k0 k1 k2 k3 : Nat) (c0 : k0 < 4) (c1 : k1 < 4) (c2 : k2 < 4) (c3 : k3 < 4)
    (w0 : a g0 i = wt k0) (w1 : a g0 j1 = wt k1) (w2 : a g0 j2 = wt k2) (w3 : a g0 j3 = wt k3) : False := by
  have hz0 := LibAccBlockGen.block_gen (hG g0) (a g0) n i j1 j2 j3 hi h1 h2 h3 e1 e2 e3 e12 e13 e23 k0 k1 k2 k3
    c0 c1 c2 c3 w0 w1 w2 w3
  let F : Nat → (Nat → Bool) → Bool := fun g y => hG g (md 6 (sw (a g) y n))
  have ra := rest_aff F g0 i j1 j2 j3 r (fun g hg ne =>
    gate_aff (hG g) (a g) n i j1 j2 j3 hi h1 h2 h3 e1 e2 e3 e12 e13 e23 (hz g hg ne))
  match ra with
  | ⟨d, l0, l1, l2, l3, f⟩ =>
    have pw : ∀ x b1 b2 b3 : Bool, hG g0 (md 6 (sw (a g0) (pt i j1 j2 j3 x b1 b2 b3) n))
        = xor (xor (xor c d) (xor (xor (xor (x && l0) (b1 && l1)) (b2 && l2)) (b3 && l3)))
            (x && xor (xor b1 b2) b3) := by
      intro x b1 b2 b3
      have f1 : xor (xsF (fun g y => hG g (md 6 (sw (a g) y n))) r (pt i j1 j2 j3 x b1 b2 b3))
          (Nat.blt g0 r && F g0 (pt i j1 j2 j3 x b1 b2 b3)) = afn d l0 l1 l2 l3 x b1 b2 b3 := f x b1 b2 b3
      rw [hC, hT, bltT hg0] at f1
      unfold afn at f1
      show F g0 (pt i j1 j2 j3 x b1 b2 b3) = _
      generalize F g0 (pt i j1 j2 j3 x b1 b2 b3) = p at f1 ⊢
      generalize xor (xor (xor (x && l0) (b1 && l1)) (b2 && l2)) (b3 && l3) = L at f1 ⊢
      generalize (x && xor (xor b1 b2) b3) = s at f1 ⊢
      cases p <;> cases c <;> cases d <;> cases L <;> cases s <;> first | rfl | exact absurd f1 (by decide)
    have blk : okG (fun x b1 b2 b3 => hG g0 (md 6 (sw (a g0) (pt i j1 j2 j3 x b1 b2 b3) n))) = true := by
      rw [LibAccBlockGen.okG_congr _ _ pw]
      exact LibAccBlockXs.okG_block _ l0 l1 l2 l3
    rw [hz0] at blk
    exact Bool.noConfusion blk

/-- **pair_pand: in a half-parity AND circuit, a gate with weights in {1, 2, 4, 5} at a left input i and right inputs
    j1, j2, j3 always has a partner gate reading at least two of these four.** -/
theorem pair_pand (hG : Nat → Nat → Bool) (a : Nat → Nat → Nat) (n hh r : Nat)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => hG g (md 6 (sw (a g) y n))) r y = pandF n hh y)
    (i j1 j2 j3 : Nat) (hi : i < hh) (g1 : hh ≤ j1) (g2 : hh ≤ j2) (g3 : hh ≤ j3)
    (h1 : j1 < n) (h2 : j2 < n) (h3 : j3 < n) (e12 : j2 ≠ j1) (e13 : j3 ≠ j1) (e23 : j3 ≠ j2)
    (g0 : Nat) (hg0 : g0 < r)
    (hz : ∀ g, g < r → g ≠ g0 → (a g j1 = 0 ∧ a g j2 = 0 ∧ a g j3 = 0) ∨ (a g i = 0 ∧ a g j2 = 0 ∧ a g j3 = 0)
      ∨ (a g i = 0 ∧ a g j1 = 0 ∧ a g j3 = 0) ∨ (a g i = 0 ∧ a g j1 = 0 ∧ a g j2 = 0))
    (k0 k1 k2 k3 : Nat) (c0 : k0 < 4) (c1 : k1 < 4) (c2 : k2 < 4) (c3 : k3 < 4)
    (w0 : a g0 i = wt k0) (w1 : a g0 j1 = wt k1) (w2 : a g0 j2 = wt k2) (w3 : a g0 j3 = wt k3) : False :=
  pair_gen hG a n r (pandF n hh) hC i j1 j2 j3 (Nat.lt_of_lt_of_le hi (Nat.le_trans g1 (Nat.le_of_lt h1))) h1 h2 h3
    (fun e => absurd (e ▸ g1) (Nat.not_le_of_gt hi)) (fun e => absurd (e ▸ g2) (Nat.not_le_of_gt hi))
    (fun e => absurd (e ▸ g3) (Nat.not_le_of_gt hi)) e12 e13 e23 false
    (fun x b1 b2 b3 => (pand_pt n hh i j1 j2 j3 hi g1 g2 g3 h1 h2 h3 e12 e13 e23 x b1 b2 b3).trans
      (by cases x <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl))
    g0 hg0 hz k0 k1 k2 k3 c0 c1 c2 c3 w0 w1 w2 w3

end LibAccPairBlock

#print axioms LibAccPairBlock.afn
#print axioms LibAccPairBlock.and_xor'
#print axioms LibAccPairBlock.x4
#print axioms LibAccPairBlock.Aff
#print axioms LibAccPairBlock.aff_xor
#print axioms LibAccPairBlock.aff_const
#print axioms LibAccPairBlock.one_aff0
#print axioms LibAccPairBlock.one_aff1
#print axioms LibAccPairBlock.one_aff2
#print axioms LibAccPairBlock.one_aff3
#print axioms LibAccPairBlock.gate_aff
#print axioms LibAccPairBlock.rest_aff
#print axioms LibAccPairBlock.pair_gen
#print axioms LibAccPairBlock.pair_pand
