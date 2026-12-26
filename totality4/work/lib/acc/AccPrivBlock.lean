/-
  lib/acc/AccPrivBlock.lean — T46 shared library, P vs NP cell 5' (round 913, toward W65pand). **Circuit-level block
  rule for private inputs.** In an XOR of MOD_6 gates computing a target T, suppose gate g0 has four inputs i, j1, j2,
  j3 with weights in {1, 2, 4, 5} that no other gate reads (weight 0 in every other gate), and T restricted to the
  points pt (0 outside these inputs) is c + x (b1 + b2 + b3). This is impossible (priv_gen): on pt the other gates
  are constant (other_const), so g0 would be an exact 1 x 3 block product there, against AccBlockGen.block_gen. For
  the AND of the two half parities (pandF n hh) this holds whenever i < hh <= j1, j2, j3 < n (pand_pt), giving
  priv_pand: no gate of a mixed-weight pand circuit has one private left input and three private right inputs of
  weights in {1, 2, 4, 5}. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccBlockXs
import lib.acc.AccPandCoef
namespace LibAccPrivBlock
set_option autoImplicit false
open LibMod (md)
open LibAccMod2Affine (sw)
open LibAccBlockRule (wt)
open LibAccBlockGen (okG pt sw_pt)
open LibAccSubXorTop (xsF b2f)
open LibAccSubXor (cntB)
open LibAccFacetCount (cntS)
open LibAccPandCoef (pandF)

theorem bltT {a b : Nat} (h : a < b) : Nat.blt a b = true := Nat.ble_eq_true_of_le h

theorem bltF {a b : Nat} (h : b ≤ a) : Nat.blt a b = false :=
  match e : Nat.blt a b with
  | false => rfl
  | true => absurd (Nat.le_trans (Nat.le_of_ble_eq_true e) h) (Nat.lt_irrefl a)

/-- XOR of the circuit at two points, when every gate but g0 agrees on them. -/
theorem xs_two (F : Nat → (Nat → Bool) → Bool) (g0 : Nat) (y z : Nat → Bool) :
    ∀ r, (∀ g, g < r → g ≠ g0 → F g y = F g z) →
      xor (xsF F r y) (xsF F r z) = (Nat.blt g0 r && xor (F g0 y) (F g0 z))
  | 0, _ => rfl
  | r + 1, h => by
    show xor (xor (xsF F r y) (F r y)) (xor (xsF F r z) (F r z)) = (Nat.blt g0 (r + 1) && xor (F g0 y) (F g0 z))
    have ih := xs_two F g0 y z r (fun g hg ne => h g (Nat.lt_succ_of_lt hg) ne)
    have e4 : xor (xor (xsF F r y) (F r y)) (xor (xsF F r z) (F r z))
        = xor (xor (xsF F r y) (xsF F r z)) (xor (F r y) (F r z)) := by
      generalize xsF F r y = p; generalize xsF F r z = q; generalize F r y = s; generalize F r z = t
      cases p <;> cases q <;> cases s <;> cases t <;> rfl
    rw [e4, ih]
    match Nat.decEq r g0 with
    | isTrue e =>
      subst e
      have b1 : Nat.blt r r = false := bltF (Nat.le_refl r)
      have b2 : Nat.blt r (r + 1) = true := bltT (Nat.lt_succ_self r)
      rw [b1, b2]; cases xor (F r y) (F r z) <;> rfl
    | isFalse ne =>
      rw [h r (Nat.lt_succ_self r) ne]
      have xx : xor (F r z) (F r z) = false := by cases F r z <;> rfl
      rw [xx]
      match Nat.lt_or_ge g0 r with
      | Or.inl l =>
        rw [bltT l, bltT (Nat.lt_succ_of_lt l)]; cases xor (F g0 y) (F g0 z) <;> rfl
      | Or.inr ge =>
        have gt : r < g0 := Nat.lt_of_le_of_ne ge (fun e => ne e)
        rw [bltF ge, bltF (Nat.succ_le_of_lt gt)]; rfl

/-- On the points pt, a gate with weight 0 at the four inputs is constant. -/
theorem other_const (h : Nat → Bool) (a : Nat → Nat) (n i j1 j2 j3 : Nat) (hi : i < n) (h1 : j1 < n) (h2 : j2 < n)
    (h3 : j3 < n) (e1 : j1 ≠ i) (e2 : j2 ≠ i) (e3 : j3 ≠ i) (e12 : j2 ≠ j1) (e13 : j3 ≠ j1) (e23 : j3 ≠ j2)
    (z0 : a i = 0) (z1 : a j1 = 0) (z2 : a j2 = 0) (z3 : a j3 = 0) (x b1 b2 b3 : Bool) :
    h (md 6 (sw a (pt i j1 j2 j3 x b1 b2 b3) n)) = h (md 6 (sw a (pt i j1 j2 j3 false false false false) n)) := by
  rw [sw_pt a n i j1 j2 j3 hi h1 h2 h3 e1 e2 e3 e12 e13 e23, sw_pt a n i j1 j2 j3 hi h1 h2 h3 e1 e2 e3 e12 e13 e23,
    z0, z1, z2, z3]
  cases x <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl

/-- **priv_gen.** -/
theorem priv_gen (hG : Nat → Nat → Bool) (a : Nat → Nat → Nat) (n r : Nat) (T : (Nat → Bool) → Bool)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => hG g (md 6 (sw (a g) y n))) r y = T y)
    (i j1 j2 j3 : Nat) (hi : i < n) (h1 : j1 < n) (h2 : j2 < n) (h3 : j3 < n)
    (e1 : j1 ≠ i) (e2 : j2 ≠ i) (e3 : j3 ≠ i) (e12 : j2 ≠ j1) (e13 : j3 ≠ j1) (e23 : j3 ≠ j2)
    (c : Bool) (hT : ∀ x b1 b2 b3 : Bool, T (pt i j1 j2 j3 x b1 b2 b3) = xor c (x && xor (xor b1 b2) b3))
    (g0 : Nat) (hg0 : g0 < r)
    (hz : ∀ g, g < r → g ≠ g0 → a g i = 0 ∧ a g j1 = 0 ∧ a g j2 = 0 ∧ a g j3 = 0)
    (k0 k1 k2 k3 : Nat) (c0 : k0 < 4) (c1 : k1 < 4) (c2 : k2 < 4) (c3 : k3 < 4)
    (w0 : a g0 i = wt k0) (w1 : a g0 j1 = wt k1) (w2 : a g0 j2 = wt k2) (w3 : a g0 j3 = wt k3) : False := by
  have hz0 := LibAccBlockGen.block_gen (hG g0) (a g0) n i j1 j2 j3 hi h1 h2 h3 e1 e2 e3 e12 e13 e23 k0 k1 k2 k3
    c0 c1 c2 c3 w0 w1 w2 w3
  let F : Nat → (Nat → Bool) → Bool := fun g y => hG g (md 6 (sw (a g) y n))
  have pw : ∀ x b1 b2 b3 : Bool, hG g0 (md 6 (sw (a g0) (pt i j1 j2 j3 x b1 b2 b3) n))
      = xor (xor (xor c (F g0 (pt i j1 j2 j3 false false false false)))
          (T (pt i j1 j2 j3 false false false false))) (x && xor (xor b1 b2) b3) := by
    intro x b1 b2 b3
    have e := xs_two F g0 (pt i j1 j2 j3 x b1 b2 b3) (pt i j1 j2 j3 false false false false) r
      (fun g hg ne => match hz g hg ne with
        | ⟨z0, z1, z2, z3⟩ => other_const (hG g) (a g) n i j1 j2 j3 hi h1 h2 h3 e1 e2 e3 e12 e13 e23 z0 z1 z2 z3
            x b1 b2 b3)
    rw [bltT hg0, hC, hC, hT x b1 b2 b3] at e
    show F g0 (pt i j1 j2 j3 x b1 b2 b3) = _
    generalize F g0 (pt i j1 j2 j3 x b1 b2 b3) = p at e ⊢
    generalize F g0 (pt i j1 j2 j3 false false false false) = q at e ⊢
    generalize T (pt i j1 j2 j3 false false false false) = t at e ⊢
    generalize (x && xor (xor b1 b2) b3) = s at e ⊢
    cases p <;> cases q <;> cases t <;> cases s <;> cases c <;> first | rfl | exact absurd e (by decide)
  have pw2 : ∀ x b1 b2 b3 : Bool, hG g0 (md 6 (sw (a g0) (pt i j1 j2 j3 x b1 b2 b3) n))
      = xor (xor (xor (xor c (F g0 (pt i j1 j2 j3 false false false false)))
          (T (pt i j1 j2 j3 false false false false)))
            (xor (xor (xor (x && false) (b1 && false)) (b2 && false)) (b3 && false)))
          (x && xor (xor b1 b2) b3) := by
    intro x b1 b2 b3
    rw [pw x b1 b2 b3]
    generalize xor (xor c (F g0 (pt i j1 j2 j3 false false false false))) (T (pt i j1 j2 j3 false false false false)) = C
    cases C <;> cases x <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl
  have blk : okG (fun x b1 b2 b3 => hG g0 (md 6 (sw (a g0) (pt i j1 j2 j3 x b1 b2 b3) n))) = true := by
    rw [LibAccBlockGen.okG_congr _ _ pw2]
    exact LibAccBlockXs.okG_block _ false false false false
  rw [hz0] at blk
  exact Bool.noConfusion blk

theorem cntB_sw (y : Nat → Bool) : ∀ n, cntB y n = sw (fun _ => 1) y n
  | 0 => rfl
  | n + 1 => by
    show cntB y n + cond (y n) 1 0 = sw (fun _ => 1) y n + cond (y n) 1 0
    rw [cntB_sw y n]

theorem cntS_sw (P y : Nat → Bool) : ∀ n, cntS P y n = sw (fun k => cond (P k) 1 0) y n
  | 0 => rfl
  | n + 1 => by
    show cntS P y n + cond (P n && y n) 1 0 = sw (fun k => cond (P k) 1 0) y n + cond (y n) (cond (P n) 1 0) 0
    rw [cntS_sw P y n]
    cases P n <;> cases y n <;> rfl

/-- **pand_pt: the half-parity AND on the points pt is x (b1 + b2 + b3).** -/
theorem pand_pt (n hh i j1 j2 j3 : Nat) (hi : i < hh) (g1 : hh ≤ j1) (g2 : hh ≤ j2) (g3 : hh ≤ j3)
    (h1 : j1 < n) (h2 : j2 < n) (h3 : j3 < n) (e12 : j2 ≠ j1) (e13 : j3 ≠ j1) (e23 : j3 ≠ j2) (x b1 b2 b3 : Bool) :
    pandF n hh (pt i j1 j2 j3 x b1 b2 b3) = (x && xor (xor b1 b2) b3) := by
  have hin : i < n := Nat.lt_of_lt_of_le hi (Nat.le_trans g1 (Nat.le_of_lt h1))
  have e1 : j1 ≠ i := fun e => absurd (e ▸ g1) (Nat.not_le_of_gt hi)
  have e2 : j2 ≠ i := fun e => absurd (e ▸ g2) (Nat.not_le_of_gt hi)
  have e3 : j3 ≠ i := fun e => absurd (e ▸ g3) (Nat.not_le_of_gt hi)
  unfold pandF
  rw [cntB_sw, cntS_sw, cntS_sw, sw_pt _ n i j1 j2 j3 hin h1 h2 h3 e1 e2 e3 e12 e13 e23,
    sw_pt _ n i j1 j2 j3 hin h1 h2 h3 e1 e2 e3 e12 e13 e23, sw_pt _ n i j1 j2 j3 hin h1 h2 h3 e1 e2 e3 e12 e13 e23]
  show xor (xor (b2f (cond x 1 0 + cond b1 1 0 + cond b2 1 0 + cond b3 1 0))
      (b2f (cond x (cond (Nat.blt i hh) 1 0) 0 + cond b1 (cond (Nat.blt j1 hh) 1 0) 0
        + cond b2 (cond (Nat.blt j2 hh) 1 0) 0 + cond b3 (cond (Nat.blt j3 hh) 1 0) 0)))
      (b2f (cond x (cond (!Nat.blt i hh) 1 0) 0 + cond b1 (cond (!Nat.blt j1 hh) 1 0) 0
        + cond b2 (cond (!Nat.blt j2 hh) 1 0) 0 + cond b3 (cond (!Nat.blt j3 hh) 1 0) 0)) = _
  rw [bltT hi, bltF g1, bltF g2, bltF g3]
  cases x <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl

/-- **priv_pand: no gate of a pand circuit has one private left and three private right inputs of weights in
    {1, 2, 4, 5}.** -/
theorem priv_pand (hG : Nat → Nat → Bool) (a : Nat → Nat → Nat) (n hh r : Nat)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => hG g (md 6 (sw (a g) y n))) r y = pandF n hh y)
    (i j1 j2 j3 : Nat) (hi : i < hh) (g1 : hh ≤ j1) (g2 : hh ≤ j2) (g3 : hh ≤ j3)
    (h1 : j1 < n) (h2 : j2 < n) (h3 : j3 < n) (e12 : j2 ≠ j1) (e13 : j3 ≠ j1) (e23 : j3 ≠ j2)
    (g0 : Nat) (hg0 : g0 < r)
    (hz : ∀ g, g < r → g ≠ g0 → a g i = 0 ∧ a g j1 = 0 ∧ a g j2 = 0 ∧ a g j3 = 0)
    (k0 k1 k2 k3 : Nat) (c0 : k0 < 4) (c1 : k1 < 4) (c2 : k2 < 4) (c3 : k3 < 4)
    (w0 : a g0 i = wt k0) (w1 : a g0 j1 = wt k1) (w2 : a g0 j2 = wt k2) (w3 : a g0 j3 = wt k3) : False :=
  priv_gen hG a n r (pandF n hh) hC i j1 j2 j3 (Nat.lt_of_lt_of_le hi (Nat.le_trans g1 (Nat.le_of_lt h1))) h1 h2 h3
    (fun e => absurd (e ▸ g1) (Nat.not_le_of_gt hi)) (fun e => absurd (e ▸ g2) (Nat.not_le_of_gt hi))
    (fun e => absurd (e ▸ g3) (Nat.not_le_of_gt hi)) e12 e13 e23 false
    (fun x b1 b2 b3 => (pand_pt n hh i j1 j2 j3 hi g1 g2 g3 h1 h2 h3 e12 e13 e23 x b1 b2 b3).trans (by cases x <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl))
    g0 hg0 hz k0 k1 k2 k3 c0 c1 c2 c3 w0 w1 w2 w3

end LibAccPrivBlock

#print axioms LibAccPrivBlock.bltT
#print axioms LibAccPrivBlock.bltF
#print axioms LibAccPrivBlock.xs_two
#print axioms LibAccPrivBlock.other_const
#print axioms LibAccPrivBlock.priv_gen
#print axioms LibAccPrivBlock.cntB_sw
#print axioms LibAccPrivBlock.cntS_sw
#print axioms LibAccPrivBlock.pand_pt
#print axioms LibAccPrivBlock.priv_pand
