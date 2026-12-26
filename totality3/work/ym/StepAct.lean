/-
  ym/StepAct — T45, CL1-b3, step 4b, route 3, step 3-4c: the actions of the time steps add up to the action of the box.
  The box has the sides L1, L2, L3, n + 1, L = (L1, L2, L3).  The step at the time j has the spatial plaquettes of the slices j and j + 1 with weight g each and the
  time plaquettes between them with weight 2 g; ε j is a set of links of the slice whose time plaquettes get the sign −1.
    sg4        the signs of the plaquettes of the box
    Yj         the action of the step at the time j as a function of the link variables of the box
    sum_rev, sum_cyc   the sum over the steps in the order of ym/TimeLay, and the invariance of a sum around the circle
    step_act   **Σ_k Yj (n − k) = the action of the box at the coupling 2 g**
  Lean 4 core only, no axioms.
-/
import ym.GBox
import ym.BoxKer

namespace StepAct

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing SliceKer LatKer GBox BoxKer
open TwistGap UnitAct IntStar PlaqW
open TwistBox (St inc inc_lt rg rg_lt fm mem_fm pls)
open LinkSign (sgB)
open ExpProdE (sumR sumR_split)

/-! ## sums over the circle -/

theorem sum_rev : ∀ (n : Nat) (a h : Nat → Q), (∀ k j, k + j = n → a k = h j) → sumR ratR a (n + 1) = ss h (rg (n + 1))
  | 0, a, h, e => by
    show ratR.add ratR.zero (a 0) = ratR.add (h 0) ratR.zero
    rw [e 0 0 rfl]
    lib_ring
  | n + 1, a, h, e => by
    rw [sumR_split, sum_rev n (fun k => a (k + 1)) h (fun k j q => e (k + 1) j (by
      rw [show k + 1 + j = k + j + 1 by lib_nat, q])), e 0 (n + 1) (Nat.zero_add _)]
    rfl

theorem ss_succ (h : Nat → Q) : ∀ n, ratR.add (ss (fun j => h (j + 1)) (rg n)) (h 0) = ss h (rg (n + 1))
  | 0 => by
    show ratR.add ratR.zero (h 0) = ratR.add (h 0) ratR.zero
    lib_ring
  | n + 1 => by
    show ratR.add (ratR.add (h (n + 1)) (ss (fun j => h (j + 1)) (rg n))) (h 0) = ratR.add (h (n + 1)) (ss h (rg (n + 1)))
    rw [← ss_succ h n]
    lib_ring

theorem inc_lo (n j : Nat) (h : j < n) : inc (n + 1) j = j + 1 := by
  unfold inc
  rw [if_neg (fun e => by
    have e' : j = n := Nat.succ.inj e
    rw [e'] at h
    exact Nat.lt_irrefl _ h)]

theorem inc_top (n : Nat) : inc (n + 1) n = 0 := by
  unfold inc
  rw [if_pos rfl]

theorem sum_cyc (h : Nat → Q) (n : Nat) : ss (fun j => h (inc (n + 1) j)) (rg (n + 1)) = ss h (rg (n + 1)) := by
  show ratR.add (h (inc (n + 1) n)) (ss (fun j => h (inc (n + 1) j)) (rg n)) = _
  rw [inc_top, ss_ext _ (fun j => h (j + 1)) (rg n) (fun j hj => by rw [inc_lo n j (rg_lt n j hj)]), ← ss_succ h n]
  lib_ring

/-! ## the slices of the box -/

def z4 (z : Tr) (j : Nat) : St := (z.1, z.2.1, z.2.2, j)

theorem st3 (L : Tr) (f : Tr → Q) : ss f (sts3 L) = ss (fun a => ss (fun b => ss (fun c => f (a, b, c)) (rg L.2.2)) (rg L.2.1)) (rg L.1) := by
  unfold sts3
  rw [ss_fm]
  refine ss_ext _ _ _ (fun a _ => ?_)
  rw [ss_fm]
  refine ss_ext _ _ _ (fun b _ => ?_)
  rw [ss_fm]
  exact ss_ext _ _ _ (fun c _ => ss_one f _)

/-- the sites of the box, slice by slice -/
theorem st_time (L : Tr) (T : Nat) (f : St → Q) : ss f (stG (L.1, L.2.1, L.2.2, T)) = ss (fun j => ss (fun z => f (z4 z j)) (sts3 L)) (rg T) := by
  rw [← ss_comm (fun z j => f (z4 z j)) (sts3 L) (rg T), st3, ss_st]
  rfl

theorem nx3 (L : Tr) (T : Nat) (z : Tr) (j : Nat) : ∀ μ, μ < 3 → nx (L.1, L.2.1, L.2.2, T) (z4 z j) μ = z4 (up3 L z μ) j
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | n + 3, h => absurd h (Nat.not_lt_of_le (Nat.le_add_left 3 n))

section
variable (L : Tr) (n : Nat) (g : Q) (σ : Tr → Nat × Nat → Q) (ε : Nat → Nat → Bool)

/-- the signs of the plaquettes of the box -/
def sg4 (z : St) (p : Nat × Nat) : Q := cond (Nat.beq p.2 3) (sgB (ε z.2.2.2 (li L (z.1, z.2.1, z.2.2.1) p.1))) (σ (z.1, z.2.1, z.2.2.1) p)

abbrev bx : St := (L.1, L.2.1, L.2.2, n + 1)

/-- the spatial plaquettes of the slice j -/
def SPj (u : St → Nat → H4 Q) (j : Nat) : Q := ss (fun z => ss (fun p => ratR.mul (ratR.mul g (σ z p)) (pl (bx L n) u (z4 z j) p.1 p.2)) pl3) (sts3 L)

/-- the time plaquettes between the slices j and j + 1 -/
def STj (u : St → Nat → H4 Q) (j : Nat) : Q :=
  ss (fun z => ss (fun μ => ratR.mul (ratR.mul g (ratR.add ratR.one ratR.one)) (ratR.mul (sgB (ε j (li L z μ))) (pl (bx L n) u (z4 z j) μ 3))) (rg 3)) (sts3 L)

/-- the action of the step at the time j -/
def Yj (u : St → Nat → H4 Q) (j : Nat) : Q := ratR.add (SPj L n g σ u j) (ratR.add (SPj L n g σ u (inc (n + 1) j)) (STj L n g ε u j))

/-- the six planes of a site -/
theorem site6 (u : St → Nat → H4 Q) (z : Tr) (j : Nat) :
    ss (pt (bx L n) (sg4 L σ ε) (ratR.mul g (ratR.add ratR.one ratR.one)) u (z4 z j)) pls =
      ratR.add (ratR.add (ss (fun p => ratR.mul (ratR.mul g (σ z p)) (pl (bx L n) u (z4 z j) p.1 p.2)) pl3) (ss (fun p => ratR.mul (ratR.mul g (σ z p)) (pl (bx L n) u (z4 z j) p.1 p.2)) pl3))
        (ss (fun μ => ratR.mul (ratR.mul g (ratR.add ratR.one ratR.one)) (ratR.mul (sgB (ε j (li L z μ))) (pl (bx L n) u (z4 z j) μ 3))) (rg 3)) := by
  show ratR.add (ratR.mul (ratR.mul (ratR.mul g (ratR.add ratR.one ratR.one)) (σ z (0, 1))) (pl (bx L n) u (z4 z j) 0 1))
    (ratR.add (ratR.mul (ratR.mul (ratR.mul g (ratR.add ratR.one ratR.one)) (σ z (0, 2))) (pl (bx L n) u (z4 z j) 0 2))
    (ratR.add (ratR.mul (ratR.mul (ratR.mul g (ratR.add ratR.one ratR.one)) (sgB (ε j (li L z 0)))) (pl (bx L n) u (z4 z j) 0 3))
    (ratR.add (ratR.mul (ratR.mul (ratR.mul g (ratR.add ratR.one ratR.one)) (σ z (1, 2))) (pl (bx L n) u (z4 z j) 1 2))
    (ratR.add (ratR.mul (ratR.mul (ratR.mul g (ratR.add ratR.one ratR.one)) (sgB (ε j (li L z 1)))) (pl (bx L n) u (z4 z j) 1 3))
    (ratR.add (ratR.mul (ratR.mul (ratR.mul g (ratR.add ratR.one ratR.one)) (sgB (ε j (li L z 2)))) (pl (bx L n) u (z4 z j) 2 3)) ratR.zero))))) =
    ratR.add (ratR.add
      (ratR.add (ratR.mul (ratR.mul g (σ z (0, 1))) (pl (bx L n) u (z4 z j) 0 1)) (ratR.add (ratR.mul (ratR.mul g (σ z (0, 2))) (pl (bx L n) u (z4 z j) 0 2))
        (ratR.add (ratR.mul (ratR.mul g (σ z (1, 2))) (pl (bx L n) u (z4 z j) 1 2)) ratR.zero)))
      (ratR.add (ratR.mul (ratR.mul g (σ z (0, 1))) (pl (bx L n) u (z4 z j) 0 1)) (ratR.add (ratR.mul (ratR.mul g (σ z (0, 2))) (pl (bx L n) u (z4 z j) 0 2))
        (ratR.add (ratR.mul (ratR.mul g (σ z (1, 2))) (pl (bx L n) u (z4 z j) 1 2)) ratR.zero))))
      (ratR.add (ratR.mul (ratR.mul g (ratR.add ratR.one ratR.one)) (ratR.mul (sgB (ε j (li L z 2))) (pl (bx L n) u (z4 z j) 2 3)))
        (ratR.add (ratR.mul (ratR.mul g (ratR.add ratR.one ratR.one)) (ratR.mul (sgB (ε j (li L z 1))) (pl (bx L n) u (z4 z j) 1 3)))
        (ratR.add (ratR.mul (ratR.mul g (ratR.add ratR.one ratR.one)) (ratR.mul (sgB (ε j (li L z 0))) (pl (bx L n) u (z4 z j) 0 3))) ratR.zero)))
  generalize pl (bx L n) u (z4 z j) 0 1 = a1
  generalize pl (bx L n) u (z4 z j) 0 2 = a2
  generalize pl (bx L n) u (z4 z j) 0 3 = a3
  generalize pl (bx L n) u (z4 z j) 1 2 = a4
  generalize pl (bx L n) u (z4 z j) 1 3 = a5
  generalize pl (bx L n) u (z4 z j) 2 3 = a6
  generalize σ z (0, 1) = s1
  generalize σ z (0, 2) = s2
  generalize σ z (1, 2) = s4
  generalize sgB (ε j (li L z 0)) = s3
  generalize sgB (ε j (li L z 1)) = s5
  generalize sgB (ε j (li L z 2)) = s6
  lib_ring

/-- **the steps add up to the box** -/
theorem step_act (u : St → Nat → H4 Q) (a : Nat → Q) (h : ∀ k j, k + j = n → a k = Yj L n g σ ε u j) :
    sumR ratR a (n + 1) = Act (bx L n) (sg4 L σ ε) (ratR.mul g (ratR.add ratR.one ratR.one)) u := by
  rw [sum_rev n a (Yj L n g σ ε u) h]
  unfold Act
  rw [st_time L (n + 1)]
  have e1 : ss (Yj L n g σ ε u) (rg (n + 1)) =
      ratR.add (ss (SPj L n g σ u) (rg (n + 1))) (ratR.add (ss (SPj L n g σ u) (rg (n + 1))) (ss (STj L n g ε u) (rg (n + 1)))) := by
    refine (ss_add (SPj L n g σ u) (fun j => ratR.add (SPj L n g σ u (inc (n + 1) j)) (STj L n g ε u j)) (rg (n + 1))).trans ?_
    rw [ss_add (fun j => SPj L n g σ u (inc (n + 1) j)) (STj L n g ε u) (rg (n + 1)), sum_cyc]
  have e2 : ss (fun j => ss (fun z => ss (pt (bx L n) (sg4 L σ ε) (ratR.mul g (ratR.add ratR.one ratR.one)) u (z4 z j)) pls) (sts3 L)) (rg (n + 1)) =
      ss (fun j => ratR.add (ratR.add (SPj L n g σ u j) (SPj L n g σ u j)) (STj L n g ε u j)) (rg (n + 1)) := ss_ext _ _ _ (fun j _ => by
    rw [ss_ext _ _ (sts3 L) (fun z _ => site6 L n g σ ε u z j), ss_add, ss_add]
    rfl)
  rw [e1, e2, ss_add, ss_add]
  generalize ss (SPj L n g σ u) (rg (n + 1)) = p
  generalize ss (STj L n g ε u) (rg (n + 1)) = q
  lib_ring

/-! ## the lists of ym/BoxKer -/

/-- the spatial plaquettes of a slice whose link variables are those of the box at the time j -/
theorem sp_eq (u : St → Nat → H4 Q) (j : Nat) (f : Nat → H4 Q) (h : ∀ z μ, In L z → μ < 3 → f (li L z μ) = u (z4 z j) μ) :
    ss (tm g f) (Ps L σ) = SPj L n g σ u j := by
  unfold Ps SPj
  rw [ss_fm]
  refine ss_ext _ _ _ (fun z hz => ?_)
  rw [ss_fm]
  refine ss_ext _ _ _ (fun p hp => ?_)
  rw [ss_one]
  have a := sts3_in L z hz
  have b : p.1 < 3 ∧ p.2 < 3 := pl3_all (fun p => p.1 < 3 ∧ p.2 < 3) ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ p hp
  show ratR.mul (ratR.mul g (σ z p)) (re4 (f (li L z p.1)) (f (li L (up3 L z p.1) p.2)) (f (li L (up3 L z p.2) p.1)) (f (li L z p.2))) = _
  unfold pl
  rw [h z p.1 a b.1, h _ p.2 (up3_in L z a _) b.2, h _ p.1 (up3_in L z a _) b.1, h z p.2 a b.2, nx3 L (n + 1) z j p.1 b.1, nx3 L (n + 1) z j p.2 b.2]

/-- the time plaquettes; x, y are the slices j and j + 1 and t the time links at j -/
theorem st_eq (u : St → Nat → H4 Q) (j : Nat) (t x y : Cf) (hx : ∀ z μ, In L z → μ < 3 → lq x (li L z μ) = u (z4 z j) μ)
    (hy : ∀ z μ, In L z → μ < 3 → lq y (li L z μ) = u (z4 z (inc (n + 1) j)) μ) (ht : ∀ z, In L z → lq t (si L z) = u (z4 z j) 3) :
    ss (fun τ => ratR.mul (ratR.mul g (ratR.add ratR.one ratR.one)) (ratR.mul (sgB (ε j τ.1)) (re4 (lq x τ.1) (lq t τ.2.2) (lq y τ.1) (lq t τ.2.1)))) (Ts L) = STj L n g ε u j := by
  unfold Ts STj
  rw [ss_fm]
  refine ss_ext _ _ _ (fun z hz => ?_)
  rw [ss_fm]
  refine ss_ext _ _ _ (fun μ hμ => ?_)
  rw [ss_one]
  have a := sts3_in L z hz
  have b := rg_lt 3 μ hμ
  show ratR.mul (ratR.mul g (ratR.add ratR.one ratR.one)) (ratR.mul (sgB (ε j (li L z μ))) (re4 (lq x (li L z μ)) (lq t (si L (up3 L z μ))) (lq y (li L z μ)) (lq t (si L z)))) = _
  unfold pl
  rw [hx z μ a b, hy z μ a b, ht z a, ht _ (up3_in L z a μ), nx3 L (n + 1) z j μ b]
  rfl

end

end StepAct

#print axioms StepAct.sum_rev
#print axioms StepAct.sum_cyc
#print axioms StepAct.site6
#print axioms StepAct.step_act
#print axioms StepAct.sp_eq
#print axioms StepAct.st_eq
