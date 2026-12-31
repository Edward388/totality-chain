/-
  ym/TimeNum — T45, CL1-b3 (Band0, region of BandP, step 47m-15bb): the scalar form of a box as a sum over the times.
    ring_t   the ring of 2^i points is numbered along the shift
    num      with V numbers for the slice the point y of the slice at the time t has the number V t + y
    form     in these numbers the form G of ym/DblRing is **the form bx of ym/ModeSum**, Σ_t (|g_(t+1) − g_t|² + A(g_t)), where g closes after N + 1 steps with the
             factor c in {1, −1}: the periodic and the antiperiodic box of ym/ScalRat
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.DblRing

namespace TimeNum

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open OrthSys HalfOb RingForm RingMode AddRing RingShift BoxShift DblRing
open NumSys (Nm' nj)
open PivFun (su)
open ModeSum (su_ext su_add su_mul bx)
open BoxPiv (pick pick_t pick_f fin su_blk)

/-- **the times in their order** -/
theorem ring_t : ∀ i, ∃ (N : Nat) (τ : Nat → Pt i) (τ' : Pt i → Nat), N + 1 = nj i 1 ∧ Nm' (ps i) (N + 1) τ τ' ∧ τ 0 = p0 i ∧ τ N = p1 i ∧ ∀ t, t < N → sc i (τ t) = some (τ (t + 1))
  | 0 => ⟨0, fun _ => (), fun _ => 0, rfl, ⟨fun _ => Nat.lt_succ_self 0, fun _ => rfl, fun i h => (Nat.le_antisymm (Nat.le_of_lt_succ h) (Nat.zero_le i)).symm, fun f => by
      show f () = ratR.add (f ()) ratR.zero
      generalize f () = z
      lib_ring⟩, rfl, rfl, fun t h => absurd h (Nat.not_lt_zero t)⟩
  | i + 1 => by
    obtain ⟨N, τ, τ', e, a, b, c, d⟩ := ring_t i
    have q := SiteOrd.nm_cat (Z := Pt (i + 1)) (u := ps (i + 1)) a a Sum.inl Sum.inr (fun z => Sum.casesOn z τ' (fun x => N + 1 + τ' x)) (fun _ => rfl) (fun _ => rfl)
      (fun z => by
        cases z with
        | inl x => exact Or.inl ⟨x, rfl⟩
        | inr x => exact Or.inr ⟨x, rfl⟩) (fun _ => rfl)
    have r1 : ∀ t, t < N + 1 → pick (Sum.inl (τ t)) (Sum.inr (τ (t - (N + 1)))) (Nat.decLt t (N + 1)) = (Sum.inl (τ t) : Sum (Pt i) (Pt i)) := fun t h => pick_t _ _ h _
    have r2 : ∀ k, pick (Sum.inl (τ (N + 1 + k))) (Sum.inr (τ (N + 1 + k - (N + 1)))) (Nat.decLt (N + 1 + k) (N + 1)) = (Sum.inr (τ k) : Sum (Pt i) (Pt i)) := fun k => by
      rw [pick_f _ _ (Nat.not_lt_of_ge (Nat.le_add_right (N + 1) k)), PivCat.sb_ad]
    obtain ⟨kk, q, l1, l2⟩ : ∃ kk : Nat → Pt (i + 1), Nm' (ps (i + 1)) (N + 1 + (N + 1)) kk (fun z => Sum.casesOn z τ' (fun x => N + 1 + τ' x)) ∧ (∀ t, t < N + 1 → kk t = Sum.inl (τ t)) ∧ ∀ k, kk (N + 1 + k) = Sum.inr (τ k) := ⟨_, q, r1, r2⟩
    refine ⟨N + 1 + N, kk, _, ?_, q, (l1 0 (Nat.succ_pos N)).trans (congrArg Sum.inl b), (l2 N).trans (congrArg Sum.inr c), fun t ht => ?_⟩
    · show N + 1 + (N + 1) = nj i 1 + nj i 1
      rw [e]
    · cases Nat.lt_or_ge t (N + 1) with
      | inl l =>
        rw [l1 t l]
        cases Nat.lt_or_ge t N with
        | inl l' =>
          rw [l1 (t + 1) (Nat.succ_lt_succ l')]
          show el (some (Sum.inr (p0 i))) (fun y => some (Sum.inl y)) (sc i (τ t)) = _
          rw [d t l']
          rfl
        | inr l' =>
          have e' : t = N := Nat.le_antisymm (Nat.le_of_lt_succ l) l'
          rw [e', show kk (N + 1) = Sum.inr (τ 0) from l2 0]
          show el (some (Sum.inr (p0 i))) (fun y => some (Sum.inl y)) (sc i (τ N)) = _
          rw [c, sc_p1, b]
          rfl
      | inr l =>
        have e' : N + 1 + (t - (N + 1)) = t := LibNatSub.add_sub_of_le l
        generalize t - (N + 1) = k at e'
        subst e'
        rw [l2 k, show kk (N + 1 + k + 1) = Sum.inr (τ (k + 1)) from l2 (k + 1)]
        show el none (fun y => some (Sum.inr y)) (sc i (τ k)) = _
        rw [d k (Nat.lt_of_add_lt_add_left ht)]
        rfl

theorem qq {A B A' B' : Q} (a : A = A') (b : B = B') : ratR.mul (ratR.add A (ratR.neg B)) (ratR.add A (ratR.neg B)) = ratR.mul (ratR.add A' (ratR.neg B')) (ratR.add A' (ratR.neg B')) := by rw [a, b]

theorem qs {A A' : Q} (a : A = A') : ratR.mul A A = ratR.mul A' A' := by rw [a]

/-- the form sees only the values -/
theorem en_ex {Y : Type} {s : (Y → Q) → Q} (hs : Sm s) (U : Nat → (Sum Y Y → Q) → Sum Y Y → Q) (hU : ∀ d, Ln (U d)) (n : Nat) (f g : Sum Y Y → Q) (h : ∀ k, f k = g k) : en s U n f = en s U n g :=
  su_ext n _ _ (fun d _ => (sm_d hs hs).ex _ _ (fun k => by rw [(hU d).ex f g h k, h k]))

section
variable {Y : Type} {s : (Y → Q) → Q} (hs : Sm s) (i N V : Nat) (τ : Nat → Pt i) (τ' : Pt i → Nat) (κ : Nat → Sum Y Y) (κ' : Sum Y Y → Nat)
  (hτ : Nm' (ps i) (N + 1) τ τ') (hN : Nm' (sd s s) V κ κ')

/-- the number of a point -/
def Kt (z : Sum (Pt i × Y) (Pt i × Y)) : Nat := V * τ' (k1' z).1 + κ' (k1' z).2

theorem kt_v (x : Pt i) (l : Sum Y Y) : Kt i V τ' κ' (k1 (x, l)) = V * τ' x + κ' l := by
  unfold Kt
  rw [k1b]

include hτ hN in
theorem kt_n (t y : Nat) (ht : t < N + 1) (hy : y < V) : Kt i V τ' κ' (k1 (τ t, κ y)) = V * t + y := by
  rw [kt_v, hτ.2.2.1 t ht, hN.2.2.1 y hy]

include hτ hN in
/-- a sum over the box -/
theorem sum_t (g : Sum (Pt i × Y) (Pt i × Y) → Q) : sd (sp (ps i) s) (sp (ps i) s) g = su (N + 1) (fun t => su V (fun y => g (k1 (τ t, κ y)))) := by
  rw [w1 (ps_sm i), hτ.2.2.2]
  exact su_ext (N + 1) _ _ (fun t _ => hN.2.2.2 _)

include hs hτ hN in
/-- **the numbers V t + y** -/
theorem num : ∃ K, Nm' (sd (sp (ps i) s) (sp (ps i) s)) (V * (N + 1)) K (Kt i V τ' κ') := by
  obtain ⟨K, hK⟩ := fin (k1 (τ 0, κ 0)) (fun k z => Kt i V τ' κ' z = k) (V * (N + 1)) (fun k hk => by
    obtain ⟨t, y, ht, hy, e⟩ := GaugeLow.split_n V (N + 1) k hk
    exact ⟨k1 (τ t, κ y), (kt_n i N V τ τ' κ κ' hτ hN t y ht hy).trans e.symm⟩)
  have lt : ∀ z, Kt i V τ' κ' z < V * (N + 1) := fun z => GaugeLow.idx (hτ.1 _) (hN.1 _)
  have inj : ∀ z w, Kt i V τ' κ' z = Kt i V τ' κ' w → z = w := fun z w e => by
    obtain ⟨e1, e2⟩ := TreeLink.dm_u V _ _ _ _ (hN.1 _) (hN.1 _) e
    have a := congrArg τ e1
    have b := congrArg κ e2
    rw [hτ.2.1, hτ.2.1] at a
    rw [hN.2.1, hN.2.1] at b
    rw [← k1a z, ← k1a w]
    exact congrArg k1 (Prod.ext a b)
  have kk : ∀ z, K (Kt i V τ' κ' z) = z := fun z => inj _ _ (hK _ (lt z))
  refine ⟨K, lt, kk, fun k hk => hK k hk, fun g => ?_⟩
  rw [sum_t i N V τ τ' κ κ' hτ hN g, su_blk]
  refine su_ext (N + 1) _ _ (fun t ht => su_ext V _ _ (fun y hy => ?_))
  rw [← kt_n i N V τ τ' κ κ' hτ hN t y ht hy, kk]

include hs hτ hN in
/-- **the form as a sum over the times** -/
theorem form (h0 : τ 0 = p0 i) (h1 : τ N = p1 i) (h2 : ∀ t, t < N → sc i (τ t) = some (τ (t + 1))) (U : Nat → (Sum Y Y → Q) → Sum Y Y → Q) (hU : ∀ d, Ln (U d)) (n : Nat) (μ c : Q)
    (A : (Nat → Q) → Q) (hA : ∀ g, A g = ratR.add (en s U n (fun x => g (κ' x))) (ratR.mul μ (su V (fun y => ratR.mul (g y) (g y)))))
    (f : Nat → Q) (g : Nat → Nat → Q) (hg : ∀ t, t < N + 1 → g t = fun y => f (V * t + y)) (hc : ∀ y, g (N + 1) y = ratR.mul c (f (V * 0 + y))) :
    G s i c ratR.zero U n μ (fun z => f (Kt i V τ' κ' z)) = bx V A g N := by
  have hr := ps_sm i
  have va : ∀ t y, t < N + 1 → y < V → f (Kt i V τ' κ' (k1 (τ t, κ y))) = g t y := fun t y ht hy => by rw [kt_n i N V τ τ' κ κ' hτ hN t y ht hy, hg t ht]
  -- the time
  have vb : ∀ t y, t < N + 1 → y < V → tB (Us i c ratR.zero) (fun z => f (Kt i V τ' κ' z)) (k1 (τ t, κ y)) = g (t + 1) y := fun t y ht hy => by
    refine (cb i c ratR.zero (fun z => f (Kt i V τ' κ' z)) (τ t) (κ y)).trans ?_
    cases Nat.lt_or_ge t N with
    | inl l =>
      rw [h2 t l]
      exact va (t + 1) y (Nat.succ_lt_succ l) hy
    | inr l =>
      have e : t = N := Nat.le_antisymm (Nat.le_of_lt_succ ht) l
      rw [e, h1, sc_p1, hc, ← h0]
      show ratR.add (ratR.mul c (f (Kt i V τ' κ' (k1 (τ 0, κ y))))) (ratR.mul ratR.zero (Ji (a1 (fun z => f (Kt i V τ' κ' z)) (τ 0)) (κ y))) = _
      rw [kt_n i N V τ τ' κ κ' hτ hN 0 y (Nat.succ_pos N) hy]
      generalize Ji (a1 (fun z => f (Kt i V τ' κ' z)) (τ 0)) (κ y) = w
      generalize f (V * 0 + y) = w'
      lib_ring
  have e1 : Fd (sp (ps i) s) (tB (Us i c ratR.zero)) (fun z => f (Kt i V τ' κ' z)) = su (N + 1) (fun t => su V (fun y => ratR.mul (ratR.add (g (t + 1) y) (ratR.neg (g t y))) (ratR.add (g (t + 1) y) (ratR.neg (g t y))))) :=
    (sum_t i N V τ τ' κ κ' hτ hN _).trans (su_ext (N + 1) _ _ (fun t ht => su_ext V _ _ (fun y hy => qq (vb t y ht hy) (va t y ht hy))))
  have e2 : su n (fun d => Fd (sp (ps i) s) (tA (U d)) (fun z => f (Kt i V τ' κ' z))) = su (N + 1) (fun t => en s U n (fun x => g t (κ' x))) := by
    rw [su_ext n _ (fun d => ps i (fun x => Fd s (U d) (a1 (fun z => f (Kt i V τ' κ' z)) x))) (fun d _ => fd_A hr hs (U d) _), ← s_su hr (fun x d => Fd s (U d) (a1 (fun z => f (Kt i V τ' κ' z)) x)) n, hτ.2.2.2]
    refine su_ext (N + 1) _ _ (fun t ht => en_ex hs U hU n _ _ (fun k => ?_))
    show f (Kt i V τ' κ' (k1 (τ t, k))) = _
    rw [kt_v, hτ.2.2.1 t ht, hg t ht]
  have e3 : sd (sp (ps i) s) (sp (ps i) s) (fun k => ratR.mul (f (Kt i V τ' κ' k)) (f (Kt i V τ' κ' k))) = su (N + 1) (fun t => su V (fun y => ratR.mul (g t y) (g t y))) :=
    (sum_t i N V τ τ' κ κ' hτ hN _).trans (su_ext (N + 1) _ _ (fun t ht => su_ext V _ _ (fun y hy => qs (va t y ht hy))))
  unfold G en
  rw [su_0]
  show ratR.add (ratR.add (su n (fun d => Fd (sp (ps i) s) (tA (U d)) (fun z => f (Kt i V τ' κ' z)))) (Fd (sp (ps i) s) (tB (Us i c ratR.zero)) (fun z => f (Kt i V τ' κ' z)))) (ratR.mul μ (sd (sp (ps i) s) (sp (ps i) s) (fun k => ratR.mul (f (Kt i V τ' κ' k)) (f (Kt i V τ' κ' k))))) = _
  rw [e1, e2, e3, ← su_mul, ← su_add, ← su_add]
  unfold bx
  refine su_ext (N + 1) _ _ (fun t _ => ?_)
  rw [hA (g t)]
  show ratR.add (ratR.add (en s U n (fun x => g t (κ' x))) (su V (fun y => ratR.mul (ratR.add (g (t + 1) y) (ratR.neg (g t y))) (ratR.add (g (t + 1) y) (ratR.neg (g t y)))))) (ratR.mul μ (su V (fun y => ratR.mul (g t y) (g t y)))) =
    ratR.add (su V (fun y => ratR.mul (ratR.add (g (t + 1) y) (ratR.neg (g t y))) (ratR.add (g (t + 1) y) (ratR.neg (g t y))))) (ratR.add (en s U n (fun x => g t (κ' x))) (ratR.mul μ (su V (fun y => ratR.mul (g t y) (g t y)))))
  generalize en s U n (fun x => g t (κ' x)) = x1
  generalize su V (fun y => ratR.mul (ratR.add (g (t + 1) y) (ratR.neg (g t y))) (ratR.add (g (t + 1) y) (ratR.neg (g t y)))) = x2
  generalize su V (fun y => ratR.mul (g t y) (g t y)) = x3
  lib_ring
end

end TimeNum
#print axioms TimeNum.ring_t
#print axioms TimeNum.en_ex
#print axioms TimeNum.kt_v
#print axioms TimeNum.kt_n
#print axioms TimeNum.sum_t
#print axioms TimeNum.num
#print axioms TimeNum.form
#print axioms TimeNum.qq
#print axioms TimeNum.qs
