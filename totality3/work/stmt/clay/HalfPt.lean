/-
  stmt/clay/HalfPt — T45C-b5c: the half-angle point of a point of the unit circle.
  For reals c, s with c² + s² = 1 and 1 + c ≥ m > 0, the unit vector (c', s') of (1 + c, s) (stmt/clay/Normalize,
  r c' = 1 + c, r s' = s, c'² + s'² = 1, c' ≥ 0, r ≥ m/2) satisfies the double-angle relations
      c'² − s'² = c,   2 c' s' = s     (as reals; half_pt)
  proved by cancelling r² (cancel, div_bound) from the exact identities
      r²(c'² − s'² − c) = (1 − c) D1 (r c' + A) − (1 + c) D2 (r s' + s) − (1 + c) D4 + r² c D3,
      r²(2 c' s' − s) = 2 (D1 r s' + A D2) − s D1 (r c' + A) − s D2 (r s' + s) − s D4 + r² s D3
  with A = 1 + c, D1 = r c' − A, D2 = r s' − s, D3 = c'² + s'² − 1, D4 = c² + s² − 1 (all → 0).
  Lean 4 core only, no axioms.
-/
import stmt.clay.RMAlg

namespace Open.YangMillsC.HalfPt

open LibRat Open.YangMills Open.YangMillsC DetChain LibRing LibCS LibGron LibCauchy Open.YangMillsC.CSBound
  Open.YangMillsC.Bisect Open.YangMillsC.AngleR Open.YangMillsC.Normalize Open.YangMillsC.RMAlg

local notation "Cl" => LibCauchy.Close LibRat.ratR LibRat.ratPos
local notation "Le" => LibGron.le LibRat.ratR LibRat.ratPos

def z0 : RS := fun _ => ratR.zero

theorem cz : RCauchy z0 := cauchy_const ratR ratPos ratR.zero

/-- P → anything, D → 0 ⇒ P D → 0 -/
theorem zmul {P D : RS} (hP : RCauchy P) (hD : REq D z0) : REq (fun n => ratR.mul (P n) (D n)) z0 :=
  eqv_trans ratR ratPos ratOF (eM hP cz (eqv_refl ratR ratPos P) hD) (eqv_ev ⟨0, fun n _ => by
    show ratR.mul (P n) ratR.zero = ratR.zero; lib_ring⟩)

theorem zadd {x y : RS} (hx : REq x z0) (hy : REq y z0) : REq (fun n => ratR.add (x n) (y n)) z0 :=
  eqv_trans ratR ratPos ratOF (eA hx hy) (eqv_ev ⟨0, fun n _ => by show ratR.add ratR.zero ratR.zero = ratR.zero; lib_ring⟩)

theorem zneg {x : RS} (hx : REq x z0) : REq (fun n => ratR.neg (x n)) z0 :=
  eqv_trans ratR ratPos ratOF (eN hx) (eqv_ev ⟨0, fun n _ => by show ratR.neg ratR.zero = ratR.zero; lib_ring⟩)

/-- x ≈ y ⇒ x − y → 0 -/
theorem zsub {x y : RS} (h : REq x y) : REq (fun n => sub ratR (x n) (y n)) z0 :=
  eqv_trans ratR ratPos ratOF (eS h (eqv_refl ratR ratPos y)) (eqv_ev ⟨0, fun n _ => by
    show sub ratR (y n) (y n) = ratR.zero; unfold sub; lib_ring⟩)

/-- x − y → 0 ⇒ x ≈ y -/
theorem of_zsub {x y : RS} (h : REq (fun n => sub ratR (x n) (y n)) z0) : REq x y := fun e he => by
  obtain ⟨N, hN⟩ := h e he
  exact ⟨N, fun n hn => close_of_sub ratR ratPos (hN n hn)⟩

/-- |w d| ≤ e m, w ≥ m > 0 ⇒ |d| ≤ e -/
theorem div_bound {d w m e : Q} (hm : PosE ratR ratPos m) (he : ratPos.nn e) (hw : Le m w)
    (h : Cl (ratR.mul e m) (ratR.mul w d) ratR.zero) : Cl e d ratR.zero := by
  have hw' : ratPos.nn (sub ratR w m) := hw
  have i := ratOF.mul_inv m hm.2
  have im : ratPos.nn (ratOF.inv m) := LibOF.nn_inv ratR ratPos ratOF m hm.1 hm.2
  have h1 : ratPos.nn (sub ratR (ratR.mul e m) (sub ratR (ratR.mul w d) ratR.zero)) := h.1
  have h2 : ratPos.nn (sub ratR (ratR.mul e m) (sub ratR ratR.zero (ratR.mul w d))) := h.2
  have key : ∀ t : Q, t = ratR.mul (ratOF.inv m) (ratR.mul t m) := fun t => by
    calc t = ratR.mul t (ratR.mul m (ratOF.inv m)) := by rw [i]; lib_ring
      _ = _ := by lib_ring
  cases hs : sgnB d with
  | true =>
    have q := sgnB_t _ hs
    constructor
    · show ratPos.nn (sub ratR e (sub ratR d ratR.zero))
      rw [key (sub ratR e (sub ratR d ratR.zero)),
        show ratR.mul (sub ratR e (sub ratR d ratR.zero)) m =
          ratR.add (sub ratR (ratR.mul e m) (sub ratR (ratR.mul w d) ratR.zero)) (ratR.mul d (sub ratR w m)) by
          unfold sub; lib_ring]
      exact ratPos.nn_mul _ _ im (ratPos.nn_add _ _ h1 (ratPos.nn_mul _ _ q hw'))
    · show ratPos.nn (sub ratR e (sub ratR ratR.zero d))
      rw [show sub ratR e (sub ratR ratR.zero d) = ratR.add e d by unfold sub; lib_ring]
      exact ratPos.nn_add _ _ he q
  | false =>
    have q := sgnB_f _ hs
    constructor
    · show ratPos.nn (sub ratR e (sub ratR d ratR.zero))
      rw [show sub ratR e (sub ratR d ratR.zero) = ratR.add e (ratR.neg d) by unfold sub; lib_ring]
      exact ratPos.nn_add _ _ he q
    · show ratPos.nn (sub ratR e (sub ratR ratR.zero d))
      rw [key (sub ratR e (sub ratR ratR.zero d)),
        show ratR.mul (sub ratR e (sub ratR ratR.zero d)) m =
          ratR.add (sub ratR (ratR.mul e m) (sub ratR ratR.zero (ratR.mul w d))) (ratR.mul (ratR.neg d) (sub ratR w m)) by
          unfold sub; lib_ring]
      exact ratPos.nn_mul _ _ im (ratPos.nn_add _ _ h2 (ratPos.nn_mul _ _ q hw'))

/-- **cancel a factor bounded below** -/
theorem cancel {w u v : RS} {m : Q} (hm : PosE ratR ratPos m) (hw : ∃ N, ∀ n, N ≤ n → Le m (w n))
    (h : REq (fun n => ratR.mul (w n) (u n)) (fun n => ratR.mul (w n) (v n))) : REq u v := by
  intro e he
  obtain ⟨N0, h0⟩ := hw
  obtain ⟨N1, h1⟩ := h _ (pos_mul he hm)
  refine ⟨N0 + N1, fun n hn => ?_⟩
  have c := close_sub ratR ratPos (h1 n (le_r hn))
  rw [show sub ratR (ratR.mul (w n) (u n)) (ratR.mul (w n) (v n)) = ratR.mul (w n) (sub ratR (u n) (v n)) by
    unfold sub; lib_ring] at c
  exact close_of_sub ratR ratPos (div_bound hm he.1 (h0 n (le_l hn)) c)

theorem sq_low {r : RS} {M : Q} (hM : ratPos.nn M) (h : ∃ N, ∀ n, N ≤ n → Le M (r n)) :
    ∃ N, ∀ n, N ≤ n → Le (ratR.mul M M) (ratR.mul (r n) (r n)) := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, fun n hn => ?_⟩
  have g : ratPos.nn (sub ratR (r n) M) := hN n hn
  show ratPos.nn (sub ratR (ratR.mul (r n) (r n)) (ratR.mul M M))
  rw [show sub ratR (ratR.mul (r n) (r n)) (ratR.mul M M) =
    ratR.mul (sub ratR (r n) M) (ratR.add (sub ratR (r n) M) (ratR.add M M)) by unfold sub; lib_ring]
  exact ratPos.nn_mul _ _ g (ratPos.nn_add _ _ g (ratPos.nn_add _ _ hM hM))

def one1 : RS := fun _ => ratR.one

theorem c1 : RCauchy one1 := cauchy_const ratR ratPos ratR.one

/-- **the half-angle point** -/
theorem half_pt (c s : RS) (hc : RCauchy c) (hs : RCauchy s)
    (hcs : REq (fun n => ratR.add (ratR.mul (c n) (c n)) (ratR.mul (s n) (s n))) (fun _ => ratR.one))
    {m : Q} (hm : PosE ratR ratPos m) (hlow : ∃ N, ∀ n, N ≤ n → Le m (ratR.add ratR.one (c n))) :
    ∃ r c' s' : RS, RCauchy r ∧ RCauchy c' ∧ RCauchy s' ∧
      REq (fun n => ratR.add (ratR.mul (c' n) (c' n)) (ratR.mul (s' n) (s' n))) (fun _ => ratR.one) ∧
      (∃ N, ∀ n, N ≤ n → ratPos.nn (c' n)) ∧
      REq (fun n => sub ratR (ratR.mul (c' n) (c' n)) (ratR.mul (s' n) (s' n))) c ∧
      REq (fun n => ratR.mul (LibCauchy.two ratR) (ratR.mul (c' n) (s' n))) s ∧
      REq (fun n => ratR.mul (r n) (s' n)) s ∧
      REq (fun n => ratR.mul (r n) (r n)) (fun n => ratR.mul (LibCauchy.two ratR) (ratR.add ratR.one (c n))) ∧
      (∃ N, ∀ n, N ≤ n → Le (ratR.mul m hf) (r n)) := by
  have hA : RCauchy (fun n => ratR.add ratR.one (c n)) := cA c1 hc
  obtain ⟨r, c', s', hr, hc', hs', hu, hrc, hrs, hpos, hrlow⟩ := normalize _ s hA hs hm hlow
  have D1 := zsub hrc
  have D2 := zsub hrs
  have D3 := zsub hu
  have D4 := zsub hcs
  have hx : RCauchy (fun n => ratR.mul (r n) (c' n)) := cM hr hc'
  have hy : RCauchy (fun n => ratR.mul (r n) (s' n)) := cM hr hs'
  have hr2 : RCauchy (fun n => ratR.mul (r n) (r n)) := cM hr hr
  have hM : PosE ratR ratPos (ratR.mul m hf) := pos_mul hm ⟨nn_hf, fun h => absurd (congrArg Q.num h) (by decide)⟩
  have hM2 : PosE ratR ratPos (ratR.mul (ratR.mul m hf) (ratR.mul m hf)) := pos_mul hM hM
  have hr2low := sq_low hM.1 hrlow
  have k2 : RCauchy (fun _ => LibCauchy.two ratR) := cauchy_const ratR ratPos _
  refine ⟨r, c', s', hr, hc', hs', hu, hpos, ?_, ?_, hrs, ?_, hrlow⟩
  · -- c'² − s'² = c
    have Z := zadd (zadd (zadd
      (zmul (cM (cS' c1 hc) (cA hx hA)) D1)
      (zneg (zmul (cM hA (cA hy hs)) D2)))
      (zneg (zmul hA D4)))
      (zmul (cM hr2 hc) D3)
    have Z' : REq (fun n => ratR.mul (ratR.mul (r n) (r n))
        (sub ratR (sub ratR (ratR.mul (c' n) (c' n)) (ratR.mul (s' n) (s' n))) (c n))) z0 :=
      eqv_trans ratR ratPos ratOF (eqv_ev ⟨0, fun n _ => by (try dsimp only); (try unfold one1); unfold sub; lib_ring⟩) Z
    apply cancel hM2 hr2low
    apply of_zsub
    exact eqv_trans ratR ratPos ratOF (eqv_ev ⟨0, fun n _ => by (try dsimp only); (try unfold one1); unfold sub; lib_ring⟩) Z'
  · -- 2 c' s' = s
    have Z := zadd (zadd (zadd (zadd (zadd
      (zmul (cM k2 hy) D1)
      (zmul (cM k2 hA) D2))
      (zneg (zmul (cM hs (cA hx hA)) D1)))
      (zneg (zmul (cM hs (cA hy hs)) D2)))
      (zneg (zmul hs D4)))
      (zmul (cM hr2 hs) D3)
    have Z' : REq (fun n => ratR.mul (ratR.mul (r n) (r n))
        (sub ratR (ratR.mul (LibCauchy.two ratR) (ratR.mul (c' n) (s' n))) (s n))) z0 :=
      eqv_trans ratR ratPos ratOF (eqv_ev ⟨0, fun n _ => by (try dsimp only); (try unfold one1); unfold sub LibCauchy.two; lib_ring⟩) Z
    apply cancel hM2 hr2low
    apply of_zsub
    exact eqv_trans ratR ratPos ratOF (eqv_ev ⟨0, fun n _ => by (try dsimp only); (try unfold one1); unfold sub; lib_ring⟩) Z'
  · -- r² = 2 (1 + c)
    have Z := zadd (zadd (zadd
      (zneg (zmul hr2 D3))
      (zmul (cA hx hA) D1))
      (zmul (cA hy hs) D2))
      D4
    apply of_zsub
    exact eqv_trans ratR ratPos ratOF (eqv_ev ⟨0, fun n _ => by (try dsimp only); (try unfold one1); unfold sub LibCauchy.two; lib_ring⟩) Z

end Open.YangMillsC.HalfPt

#print axioms Open.YangMillsC.HalfPt.cz
#print axioms Open.YangMillsC.HalfPt.zmul
#print axioms Open.YangMillsC.HalfPt.zadd
#print axioms Open.YangMillsC.HalfPt.zneg
#print axioms Open.YangMillsC.HalfPt.zsub
#print axioms Open.YangMillsC.HalfPt.of_zsub
#print axioms Open.YangMillsC.HalfPt.div_bound
#print axioms Open.YangMillsC.HalfPt.cancel
#print axioms Open.YangMillsC.HalfPt.sq_low
#print axioms Open.YangMillsC.HalfPt.c1
#print axioms Open.YangMillsC.HalfPt.half_pt
