/-
  stmt/clay/Angle — T45C-b5b: a real angle with a given sine-type value, by rational bisection.
  For X in the Lie algebra of SU(2) with |delta| ≤ 1, write B_m(x) = sum_{a<m} x^a q_a / a! (Pyth.be) and, for a real
  s (a Cauchy sequence of rationals) with B_{n+2}(−1/2) ≤ s_n ≤ B_{n+2}(1/2) for every n, put
      θ_n = first end of the n-fold bisection of B_{n+2} at the target s_n       (Bisect.bis; no modulus is used).
  Then |θ_n| ≤ 1/2, |B_{n+2}(θ_n) − s_n| ≤ 2 (1/2)^n (near), the inverse slope |x − y| ≤ 3 |B(x) − B(y)| on
  |x|, |y| ≤ 1/2 (inv_slope, from SinSlope), the tail |B_{n+k+1}(x) − B_{n+1}(x)| ≤ 2 (1/2)^n (tailB), and
      θ is Cauchy  and  S(θ) = s  as reals  (theta_cauchy, theta_sS; S = RExpE.sS).
  Lean 4 core only, no axioms.
-/
import stmt.clay.SinSlope
import stmt.clay.Bisect
import stmt.clay.RPyth

namespace Open.YangMillsC.Angle

open LibRat Open.YangMills Open.YangMillsC DetChain LibRing LibCS LibGron LibCauchy Open.YangMillsC.CSBound
  Open.YangMillsC.PowSU2 Open.YangMillsC.Pyth Open.YangMillsC.CosSin Open.YangMillsC.SinSlope Open.YangMillsC.Bisect
  Open.YangMillsC.RExpE

local notation "Cl" => LibCauchy.Close LibRat.ratR LibRat.ratPos
local notation "Le" => LibGron.le LibRat.ratR LibRat.ratPos
local notation "pwh" => LibGeomCauchy.pw LibRat.ratR Open.YangMillsC.CSBound.hf

/-- the sine-type partial sum with m terms -/
def Bm (X : LM) (m : Nat) (x : Q) : Q := qsumR (be X x) m

/-- the angle sequence -/
def theta (X : LM) (s : RS) (n : Nat) : Q := (bis (Bm X (n + 2)) (s n) n).1

/-! ## small facts -/

theorem qpow_nn {x : Q} (hx : ratPos.nn x) : ∀ n, ratPos.nn (qpow x n)
  | 0 => nn_one'
  | n + 1 => ratPos.nn_mul _ _ (qpow_nn hx n) hx

theorem tw_nn : ∀ M, ratPos.nn (qsumR tw M)
  | 0 => nn_zero'
  | M + 1 => ratPos.nn_add _ _ (tw_nn M) (ratPos.nn_mul _ _ (qpow_nn nn_hf _) (nn_ifact _))

/-- 1 − W ≥ 0 -/
theorem one_sub_W (M : Nat) : ratPos.nn (sub ratR ratR.one (qsumR tw M)) := by
  have w := w_le M
  have k := hf_two
  have e : sub ratR ratR.one (qsumR tw M) =
      ratR.add (ratR.mul hf (sub ratR (LibCauchy.two ratR) (ratR.mul three (qsumR tw M)))) (ratR.mul hf (qsumR tw M)) := by
    calc sub ratR ratR.one (qsumR tw M)
        = ratR.mul (ratR.mul hf (LibCauchy.two ratR)) (sub ratR ratR.one (qsumR tw M)) := by rw [k]; lib_ring
      _ = _ := by unfold sub three LibCauchy.two; lib_ring
  rw [e]
  exact ratPos.nn_add _ _ (ratPos.nn_mul _ _ nn_hf w) (ratPos.nn_mul _ _ nn_hf (tw_nn M))

theorem hf_le_one : Le hf ratR.one := RPyth.half_pos.1

theorem abs_hf_one {x : Q} (hx : Cl hf x ratR.zero) : Cl ratR.one x ratR.zero :=
  close_mono ratR ratPos hf_le_one hx

/-! ## the bisection end is close to the target -/

theorem near (X : LM) (hd : Cl ratR.one (dl X) ratR.zero) (s : RS)
    (hs : ∀ n, Le (Bm X (n + 2) (ratR.neg hf)) (s n) ∧ Le (s n) (Bm X (n + 2) hf)) (n : Nat) :
    Cl (ratR.mul (LibCauchy.two ratR) (pwh n)) (Bm X (n + 2) (theta X s n)) (s n) ∧ Cl hf (theta X s n) ratR.zero := by
  have hI := bis_inv (Bm X (n + 2)) (s n) (hs n).1 (hs n).2 n
  have hw := bis_w (Bm X (n + 2)) (s n) n
  unfold Bisect.Inv at hI
  obtain ⟨h1, h2, h3, h4, h5⟩ := hI
  generalize ep : bis (Bm X (n + 2)) (s n) n = p at h1 h2 h3 h4 h5 hw
  have ht : theta X s n = p.1 := by unfold theta; rw [ep]
  rw [ht]
  rw [hw] at h2 h4 h5
  have ha : Cl hf p.1 ratR.zero := by
    constructor
    · show ratPos.nn (sub ratR hf (sub ratR p.1 ratR.zero))
      rw [show sub ratR hf (sub ratR p.1 ratR.zero) = ratR.add (sub ratR hf (ratR.add p.1 (pwh n))) (pwh n) by
        unfold sub; lib_ring]
      exact ratPos.nn_add _ _ h4 h5
    · show ratPos.nn (sub ratR hf (sub ratR ratR.zero p.1))
      rw [show sub ratR hf (sub ratR ratR.zero p.1) = sub ratR p.1 (ratR.neg hf) by unfold sub; lib_ring]
      exact h3
  have hb : Cl hf (ratR.add p.1 (pwh n)) ratR.zero := by
    constructor
    · show ratPos.nn (sub ratR hf (sub ratR (ratR.add p.1 (pwh n)) ratR.zero))
      rw [show sub ratR hf (sub ratR (ratR.add p.1 (pwh n)) ratR.zero) = sub ratR hf (ratR.add p.1 (pwh n)) by
        unfold sub; lib_ring]
      exact h4
    · show ratPos.nn (sub ratR hf (sub ratR ratR.zero (ratR.add p.1 (pwh n))))
      rw [show sub ratR hf (sub ratR ratR.zero (ratR.add p.1 (pwh n))) =
        ratR.add (sub ratR p.1 (ratR.neg hf)) (pwh n) by unfold sub; lib_ring]
      exact ratPos.nn_add _ _ h3 h5
  have hd' : Cl (pwh n) (ratR.add p.1 (pwh n)) p.1 := by
    constructor
    · show ratPos.nn (sub ratR (pwh n) (sub ratR (ratR.add p.1 (pwh n)) p.1))
      rw [show sub ratR (pwh n) (sub ratR (ratR.add p.1 (pwh n)) p.1) = ratR.zero by unfold sub; lib_ring]
      exact nn_zero'
    · show ratPos.nn (sub ratR (pwh n) (sub ratR p.1 (ratR.add p.1 (pwh n))))
      rw [show sub ratR (pwh n) (sub ratR p.1 (ratR.add p.1 (pwh n))) = ratR.add (pwh n) (pwh n) by unfold sub; lib_ring]
      exact ratPos.nn_add _ _ h5 h5
  have sl := (slope X hd hb ha hd' n).1
  have w1 := one_sub_W n
  refine ⟨⟨?_, ?_⟩, ha⟩
  · show ratPos.nn (sub ratR (ratR.mul (LibCauchy.two ratR) (pwh n)) (sub ratR (Bm X (n + 2) p.1) (s n)))
    rw [show sub ratR (ratR.mul (LibCauchy.two ratR) (pwh n)) (sub ratR (Bm X (n + 2) p.1) (s n)) =
      ratR.add (ratR.add (pwh n) (pwh n)) (sub ratR (s n) (Bm X (n + 2) p.1)) by unfold sub LibCauchy.two; lib_ring]
    exact ratPos.nn_add _ _ (ratPos.nn_add _ _ h5 h5) h1
  · show ratPos.nn (sub ratR (ratR.mul (LibCauchy.two ratR) (pwh n)) (sub ratR (s n) (Bm X (n + 2) p.1)))
    have e : sub ratR (ratR.mul (LibCauchy.two ratR) (pwh n)) (sub ratR (s n) (Bm X (n + 2) p.1)) =
        ratR.add (sub ratR (Bm X (n + 2) (ratR.add p.1 (pwh n))) (s n))
          (ratR.add (sub ratR (ratR.mul (qsumR tw n) (pwh n))
              (sub ratR (sub ratR (qsumR (be X (ratR.add p.1 (pwh n))) (n + 2)) (ratR.add p.1 (pwh n)))
                (sub ratR (qsumR (be X p.1) (n + 2)) p.1)))
            (ratR.mul (pwh n) (sub ratR ratR.one (qsumR tw n)))) := by
      unfold Bm sub LibCauchy.two; lib_ring
    rw [e]
    exact ratPos.nn_add _ _ h2 (ratPos.nn_add _ _ sl (ratPos.nn_mul _ _ h5 w1))

/-! ## inverse slope -/

theorem inv_slope1 (X : LM) (hd : Cl ratR.one (dl X) ratR.zero) {x y e : Q} (hx : Cl hf x ratR.zero)
    (hy : Cl hf y ratR.zero) (he : ratPos.nn e) (M : Nat) (hB : Cl e (Bm X (M + 2) x) (Bm X (M + 2) y))
    (hxy : ratPos.nn (sub ratR x y)) : Cl (ratR.mul three e) x y := by
  have hd' : Cl (sub ratR x y) x y := by
    constructor
    · show ratPos.nn (sub ratR (sub ratR x y) (sub ratR x y))
      rw [show sub ratR (sub ratR x y) (sub ratR x y) = ratR.zero by unfold sub; lib_ring]; exact nn_zero'
    · show ratPos.nn (sub ratR (sub ratR x y) (sub ratR y x))
      rw [show sub ratR (sub ratR x y) (sub ratR y x) = ratR.add (sub ratR x y) (sub ratR x y) by unfold sub; lib_ring]
      exact ratPos.nn_add _ _ hxy hxy
  have sl := (slope X hd hx hy hd' M).2
  have w := w_le M
  have h3 : ratPos.nn (ratR.mul three e) := ratPos.nn_mul _ _ ⟨3, rfl⟩ he
  constructor
  · show ratPos.nn (sub ratR (ratR.mul three e) (sub ratR x y))
    have e1 : sub ratR (ratR.mul three e) (sub ratR x y) =
        ratR.add (ratR.mul three (sub ratR e (sub ratR (Bm X (M + 2) x) (Bm X (M + 2) y))))
          (ratR.add (ratR.mul three (sub ratR (ratR.mul (qsumR tw M) (sub ratR x y))
              (sub ratR (sub ratR (qsumR (be X y) (M + 2)) y) (sub ratR (qsumR (be X x) (M + 2)) x))))
            (ratR.mul (sub ratR (LibCauchy.two ratR) (ratR.mul three (qsumR tw M))) (sub ratR x y))) := by
      unfold Bm sub three LibCauchy.two; lib_ring
    rw [e1]
    exact ratPos.nn_add _ _ (ratPos.nn_mul _ _ ⟨3, rfl⟩ hB.1)
      (ratPos.nn_add _ _ (ratPos.nn_mul _ _ ⟨3, rfl⟩ sl) (ratPos.nn_mul _ _ w hxy))
  · show ratPos.nn (sub ratR (ratR.mul three e) (sub ratR y x))
    rw [show sub ratR (ratR.mul three e) (sub ratR y x) = ratR.add (ratR.mul three e) (sub ratR x y) by
      unfold sub; lib_ring]
    exact ratPos.nn_add _ _ h3 hxy

/-- **inverse slope**: |x − y| ≤ 3 |B(x) − B(y)| on |x|, |y| ≤ 1/2 -/
theorem inv_slope (X : LM) (hd : Cl ratR.one (dl X) ratR.zero) {x y e : Q} (hx : Cl hf x ratR.zero)
    (hy : Cl hf y ratR.zero) (he : ratPos.nn e) (M : Nat) (hB : Cl e (Bm X (M + 2) x) (Bm X (M + 2) y)) :
    Cl (ratR.mul three e) x y := by
  cases hs : sgnB (sub ratR x y) with
  | true => exact inv_slope1 X hd hx hy he M hB (sgnB_t _ hs)
  | false =>
    have q := sgnB_f _ hs
    have q' : ratPos.nn (sub ratR y x) := by
      rw [show sub ratR y x = ratR.neg (sub ratR x y) by unfold sub; lib_ring]; exact q
    exact close_symm ratR ratPos (inv_slope1 X hd hy hx he M (close_symm ratR ratPos hB) q')

/-! ## the tail of B at a fixed point -/

theorem step_const (X : LM) (hd : Cl ratR.one (dl X) ratR.zero) {x : Q} (hx : Cl hf x ratR.zero) (i : Nat) :
    Cl (ratR.mul (ratR.add (ratR.mul three ratR.zero) ratR.one) (pwh i)) (Bm X (i + 1 + 1) x) (Bm X (i + 1) x) :=
  ser_step (fun e => (pq X e).2) (fun e => (pq_abs X hd e).2) (fun _ => x) (fun _ => abs_hf_one hx) ratR.zero nn_zero'
    (fun n => close_refl ratR ratPos (ratPos.nn_mul _ _ nn_zero' (LibGeomCauchy.pw_nn ratR ratPos nn_hf n)) x) i

theorem tailB (X : LM) (hd : Cl ratR.one (dl X) ratR.zero) {x : Q} (hx : Cl hf x ratR.zero) (n k : Nat) :
    Cl (ratR.mul (LibCauchy.two ratR) (pwh n)) (Bm X (n + k + 1) x) (Bm X (n + 1) x) := by
  have c := LibGeomCauchy.close_tel ratR ratPos (fun i => Bm X (i + 1) x)
    (ratR.add (ratR.mul three ratR.zero) ratR.one) hf (step_const X hd hx)
    (ratPos.nn_add _ _ (ratPos.nn_mul _ _ ⟨3, rfl⟩ nn_zero') nn_one') nn_hf n k
  have b := LibGeomCauchy.tl_le ratR ratPos (ratR.add (ratR.mul three ratR.zero) ratR.one) hf
    (ratPos.nn_add _ _ (ratPos.nn_mul _ _ ⟨3, rfl⟩ nn_zero') nn_one') nn_hf hf_two n k
  rw [show ratR.mul (LibCauchy.two ratR) (ratR.mul (ratR.add (ratR.mul three ratR.zero) ratR.one) (pwh n)) =
    ratR.mul (LibCauchy.two ratR) (pwh n) by lib_ring] at b
  exact close_mono ratR ratPos b c

/-! ## θ is a real number -/

theorem add_sh (n : Nat) : ∀ k, n + k + 1 = n + 1 + k
  | 0 => rfl
  | k + 1 => congrArg Nat.succ (add_sh n k)

theorem pw_le (n k : Nat) : Le (pwh (n + k)) (pwh n) :=
  LibCRealGeom.pw_anti ratR ratPos nn_hf hf_le_one n k

theorem two_pw_le (n k : Nat) : Le (ratR.mul (LibCauchy.two ratR) (pwh (n + k))) (ratR.mul (LibCauchy.two ratR) (pwh n)) := by
  have h := pw_le n k
  show ratPos.nn (sub ratR (ratR.mul (LibCauchy.two ratR) (pwh n)) (ratR.mul (LibCauchy.two ratR) (pwh (n + k))))
  rw [show sub ratR (ratR.mul (LibCauchy.two ratR) (pwh n)) (ratR.mul (LibCauchy.two ratR) (pwh (n + k))) =
    ratR.mul (LibCauchy.two ratR) (sub ratR (pwh n) (pwh (n + k))) by unfold sub; lib_ring]
  exact ratPos.nn_mul _ _ ⟨2, rfl⟩ h

/-- the core estimate for n ≤ m = n + k -/
theorem theta_close (X : LM) (hd : Cl ratR.one (dl X) ratR.zero) (s : RS)
    (hs : ∀ n, Le (Bm X (n + 2) (ratR.neg hf)) (s n) ∧ Le (s n) (Bm X (n + 2) hf)) {e1 : Q} (he1 : ratPos.nn e1)
    (n k : Nat) (hsk : Cl e1 (s (n + k)) (s n)) :
    Cl (ratR.mul three (ratR.add (ratR.add (ratR.add (ratR.mul (LibCauchy.two ratR) (pwh n))
      (ratR.mul (LibCauchy.two ratR) (pwh n))) e1) (ratR.mul (LibCauchy.two ratR) (pwh n))))
      (theta X s (n + k)) (theta X s n) := by
  have nm := near X hd s hs (n + k)
  have nn' := near X hd s hs n
  have tl := tailB X hd nm.2 (n + 1) k
  have tl' : Cl (ratR.mul (LibCauchy.two ratR) (pwh n)) (Bm X (n + 2) (theta X s (n + k))) (Bm X (n + k + 2) (theta X s (n + k))) := by
    have t2 := close_mono ratR ratPos (two_pw_le n 1) tl
    rw [show n + 1 + k + 1 = n + k + 2 from by rw [← add_sh n k]] at t2
    exact close_symm ratR ratPos t2
  have c1 := close_mono ratR ratPos (two_pw_le n k) nm.1
  have ch := close_tri ratR ratPos (close_tri ratR ratPos (close_tri ratR ratPos tl' c1) hsk)
    (close_symm ratR ratPos nn'.1)
  have hE : ratPos.nn (ratR.add (ratR.add (ratR.add (ratR.mul (LibCauchy.two ratR) (pwh n))
      (ratR.mul (LibCauchy.two ratR) (pwh n))) e1) (ratR.mul (LibCauchy.two ratR) (pwh n))) := by
    have p2 : ratPos.nn (ratR.mul (LibCauchy.two ratR) (pwh n)) :=
      ratPos.nn_mul _ _ ⟨2, rfl⟩ (LibGeomCauchy.pw_nn ratR ratPos nn_hf n)
    exact ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ p2 p2) he1) p2
  exact inv_slope X hd nm.2 nn'.2 hE n ch

theorem le_dest {n m : Nat} (h : n ≤ m) : ∃ k, m = n + k := by
  cases Nat.le.dest h with
  | intro k hk => exact ⟨k, hk.symm⟩

/-- **θ is Cauchy** -/
theorem theta_cauchy (X : LM) (hd : Cl ratR.one (dl X) ratR.zero) (s : RS) (hsC : RCauchy s)
    (hs : ∀ n, Le (Bm X (n + 2) (ratR.neg hf)) (s n) ∧ Le (s n) (Bm X (n + 2) hf)) : RCauchy (theta X s) := by
  intro e he
  have hh := half_pos ratR ratPos ratOF he
  have hhh := half_pos ratR ratPos ratOF (half_pos ratR ratPos ratOF hh)
  obtain ⟨N1, hN1⟩ := hsC _ hhh
  have hC : ratPos.nn (ratR.mul three (ratR.mul three (LibCauchy.two ratR))) := ⟨18, rfl⟩
  obtain ⟨N2, hN2⟩ := LibCRealGeom.pw_small_q ratR ratPos ratOF LibRatArch.rat_arch nn_hf RPyth.half_pos _ hC hh
  refine ⟨N1 + N2, fun m n hm hn => ?_⟩
  -- the bound for the smaller index a
  have bound : ∀ a k, N1 + N2 ≤ a → Cl e (theta X s (a + k)) (theta X s a) := by
    intro a k ha
    have hsk := hN1 (a + k) a (Nat.le_trans (Nat.le_add_right N1 N2) (Nat.le_trans ha (Nat.le_add_right a k)))
      (Nat.le_trans (Nat.le_add_right N1 N2) ha)
    have c := theta_close X hd s hs hhh.1 a k hsk
    have p := hN2 a (Nat.le_trans (Nat.le_add_left N2 N1) ha)
    refine close_mono ratR ratPos ?_ c
    let e8 := half ratR ratPos ratOF (half ratR ratPos ratOF (half ratR ratPos ratOF e))
    let e2 := half ratR ratPos ratOF e
    have k1 : ratR.add e2 e2 = e := half_add ratR ratPos ratOF he
    have k2 : ratPos.nn (sub ratR e2 (ratR.mul three e8)) := by
      have kk := hf_two
      have ee : sub ratR e2 (ratR.mul three e8) = ratR.mul e8 ratR.one := by
        show sub ratR (ratR.mul e hf) (ratR.mul three (ratR.mul (ratR.mul (ratR.mul e hf) hf) hf)) = _
        calc _ = ratR.add (ratR.mul (ratR.mul (ratR.mul e hf) hf) hf)
              (ratR.mul (ratR.mul e hf) (sub ratR ratR.one
                (ratR.mul (ratR.mul hf (LibCauchy.two ratR)) (ratR.mul hf (LibCauchy.two ratR))))) := by
              unfold sub three LibCauchy.two; lib_ring
          _ = _ := by rw [kk]; show _ = ratR.mul (ratR.mul (ratR.mul (ratR.mul e hf) hf) hf) ratR.one; unfold sub; lib_ring
      rw [ee, show ratR.mul e8 ratR.one = e8 by lib_ring]
      exact hhh.1
    show ratPos.nn (sub ratR e (ratR.mul three (ratR.add (ratR.add (ratR.add (ratR.mul (LibCauchy.two ratR) (pwh a))
      (ratR.mul (LibCauchy.two ratR) (pwh a))) e8) (ratR.mul (LibCauchy.two ratR) (pwh a)))))
    have ee : sub ratR e (ratR.mul three (ratR.add (ratR.add (ratR.add (ratR.mul (LibCauchy.two ratR) (pwh a))
        (ratR.mul (LibCauchy.two ratR) (pwh a))) e8) (ratR.mul (LibCauchy.two ratR) (pwh a)))) =
        ratR.add (sub ratR e (ratR.add e2 e2))
          (ratR.add (sub ratR e2 (ratR.mul (pwh a) (ratR.mul three (ratR.mul three (LibCauchy.two ratR)))))
            (sub ratR e2 (ratR.mul three e8))) := by
      unfold sub three LibCauchy.two; lib_ring
    rw [ee, k1, show sub ratR e e = ratR.zero by unfold sub; lib_ring]
    exact ratPos.nn_add _ _ nn_zero' (ratPos.nn_add _ _ p k2)
  cases Nat.le_total n m with
  | inl h =>
    obtain ⟨k, hk⟩ := le_dest h
    rw [hk]; exact bound n k hn
  | inr h =>
    obtain ⟨k, hk⟩ := le_dest h
    rw [hk]; exact close_symm ratR ratPos (bound m k hm)

/-- **S(θ) = s as reals** -/
theorem theta_sS (X : LM) (hd : Cl ratR.one (dl X) ratR.zero) (s : RS)
    (hs : ∀ n, Le (Bm X (n + 2) (ratR.neg hf)) (s n) ∧ Le (s n) (Bm X (n + 2) hf)) : REq (sS X (theta X s)) s := by
  intro e he
  have hC : ratPos.nn three := ⟨3, rfl⟩
  obtain ⟨N, hN⟩ := LibCRealGeom.pw_small_q ratR ratPos ratOF LibRatArch.rat_arch nn_hf RPyth.half_pos _ hC he
  refine ⟨N, fun n hn => ?_⟩
  have nr := near X hd s hs n
  have st := close_symm ratR ratPos (step_const X hd nr.2 n)
  have c := close_tri ratR ratPos st nr.1
  have b : Le (ratR.add (ratR.mul (ratR.add (ratR.mul three ratR.zero) ratR.one) (pwh n))
      (ratR.mul (LibCauchy.two ratR) (pwh n))) (ratR.mul (pwh n) three) := by
    show ratPos.nn (sub ratR (ratR.mul (pwh n) three) (ratR.add (ratR.mul (ratR.add (ratR.mul three ratR.zero) ratR.one) (pwh n))
      (ratR.mul (LibCauchy.two ratR) (pwh n))))
    rw [show sub ratR (ratR.mul (pwh n) three) (ratR.add (ratR.mul (ratR.add (ratR.mul three ratR.zero) ratR.one) (pwh n))
      (ratR.mul (LibCauchy.two ratR) (pwh n))) = ratR.zero by unfold sub three LibCauchy.two; lib_ring]
    exact nn_zero'
  exact close_mono ratR ratPos (LibGron.le_trans ratR ratPos b (hN n hn)) c

/-- θ stays in [−1/2, 1/2] -/
theorem theta_abs (X : LM) (hd : Cl ratR.one (dl X) ratR.zero) (s : RS)
    (hs : ∀ n, Le (Bm X (n + 2) (ratR.neg hf)) (s n) ∧ Le (s n) (Bm X (n + 2) hf)) (n : Nat) :
    Cl hf (theta X s n) ratR.zero := (near X hd s hs n).2

/-! ## the range of B on [−1/2, 1/2]: every s with |3 s| ≤ 1/2 is reached -/

theorem B_zero (X : LM) : ∀ m, Bm X m ratR.zero = ratR.zero
  | 0 => rfl
  | 1 => by
    show ratR.add ratR.zero (be X ratR.zero 0) = ratR.zero
    rw [be_zero]; lib_ring
  | m + 1 + 1 => by
    show ratR.add (Bm X (m + 1) ratR.zero)
      (ratR.mul (ratR.mul (ratR.mul (qpow ratR.zero m) ratR.zero) (pq X (m + 1)).2) (invQ (qN (factN (m + 1))))) = ratR.zero
    rw [B_zero X (m + 1)]; lib_ring

theorem inv3 (y : Q) (h : ratPos.nn (ratR.mul three y)) : ratPos.nn y := by
  have e : y = ratR.mul (invQ three) (ratR.mul three y) := by
    calc y = ratR.mul (ratR.mul (invQ three) three) y := by
          rw [show ratR.mul (invQ three) three = ratR.one from rfl]; lib_ring
      _ = _ := by lib_ring
  rw [e]; exact ratPos.nn_mul _ _ ⟨1, rfl⟩ h

theorem abs_hf : Cl hf hf ratR.zero := abs_self nn_hf

theorem abs_nhf : Cl hf (ratR.neg hf) ratR.zero := abs_neg abs_hf

theorem zero_hf : Cl hf ratR.zero ratR.zero := close_refl ratR ratPos nn_hf _

theorem range_hi (X : LM) (hd : Cl ratR.one (dl X) ratR.zero) (M : Nat) {s : Q}
    (hs : Cl hf (ratR.mul three s) ratR.zero) : Le s (Bm X (M + 2) hf) := by
  have sl := (slope X hd abs_hf zero_hf abs_hf M).2
  have w := w_le M
  rw [show qsumR (be X ratR.zero) (M + 2) = ratR.zero from B_zero X (M + 2)] at sl
  show ratPos.nn (sub ratR (Bm X (M + 2) hf) s)
  apply inv3
  have e : ratR.mul three (sub ratR (Bm X (M + 2) hf) s) =
      ratR.add (ratR.mul three (sub ratR (ratR.mul (qsumR tw M) hf)
          (sub ratR (sub ratR ratR.zero ratR.zero) (sub ratR (qsumR (be X hf) (M + 2)) hf))))
        (ratR.add (sub ratR hf (sub ratR (ratR.mul three s) ratR.zero))
          (ratR.mul hf (sub ratR (LibCauchy.two ratR) (ratR.mul three (qsumR tw M))))) := by
    unfold Bm sub three LibCauchy.two; lib_ring
  rw [e]
  exact ratPos.nn_add _ _ (ratPos.nn_mul _ _ ⟨3, rfl⟩ sl) (ratPos.nn_add _ _ hs.1 (ratPos.nn_mul _ _ nn_hf w))

theorem range_lo (X : LM) (hd : Cl ratR.one (dl X) ratR.zero) (M : Nat) {s : Q}
    (hs : Cl hf (ratR.mul three s) ratR.zero) : Le (Bm X (M + 2) (ratR.neg hf)) s := by
  have sl := (slope X hd abs_nhf zero_hf abs_nhf M).1
  have w := w_le M
  rw [show qsumR (be X ratR.zero) (M + 2) = ratR.zero from B_zero X (M + 2)] at sl
  show ratPos.nn (sub ratR s (Bm X (M + 2) (ratR.neg hf)))
  apply inv3
  have e : ratR.mul three (sub ratR s (Bm X (M + 2) (ratR.neg hf))) =
      ratR.add (ratR.mul three (sub ratR (ratR.mul (qsumR tw M) hf)
          (sub ratR (sub ratR (qsumR (be X (ratR.neg hf)) (M + 2)) (ratR.neg hf)) (sub ratR ratR.zero ratR.zero))))
        (ratR.add (sub ratR hf (sub ratR ratR.zero (ratR.mul three s)))
          (ratR.mul hf (sub ratR (LibCauchy.two ratR) (ratR.mul three (qsumR tw M))))) := by
    unfold Bm sub three LibCauchy.two; lib_ring
  rw [e]
  exact ratPos.nn_add _ _ (ratPos.nn_mul _ _ ⟨3, rfl⟩ sl) (ratPos.nn_add _ _ hs.2 (ratPos.nn_mul _ _ nn_hf w))

/-- the bisection hypothesis holds whenever |3 s_n| ≤ 1/2 -/
theorem hs_small (X : LM) (hd : Cl ratR.one (dl X) ratR.zero) (s : RS)
    (h : ∀ n, Cl hf (ratR.mul three (s n)) ratR.zero) :
    ∀ n, Le (Bm X (n + 2) (ratR.neg hf)) (s n) ∧ Le (s n) (Bm X (n + 2) hf) :=
  fun n => ⟨range_lo X hd n (h n), range_hi X hd n (h n)⟩

end Open.YangMillsC.Angle

#print axioms Open.YangMillsC.Angle.qpow_nn
#print axioms Open.YangMillsC.Angle.tw_nn
#print axioms Open.YangMillsC.Angle.one_sub_W
#print axioms Open.YangMillsC.Angle.hf_le_one
#print axioms Open.YangMillsC.Angle.abs_hf_one
#print axioms Open.YangMillsC.Angle.near
#print axioms Open.YangMillsC.Angle.inv_slope1
#print axioms Open.YangMillsC.Angle.inv_slope
#print axioms Open.YangMillsC.Angle.step_const
#print axioms Open.YangMillsC.Angle.tailB
#print axioms Open.YangMillsC.Angle.add_sh
#print axioms Open.YangMillsC.Angle.pw_le
#print axioms Open.YangMillsC.Angle.two_pw_le
#print axioms Open.YangMillsC.Angle.theta_close
#print axioms Open.YangMillsC.Angle.le_dest
#print axioms Open.YangMillsC.Angle.theta_cauchy
#print axioms Open.YangMillsC.Angle.theta_sS
#print axioms Open.YangMillsC.Angle.theta_abs
#print axioms Open.YangMillsC.Angle.B_zero
#print axioms Open.YangMillsC.Angle.inv3
#print axioms Open.YangMillsC.Angle.abs_hf
#print axioms Open.YangMillsC.Angle.abs_nhf
#print axioms Open.YangMillsC.Angle.zero_hf
#print axioms Open.YangMillsC.Angle.range_hi
#print axioms Open.YangMillsC.Angle.range_lo
#print axioms Open.YangMillsC.Angle.hs_small
