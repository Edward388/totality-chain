/-
  stmt/clay/CSBound — T45C-b5a: the exponential-type series of a real with a geometric rate is Cauchy.
  For coefficients |c_e| ≤ 1 and a real r with |r_n| ≤ 1 and |r_(n+1) − r_n| ≤ D0 (1/2)^n, the partial sums
      T_n = sum_{e ≤ n} r_n^e c_e / e!
  satisfy |T_(n+1) − T_n| ≤ (3 D0 + 1)(1/2)^n (ser_step), hence are Cauchy (ser_cauchy, by
  LibGeomCauchy.geom_cauchy).  Tools: |x^e| ≤ 1 and |x^e − y^e| ≤ e |x − y| for |x|, |y| ≤ 1 (pow_abs, pow_lip),
  1/(n+1)! ≤ (1/2)^n (fact_le), sum_{k<n} (1/2)^k ≤ 2 and sum_{e<m} e/e! ≤ 3.  Lean 4 core only, no axioms.
-/
import stmt.clay.RExpE
import stmt.clay.AltFact
import lib.GeomCauchy
import lib.RatArch
import lib.CRealInv

namespace Open.YangMillsC.CSBound

open LibRat Open.YangMills Open.YangMillsC DetChain LibRing LibCS LibGron LibCauchy Open.YangMillsC.AltFact

local notation "Cl" => LibCauchy.Close LibRat.ratR LibRat.ratPos
local notation "Le" => LibGron.le LibRat.ratR LibRat.ratPos

theorem h10 : ratR.one ≠ ratR.zero := LibRat.one_ne_zero

/-- one half -/
def hf : Q := invQ (ratR.add ratR.one ratR.one)

local notation "pwh" => LibGeomCauchy.pw LibRat.ratR hf

theorem two_ne' : ratR.add ratR.one ratR.one ≠ zeroQ := fun h => absurd (congrArg Q.num h) (by decide)

theorem hf_two : ratR.mul hf (LibCauchy.two ratR) = ratR.one := by
  have h := mul_invQ (ratR.add ratR.one ratR.one) two_ne'
  calc ratR.mul hf (LibCauchy.two ratR)
      = ratR.mul (ratR.add ratR.one ratR.one) (invQ (ratR.add ratR.one ratR.one)) := by
        show ratR.mul (invQ (ratR.add ratR.one ratR.one)) (ratR.add ratR.one ratR.one) = _; lib_ring
    _ = ratR.one := h

theorem nn_hf : ratPos.nn hf := ⟨1, rfl⟩
theorem nn_one' : ratPos.nn ratR.one := ⟨1, rfl⟩
theorem nn_zero' : ratPos.nn ratR.zero := ⟨0, rfl⟩

/-- |1| ≤ 1 -/
theorem abs_one : Cl ratR.one ratR.one ratR.zero := ⟨⟨0, rfl⟩, ⟨2, rfl⟩⟩

/-- a non-negative number bounds itself -/
theorem abs_self {a : Q} (ha : ratPos.nn a) : Cl a a ratR.zero := by
  constructor
  · show ratPos.nn (sub ratR a (sub ratR a ratR.zero))
    rw [show sub ratR a (sub ratR a ratR.zero) = ratR.zero by unfold sub; lib_ring]; exact nn_zero'
  · show ratPos.nn (sub ratR a (sub ratR ratR.zero a))
    rw [show sub ratR a (sub ratR ratR.zero a) = ratR.add a a by unfold sub; lib_ring]
    exact ratPos.nn_add _ _ ha ha

/-! ## powers -/

theorem pow_abs {x : Q} (hx : Cl ratR.one x ratR.zero) : ∀ e, Cl ratR.one (qpow x e) ratR.zero
  | 0 => abs_one
  | e + 1 => by
    have h := close_mul ratR ratPos ratOF h10 (pow_abs hx e) hx
    rw [show ratR.mul ratR.one ratR.one = ratR.one by lib_ring] at h
    exact h

theorem pow_lip {x y d : Q} (hx : Cl ratR.one x ratR.zero) (hy : Cl ratR.one y ratR.zero) (hxy : Cl d x y) :
    ∀ e, Cl (ratR.mul (qN e) d) (qpow x e) (qpow y e)
  | 0 => by
    rw [qN_zero, show ratR.mul ratR.zero d = ratR.zero by lib_ring]
    exact close_refl ratR ratPos nn_zero' _
  | e + 1 => by
    have c1 : Cl (ratR.mul ratR.one d) (ratR.mul (qpow x e) x) (ratR.mul (qpow x e) y) := by
      apply close_of_sub ratR ratPos
      rw [show sub ratR (ratR.mul (qpow x e) x) (ratR.mul (qpow x e) y) = ratR.mul (qpow x e) (sub ratR x y) by
        unfold sub; lib_ring]
      exact close_mul ratR ratPos ratOF h10 (pow_abs hx e) (close_sub ratR ratPos hxy)
    have c2 : Cl (ratR.mul (ratR.mul (qN e) d) ratR.one) (ratR.mul (qpow x e) y) (ratR.mul (qpow y e) y) := by
      apply close_of_sub ratR ratPos
      rw [show sub ratR (ratR.mul (qpow x e) y) (ratR.mul (qpow y e) y) =
        ratR.mul (sub ratR (qpow x e) (qpow y e)) y by unfold sub; lib_ring]
      exact close_mul ratR ratPos ratOF h10 (close_sub ratR ratPos (pow_lip hx hy hxy e)) hy
    have eb : ratR.add (ratR.mul ratR.one d) (ratR.mul (ratR.mul (qN e) d) ratR.one) = ratR.mul (qN (e + 1)) d := by
      rw [qN_succ]; lib_ring
    rw [← eb]
    exact close_tri ratR ratPos c1 c2

/-! ## factorials -/

theorem nn_qN (n : Nat) : ratPos.nn (qN n) := by
  have h := LibOF.nn_castN ratR ratPos n
  rw [LibRatArch.castN_rat] at h
  exact h

theorem two_le (n : Nat) : Le (ratR.add ratR.one ratR.one) (qN (n + 2)) := by
  show ratPos.nn (sub ratR (qN (n + 2)) (ratR.add ratR.one ratR.one))
  rw [qN_add n 2, show qN 2 = ratR.add ratR.one ratR.one from rfl,
    show sub ratR (ratR.add (qN n) (ratR.add ratR.one ratR.one)) (ratR.add ratR.one ratR.one) = qN n by
      unfold sub; lib_ring]
  exact nn_qN n

theorem inv_half (n : Nat) : Cl hf (invQ (qN (n + 2))) ratR.zero := by
  have h := LibCRealInv.inv_le ratR ratPos ratOF (e := ratR.add ratR.one ratR.one) ⟨⟨2, rfl⟩, two_ne'⟩ (two_le n)
  constructor
  · show ratPos.nn (sub ratR hf (sub ratR (invQ (qN (n + 2))) ratR.zero))
    rw [show sub ratR (invQ (qN (n + 2))) ratR.zero = invQ (qN (n + 2)) by unfold sub; lib_ring]
    exact h.2
  · show ratPos.nn (sub ratR hf (sub ratR ratR.zero (invQ (qN (n + 2)))))
    rw [show sub ratR hf (sub ratR ratR.zero (invQ (qN (n + 2)))) = ratR.add hf (invQ (qN (n + 2))) by
      unfold sub; lib_ring]
    exact ratPos.nn_add _ _ nn_hf h.1

theorem pw_succ (n : Nat) : pwh (n + 1) = ratR.mul hf (pwh n) := by
  show ratR.mul (pwh n) hf = _; lib_ring

/-- 1/(n+1)! ≤ (1/2)^n -/
theorem fact_le : ∀ n, Cl (pwh n) (invQ (qN (factN (n + 1)))) ratR.zero
  | 0 => abs_one
  | n + 1 => by
    have e1 : invQ (qN (factN (n + 2))) = ratR.mul (invQ (qN (n + 2))) (invQ (qN (factN (n + 1)))) := by
      show invQ (qN ((n + 2) * factN (n + 1))) = _
      rw [qN_mul]; exact inv_mul _ _ (qN_ne (n + 1)) (fact_ne (n + 1))
    rw [e1, pw_succ]
    exact close_mul ratR ratPos ratOF h10 (inv_half n) (fact_le n)

theorem nn_ifact (n : Nat) : ratPos.nn (invQ (qN (factN n))) :=
  LibOF.nn_inv ratR ratPos ratOF _ (nn_qN _) (fact_ne n)

/-! ## sums -/

theorem sum_shift (f : Nat → Q) : ∀ m, qsumR f (m + 1) = ratR.add (f 0) (qsumR (fun e => f (e + 1)) m)
  | 0 => by show ratR.add ratR.zero (f 0) = ratR.add (f 0) ratR.zero; lib_ring
  | m + 1 => by
    show ratR.add (qsumR f (m + 1)) (f (m + 1)) = ratR.add (f 0) (ratR.add (qsumR (fun e => f (e + 1)) m) (f (m + 1)))
    rw [sum_shift f m]; lib_ring

theorem sum_mulr (f : Nat → Q) (d : Q) : ∀ m, qsumR (fun e => ratR.mul (f e) d) m = ratR.mul (qsumR f m) d
  | 0 => by show ratR.zero = ratR.mul ratR.zero d; lib_ring
  | m + 1 => by
    show ratR.add (qsumR (fun e => ratR.mul (f e) d) m) (ratR.mul (f m) d) = ratR.mul (ratR.add (qsumR f m) (f m)) d
    rw [sum_mulr f d m]; lib_ring

/-- the geometric identity sum_{k<n} (1/2)^k + 2 (1/2)^n = 2 -/
theorem geo_id : ∀ n, ratR.add (qsumR (fun k => pwh k) n) (ratR.mul (LibCauchy.two ratR) (pwh n)) =
    LibCauchy.two ratR
  | 0 => by show ratR.add ratR.zero (ratR.mul (ratR.add ratR.one ratR.one) ratR.one) = ratR.add ratR.one ratR.one; lib_ring
  | n + 1 => by
    have h := geo_id n
    have h2 := hf_two
    show ratR.add (ratR.add (qsumR (fun k => pwh k) n) (pwh n)) (ratR.mul (LibCauchy.two ratR) (ratR.mul (pwh n) hf)) = _
    calc _ = ratR.add (ratR.add (qsumR (fun k => pwh k) n) (ratR.mul (LibCauchy.two ratR) (pwh n)))
            (ratR.mul (pwh n) (ratR.add (ratR.neg ratR.one) (ratR.mul hf (LibCauchy.two ratR)))) := by
          unfold LibCauchy.two; lib_ring
      _ = LibCauchy.two ratR := by rw [h, h2]; lib_ring

theorem geo_le (n : Nat) : Le (qsumR (fun k => pwh k) n) (LibCauchy.two ratR) := by
  show ratPos.nn (sub ratR (LibCauchy.two ratR) (qsumR (fun k => pwh k) n))
  rw [← geo_id n, show sub ratR (ratR.add (qsumR (fun k => pwh k) n) (ratR.mul (LibCauchy.two ratR) (pwh n)))
    (qsumR (fun k => pwh k) n) = ratR.mul (LibCauchy.two ratR) (pwh n) by unfold sub; lib_ring]
  exact ratPos.nn_mul _ _ ⟨2, rfl⟩ (LibGeomCauchy.pw_nn ratR ratPos nn_hf n)

/-- a sum of bounds: |sum f − sum g| ≤ sum w when each |f e − g e| ≤ w e -/
theorem sum_close (f g w : Nat → Q) (h : ∀ e, Cl (w e) (f e) (g e)) : ∀ m, Cl (qsumR w m) (qsumR f m) (qsumR g m)
  | 0 => close_refl ratR ratPos nn_zero' _
  | m + 1 => close_add ratR ratPos (sum_close f g w h m) (h m)

/-- sum of non-negative terms bounded termwise -/
theorem sum_le (f g : Nat → Q) (h : ∀ e, Le (f e) (g e)) : ∀ m, Le (qsumR f m) (qsumR g m)
  | 0 => LibGron.le_refl ratR ratPos _
  | m + 1 => LibGron.le_add2 ratR ratPos (sum_le f g h m) (h m)

/-- sum_{k<m} 1/k! ≤ 3 -/
theorem ifact_sum (m : Nat) : Le (qsumR (fun k => invQ (qN (factN k))) m)
    (ratR.add ratR.one (LibCauchy.two ratR)) := by
  cases m with
  | zero =>
    show ratPos.nn (sub ratR (ratR.add ratR.one (ratR.add ratR.one ratR.one)) ratR.zero)
    rw [show sub ratR (ratR.add ratR.one (ratR.add ratR.one ratR.one)) ratR.zero =
      ratR.add ratR.one (ratR.add ratR.one ratR.one) by unfold sub; lib_ring]
    exact ⟨3, rfl⟩
  | succ m =>
    rw [sum_shift]
    have h1 : Le (qsumR (fun e => invQ (qN (factN (e + 1)))) m) (qsumR (fun k => pwh k) m) :=
      sum_le _ _ (fun e => by
        have := (fact_le e).1
        show ratPos.nn (sub ratR (pwh e) (invQ (qN (factN (e + 1)))))
        rw [show sub ratR (pwh e) (invQ (qN (factN (e + 1)))) =
          sub ratR (pwh e) (sub ratR (invQ (qN (factN (e + 1)))) ratR.zero) by unfold sub; lib_ring]
        exact this) m
    exact LibGron.le_add2 ratR ratPos (LibGron.le_refl ratR ratPos ratR.one) (LibGron.le_trans ratR ratPos h1 (geo_le m))

/-- e/e! = 1/(e−1)! -/
theorem u_succ (e : Nat) : ratR.mul (qN (e + 1)) (invQ (qN (factN (e + 1)))) = invQ (qN (factN e)) := by
  show ratR.mul (qN (e + 1)) (invQ (qN ((e + 1) * factN e))) = _
  rw [qN_mul, inv_mul _ _ (qN_ne e) (fact_ne e)]
  have h := inv_r (qN (e + 1)) (qN_ne e)
  calc _ = ratR.mul (ratR.mul (qN (e + 1)) (invQ (qN (e + 1)))) (invQ (qN (factN e))) := by lib_ring
    _ = _ := by rw [h]; lib_ring

/-- sum_{e<m} e/e! ≤ 3 -/
theorem u_sum (m : Nat) : Le (qsumR (fun e => ratR.mul (qN e) (invQ (qN (factN e)))) m)
    (ratR.add ratR.one (LibCauchy.two ratR)) := by
  cases m with
  | zero => exact ifact_sum 0
  | succ m =>
    rw [sum_shift]
    show Le (ratR.add (ratR.mul (qN 0) (invQ (qN (factN 0))))
      (qsumR (fun e => ratR.mul (qN (e + 1)) (invQ (qN (factN (e + 1))))) m)) _
    have e0 : ratR.mul (qN 0) (invQ (qN (factN 0))) = ratR.zero := by rw [qN_zero]; lib_ring
    rw [e0]
    have h1 : qsumR (fun e => ratR.mul (qN (e + 1)) (invQ (qN (factN (e + 1))))) m =
        qsumR (fun k => invQ (qN (factN k))) m := by
      have g : ∀ m, qsumR (fun e => ratR.mul (qN (e + 1)) (invQ (qN (factN (e + 1))))) m =
          qsumR (fun k => invQ (qN (factN k))) m := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih =>
          show ratR.add _ (ratR.mul (qN (m + 1)) (invQ (qN (factN (m + 1))))) = ratR.add _ (invQ (qN (factN m)))
          rw [ih, u_succ]
      exact g m
    rw [h1]
    have h2 := ifact_sum m
    show ratPos.nn (sub ratR (ratR.add ratR.one (LibCauchy.two ratR))
      (ratR.add ratR.zero (qsumR (fun k => invQ (qN (factN k))) m)))
    rw [show sub ratR (ratR.add ratR.one (LibCauchy.two ratR)) (ratR.add ratR.zero (qsumR (fun k => invQ (qN (factN k))) m)) =
      sub ratR (ratR.add ratR.one (LibCauchy.two ratR)) (qsumR (fun k => invQ (qN (factN k))) m) by unfold sub; lib_ring]
    exact h2

/-! ## the series -/

/-- T_n = sum_{e ≤ n} r_n^e c_e / e! -/
def T (c : Nat → Q) (r : RS) (n : Nat) : Q :=
  qsumR (fun e => qdiv (mulQ (qpow (r n) e) (c e)) (qN (factN e))) (n + 1)

/-- one term: |x^e c / e! − y^e c / e!| ≤ e d / e! -/
theorem term_close (c : Nat → Q) (hc : ∀ e, Cl ratR.one (c e) ratR.zero) {x y d : Q}
    (hx : Cl ratR.one x ratR.zero) (hy : Cl ratR.one y ratR.zero) (hxy : Cl d x y) (e : Nat) :
    Cl (ratR.mul (ratR.mul (ratR.mul (qN e) d) ratR.one) (invQ (qN (factN e))))
      (qdiv (mulQ (qpow x e) (c e)) (qN (factN e))) (qdiv (mulQ (qpow y e) (c e)) (qN (factN e))) := by
  apply close_of_sub ratR ratPos
  rw [show sub ratR (qdiv (mulQ (qpow x e) (c e)) (qN (factN e))) (qdiv (mulQ (qpow y e) (c e)) (qN (factN e))) =
    ratR.mul (ratR.mul (sub ratR (qpow x e) (qpow y e)) (c e)) (invQ (qN (factN e))) by
      show ratR.add (ratR.mul (ratR.mul (qpow x e) (c e)) (invQ (qN (factN e))))
        (ratR.neg (ratR.mul (ratR.mul (qpow y e) (c e)) (invQ (qN (factN e))))) = _
      unfold sub; lib_ring]
  exact close_mul ratR ratPos ratOF h10
    (close_mul ratR ratPos ratOF h10 (close_sub ratR ratPos (pow_lip hx hy hxy e)) (hc e)) (abs_self (nn_ifact e))

/-- the last term: |x^(i+1) c / (i+1)!| ≤ (1/2)^i -/
theorem last_small (c : Nat → Q) (hc : ∀ e, Cl ratR.one (c e) ratR.zero) {x : Q} (hx : Cl ratR.one x ratR.zero)
    (i : Nat) : Cl (pwh i) (qdiv (mulQ (qpow x (i + 1)) (c (i + 1))) (qN (factN (i + 1)))) ratR.zero := by
  have h := close_mul ratR ratPos ratOF h10 (close_mul ratR ratPos ratOF h10 (pow_abs hx (i + 1)) (hc (i + 1)))
    (fact_le i)
  rw [show ratR.mul (ratR.mul ratR.one ratR.one) (pwh i) = pwh i by lib_ring] at h
  exact h

def three : Q := ratR.add ratR.one (LibCauchy.two ratR)

/-- **one step of the series** -/
theorem ser_step (c : Nat → Q) (hc : ∀ e, Cl ratR.one (c e) ratR.zero) (r : RS)
    (hr : ∀ n, Cl ratR.one (r n) ratR.zero) (D0 : Q) (hD0 : ratPos.nn D0)
    (hrate : ∀ n, Cl (ratR.mul D0 (pwh n)) (r (n + 1)) (r n)) (i : Nat) :
    Cl (ratR.mul (ratR.add (ratR.mul three D0) ratR.one) (pwh i)) (T c r (i + 1)) (T c r i) := by
  have d0 : ratPos.nn (ratR.mul D0 (pwh i)) := ratPos.nn_mul _ _ hD0 (LibGeomCauchy.pw_nn ratR ratPos nn_hf i)
  have c1 := sum_close _ _ _ (term_close c hc (hr (i + 1)) (hr i) (hrate i)) (i + 1)
  have c2 := last_small c hc (hr (i + 1)) i
  have c3 := close_add ratR ratPos c1 c2
  -- the bound of the first part
  have b1 : Le (qsumR (fun e => ratR.mul (ratR.mul (ratR.mul (qN e) (ratR.mul D0 (pwh i))) ratR.one)
      (invQ (qN (factN e)))) (i + 1)) (ratR.mul three (ratR.mul D0 (pwh i))) := by
    have eq1 : qsumR (fun e => ratR.mul (ratR.mul (ratR.mul (qN e) (ratR.mul D0 (pwh i))) ratR.one)
        (invQ (qN (factN e)))) (i + 1) =
        qsumR (fun e => ratR.mul (ratR.mul (qN e) (invQ (qN (factN e)))) (ratR.mul D0 (pwh i))) (i + 1) := by
      have g : ∀ m, qsumR (fun e => ratR.mul (ratR.mul (ratR.mul (qN e) (ratR.mul D0 (pwh i))) ratR.one)
          (invQ (qN (factN e)))) m =
          qsumR (fun e => ratR.mul (ratR.mul (qN e) (invQ (qN (factN e)))) (ratR.mul D0 (pwh i))) m := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih =>
          show ratR.add (qsumR (fun e => ratR.mul (ratR.mul (ratR.mul (qN e) (ratR.mul D0 (pwh i))) ratR.one)
              (invQ (qN (factN e)))) m)
              (ratR.mul (ratR.mul (ratR.mul (qN m) (ratR.mul D0 (pwh i))) ratR.one) (invQ (qN (factN m)))) =
            ratR.add (qsumR (fun e => ratR.mul (ratR.mul (qN e) (invQ (qN (factN e)))) (ratR.mul D0 (pwh i))) m)
              (ratR.mul (ratR.mul (qN m) (invQ (qN (factN m)))) (ratR.mul D0 (pwh i)))
          rw [ih]; lib_ring
      exact g _
    rw [eq1, sum_mulr]
    show ratPos.nn (sub ratR (ratR.mul three (ratR.mul D0 (pwh i)))
      (ratR.mul (qsumR (fun e => ratR.mul (qN e) (invQ (qN (factN e)))) (i + 1)) (ratR.mul D0 (pwh i))))
    rw [show sub ratR (ratR.mul three (ratR.mul D0 (pwh i)))
      (ratR.mul (qsumR (fun e => ratR.mul (qN e) (invQ (qN (factN e)))) (i + 1)) (ratR.mul D0 (pwh i))) =
      ratR.mul (ratR.mul D0 (pwh i)) (sub ratR three (qsumR (fun e => ratR.mul (qN e) (invQ (qN (factN e)))) (i + 1))) by
        unfold sub; lib_ring]
    exact ratPos.nn_mul _ _ d0 (u_sum (i + 1))
  have bnd : Le (ratR.add (qsumR (fun e => ratR.mul (ratR.mul (ratR.mul (qN e) (ratR.mul D0 (pwh i))) ratR.one)
      (invQ (qN (factN e)))) (i + 1)) (pwh i)) (ratR.mul (ratR.add (ratR.mul three D0) ratR.one) (pwh i)) := by
    have := LibGron.le_add ratR ratPos (pwh i) b1
    rw [show ratR.add (ratR.mul three (ratR.mul D0 (pwh i))) (pwh i) =
      ratR.mul (ratR.add (ratR.mul three D0) ratR.one) (pwh i) by lib_ring] at this
    exact this
  have c4 := LibCauchy.close_mono ratR ratPos bnd c3
  show Cl _ (ratR.add (qsumR (fun e => qdiv (mulQ (qpow (r (i + 1)) e) (c e)) (qN (factN e))) (i + 1))
    (qdiv (mulQ (qpow (r (i + 1)) (i + 1)) (c (i + 1))) (qN (factN (i + 1))))) (T c r i)
  have e2 : T c r i = ratR.add (qsumR (fun e => qdiv (mulQ (qpow (r i) e) (c e)) (qN (factN e))) (i + 1)) ratR.zero := by
    show qsumR (fun e => qdiv (mulQ (qpow (r i) e) (c e)) (qN (factN e))) (i + 1) =
      ratR.add (qsumR (fun e => qdiv (mulQ (qpow (r i) e) (c e)) (qN (factN e))) (i + 1)) ratR.zero
    lib_ring
  rw [e2]
  exact c4

/-- **the series is Cauchy** -/
theorem ser_cauchy (c : Nat → Q) (hc : ∀ e, Cl ratR.one (c e) ratR.zero) (r : RS)
    (hr : ∀ n, Cl ratR.one (r n) ratR.zero) (D0 : Q) (hD0 : ratPos.nn D0)
    (hrate : ∀ n, Cl (ratR.mul D0 (pwh n)) (r (n + 1)) (r n)) : RCauchy (T c r) :=
  LibGeomCauchy.geom_cauchy ratR ratPos ratOF LibRatArch.rat_arch (T c r) _ hf
    (ratPos.nn_add _ _ (ratPos.nn_mul _ _ ⟨3, rfl⟩ hD0) nn_one') nn_hf hf_two
    (ser_step c hc r hr D0 hD0 hrate)

end Open.YangMillsC.CSBound

#print axioms Open.YangMillsC.CSBound.h10
#print axioms Open.YangMillsC.CSBound.two_ne'
#print axioms Open.YangMillsC.CSBound.hf_two
#print axioms Open.YangMillsC.CSBound.nn_hf
#print axioms Open.YangMillsC.CSBound.abs_one
#print axioms Open.YangMillsC.CSBound.abs_self
#print axioms Open.YangMillsC.CSBound.pow_abs
#print axioms Open.YangMillsC.CSBound.pow_lip
#print axioms Open.YangMillsC.CSBound.nn_qN
#print axioms Open.YangMillsC.CSBound.two_le
#print axioms Open.YangMillsC.CSBound.inv_half
#print axioms Open.YangMillsC.CSBound.pw_succ
#print axioms Open.YangMillsC.CSBound.fact_le
#print axioms Open.YangMillsC.CSBound.nn_ifact
#print axioms Open.YangMillsC.CSBound.sum_shift
#print axioms Open.YangMillsC.CSBound.sum_mulr
#print axioms Open.YangMillsC.CSBound.geo_id
#print axioms Open.YangMillsC.CSBound.geo_le
#print axioms Open.YangMillsC.CSBound.sum_close
#print axioms Open.YangMillsC.CSBound.sum_le
#print axioms Open.YangMillsC.CSBound.ifact_sum
#print axioms Open.YangMillsC.CSBound.u_succ
#print axioms Open.YangMillsC.CSBound.u_sum
#print axioms Open.YangMillsC.CSBound.term_close
#print axioms Open.YangMillsC.CSBound.last_small
#print axioms Open.YangMillsC.CSBound.ser_step
#print axioms Open.YangMillsC.CSBound.ser_cauchy
