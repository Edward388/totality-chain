/-
  lib/IVTFun.lean — T46 shared library: bisection for any function with a sign test (generalizes lib/IVTRoot from
  polynomials to an arbitrary g : R → R; Archimedean ordered field, 1 ≠ 0). Used for the located intermediate value
  theorem (agent3 T45C-b5 (R3)).
    stepG, stG            keep the half [a, m] if g(m) ≥ 0 (sign test true), else [m, b]
    stG_inv               g(a_n) ≤ 0 ≤ g(b_n), b_n − a_n = (b − a)/2^n
    stG_in                a ≤ a_n ≤ b_n ≤ b
    ivt_fun               the endpoints are Cauchy reals ra ≈ rb with g(ra_n) ≤ 0 ≤ g(rb_n) and a ≤ ra_n ≤ rb_n ≤ b
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.IVTBound

namespace LibIVTFun
open DetChain LibRing LibCS LibGron LibCauchy LibCReal LibIVTRoot LibIVTBound LibGeomCauchy

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)
  (sgn : R → Bool) (sgn_t : ∀ x, sgn x = true → P.nn x) (sgn_f : ∀ x, sgn x = false → P.nn (K.neg x))
  (g : R → R)

def stepG (p : R × R) : R × R :=
  cond (sgn (g (mid K P F p.1 p.2))) (p.1, mid K P F p.1 p.2) (mid K P F p.1 p.2, p.2)

def stG (a b : R) : Nat → R × R
  | 0 => (a, b)
  | n + 1 => stepG K P F sgn g (stG a b n)

theorem stepG_cases (p : R × R) :
    (stepG K P F sgn g p = (p.1, mid K P F p.1 p.2) ∧ sgn (g (mid K P F p.1 p.2)) = true) ∨
    (stepG K P F sgn g p = (mid K P F p.1 p.2, p.2) ∧ sgn (g (mid K P F p.1 p.2)) = false) := by
  cases hs : sgn (g (mid K P F p.1 p.2)) with
  | true => left; refine ⟨?_, rfl⟩; unfold stepG; rw [hs]; rfl
  | false => right; refine ⟨?_, rfl⟩; unfold stepG; rw [hs]; rfl

include h10 sgn_t sgn_f in
theorem stG_inv (a b : R) (hga : P.nn (K.neg (g a))) (hgb : P.nn (g b)) : ∀ n,
    P.nn (K.neg (g (stG K P F sgn g a b n).1)) ∧ P.nn (g (stG K P F sgn g a b n).2) ∧
      sub K (stG K P F sgn g a b n).2 (stG K P F sgn g a b n).1 = K.mul (sub K b a) (LibGeomCauchy.pw K (hv K P F) n)
  | 0 => ⟨hga, hgb, by show sub K b a = K.mul (sub K b a) K.one; lib_ring⟩
  | n + 1 => by
    obtain ⟨ia, ib, id⟩ := stG_inv a b hga hgb n
    show P.nn (K.neg (g (stepG K P F sgn g (stG K P F sgn g a b n)).1)) ∧ P.nn (g (stepG K P F sgn g (stG K P F sgn g a b n)).2) ∧
      sub K (stepG K P F sgn g (stG K P F sgn g a b n)).2 (stepG K P F sgn g (stG K P F sgn g a b n)).1
        = K.mul (sub K b a) (K.mul (LibGeomCauchy.pw K (hv K P F) n) (hv K P F))
    generalize stG K P F sgn g a b n = p at ia ib id
    cases stepG_cases K P F sgn g p with
    | inl h =>
      rw [h.1]
      refine ⟨ia, sgn_t _ h.2, ?_⟩
      show sub K (mid K P F p.1 p.2) p.1 = _
      rw [mid_left, id]; lib_ring
    | inr h =>
      rw [h.1]
      refine ⟨sgn_f _ h.2, ib, ?_⟩
      show sub K p.2 (mid K P F p.1 p.2) = _
      rw [mid_right K P F h10, id]; lib_ring

include h10 in
theorem stG_in (a b : R) (hab : le K P a b) : ∀ n,
    le K P a (stG K P F sgn g a b n).1 ∧ le K P (stG K P F sgn g a b n).1 (stG K P F sgn g a b n).2 ∧
      le K P (stG K P F sgn g a b n).2 b
  | 0 => ⟨le_refl K P a, hab, le_refl K P b⟩
  | n + 1 => by
    obtain ⟨i1, i2, i3⟩ := stG_in a b hab n
    show le K P a (stepG K P F sgn g (stG K P F sgn g a b n)).1 ∧
      le K P (stepG K P F sgn g (stG K P F sgn g a b n)).1 (stepG K P F sgn g (stG K P F sgn g a b n)).2 ∧
      le K P (stepG K P F sgn g (stG K P F sgn g a b n)).2 b
    generalize stG K P F sgn g a b n = p at i1 i2 i3
    cases stepG_cases K P F sgn g p with
    | inl h =>
      rw [h.1]
      exact ⟨i1, mid_ge K P F h10 i2, le_trans K P (mid_le K P F h10 i2) i3⟩
    | inr h =>
      rw [h.1]
      exact ⟨le_trans K P i1 (mid_ge K P F h10 i2), mid_le K P F h10 i2, i3⟩

include h10 sgn_t sgn_f in
theorem stepsG (a b : R) (hab : P.nn (sub K b a)) (hga : P.nn (K.neg (g a))) (hgb : P.nn (g b)) (n : Nat) :
    Close K P (K.mul (sub K b a) (LibGeomCauchy.pw K (hv K P F) n)) (stG K P F sgn g a b (n + 1)).1 (stG K P F sgn g a b n).1 ∧
    Close K P (K.mul (sub K b a) (LibGeomCauchy.pw K (hv K P F) n)) (stG K P F sgn g a b (n + 1)).2 (stG K P F sgn g a b n).2 := by
  have hh := hv_nn K P F h10
  have he : P.nn (K.mul (sub K b a) (LibGeomCauchy.pw K (hv K P F) n)) := P.nn_mul _ _ hab (pw_nn K P hh n)
  have ht : P.nn (K.mul (sub K b a) (K.mul (LibGeomCauchy.pw K (hv K P F) n) (hv K P F))) :=
    P.nn_mul _ _ hab (P.nn_mul _ _ (pw_nn K P hh n) hh)
  have hs := shrink K P F h10 (sub K b a) hab n
  have id := (stG_inv K P F h10 sgn sgn_t sgn_f g a b hga hgb n).2.2
  show Close K P _ (stepG K P F sgn g (stG K P F sgn g a b n)).1 _ ∧ Close K P _ (stepG K P F sgn g (stG K P F sgn g a b n)).2 _
  generalize stG K P F sgn g a b n = p at id
  cases stepG_cases K P F sgn g p with
  | inl h =>
    rw [h.1]
    refine ⟨close_refl K P he _, ?_⟩
    apply close_symm K P
    refine close_step K P _ _ he ht hs _ _ ?_
    show sub K p.2 (mid K P F p.1 p.2) = _
    rw [mid_right K P F h10, id]; lib_ring
  | inr h =>
    rw [h.1]
    refine ⟨?_, close_refl K P he _⟩
    refine close_step K P _ _ he ht hs _ _ ?_
    show sub K (mid K P F p.1 p.2) p.1 = _
    rw [mid_left, id]; lib_ring

include h10 sgn_t sgn_f in
/-- **Bisection for a function with a sign test.** -/
theorem ivt_fun (arch : ∀ x, ∃ n, le K P x (castN K n)) (a b : R) (hab : le K P a b)
    (hga : P.nn (K.neg (g a))) (hgb : P.nn (g b)) :
    ∃ ra rb : CR K P, (crR K P F h10).eqv ra rb ∧
      ∀ n, P.nn (K.neg (g (ra.1 n))) ∧ P.nn (g (rb.1 n)) ∧ le K P a (ra.1 n) ∧ le K P (ra.1 n) (rb.1 n) ∧ le K P (rb.1 n) b := by
  have hh := hv_nn K P F h10
  have h2 := hv_two K P F h10
  have ca := geom_cauchy K P F arch (fun n => (stG K P F sgn g a b n).1) (sub K b a) (hv K P F) hab hh h2
    (fun n => (stepsG K P F h10 sgn sgn_t sgn_f g a b hab hga hgb n).1)
  have cb := geom_cauchy K P F arch (fun n => (stG K P F sgn g a b n).2) (sub K b a) (hv K P F) hab hh h2
    (fun n => (stepsG K P F h10 sgn sgn_t sgn_f g a b hab hga hgb n).2)
  refine ⟨⟨fun n => (stG K P F sgn g a b n).1, ca⟩, ⟨fun n => (stG K P F sgn g a b n).2, cb⟩, fun e he => ?_,
    fun n => ⟨(stG_inv K P F h10 sgn sgn_t sgn_f g a b hga hgb n).1, (stG_inv K P F h10 sgn sgn_t sgn_f g a b hga hgb n).2.1,
      stG_in K P F h10 sgn g a b hab n⟩⟩
  obtain ⟨N, hN⟩ := pw_small K P F h10 arch (sub K b a) hab he
  refine ⟨N, fun n hn => ?_⟩
  have id := (stG_inv K P F h10 sgn sgn_t sgn_f g a b hga hgb n).2.2
  have hs : P.nn (K.mul (sub K b a) (LibGeomCauchy.pw K (hv K P F) n)) := P.nn_mul _ _ hab (pw_nn K P hh n)
  apply close_symm K P
  exact close_step K P _ _ he.1 hs (hN n hn) _ _ id

end LibIVTFun

#print axioms LibIVTFun.stG_inv
#print axioms LibIVTFun.stG_in
#print axioms LibIVTFun.stepsG
#print axioms LibIVTFun.ivt_fun

#print axioms LibIVTFun.stepG_cases
