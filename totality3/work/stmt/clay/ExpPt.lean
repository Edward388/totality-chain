/-
  stmt/clay/ExpPt — T45C-b5c: points c I + s X of the one-parameter subgroup of X (X in the Lie algebra of SU(2)).
  rmPt X c s is the real matrix with entries ci c + X s.  exp(r X) is rmPt X (C(r), S(r)) at every index (exp_pt,
  from RExpE.rmExp_form); rmPt respects equality of reals (pt_congr) and has Cauchy entries (pt_cauchy); and since
  X² = −δ I (δ = dl X),
      (c1 I + s1 X)(c2 I + s2 X) = (c1 c2 − δ s1 s2) I + (c1 s2 + s1 c2) X       (pt_mul, exact at every index).
  Lean 4 core only, no axioms.
-/
import stmt.clay.HalfPt

namespace Open.YangMillsC.ExpPt

open LibRat Open.YangMills Open.YangMillsC DetChain LibRing LibCS LibGron LibCauchy Open.YangMillsC.CSBound
  Open.YangMillsC.TanSU2 Open.YangMillsC.PowSU2 Open.YangMillsC.RExpE Open.YangMillsC.Normalize Open.YangMillsC.RMAlg

/-- the matrix c I + s X -/
def rmPt (X : LM) (c s : RS) : RM := fun i j =>
  (fun n => ratR.add (ratR.mul (ci i j) (c n)) (ratR.mul (X i j).1 (s n)), fun n => ratR.mul (X i j).2 (s n))

/-- **exp(r X) = C(r) I + S(r) X** -/
theorem exp_pt (X : LM) (e : Ent X) (r : RS) : rmEq 2 (rmExp 2 r X) (rmPt X (cS X r) (sS X r)) := fun i j hi hj =>
  ⟨eqv_ev ⟨0, fun n _ => (rmExp_form X e r i j hi hj n).1⟩, eqv_ev ⟨0, fun n _ => (rmExp_form X e r i j hi hj n).2⟩⟩

theorem cK (q : Q) : RCauchy (fun _ => q) := cauchy_const ratR ratPos q

theorem pt_cauchy (X : LM) {c s : RS} (hc : RCauchy c) (hs : RCauchy s) : RCm (rmPt X c s) := fun i j _ _ =>
  ⟨cA (cM (cK _) hc) (cM (cK _) hs), cM (cK _) hs⟩

theorem pt_congr (X : LM) {c c' s s' : RS} (hc' : RCauchy c') (hs' : RCauchy s') (hc : REq c c') (hs : REq s s') :
    rmEq 2 (rmPt X c s) (rmPt X c' s') := fun i j _ _ =>
  ⟨eA (eM (cK _) hc' (eqv_refl ratR ratPos _) hc) (eM (cK _) hs' (eqv_refl ratR ratPos _) hs),
   eM (cK _) hs' (eqv_refl ratR ratPos _) hs⟩

theorem ci00 : ci 0 0 = ratR.one := rfl
theorem ci01 : ci 0 1 = ratR.zero := rfl
theorem ci10 : ci 1 0 = ratR.zero := rfl
theorem ci11 : ci 1 1 = ratR.one := rfl

theorem lt2 : ∀ {i : Nat}, i < 2 → i = 0 ∨ i = 1
  | 0, _ => Or.inl rfl
  | 1, _ => Or.inr rfl
  | k + 2, h => absurd h (Nat.not_succ_le_zero k ∘ Nat.le_of_succ_le_succ ∘ Nat.le_of_succ_le_succ)

/-- the product of two points, at one index -/
theorem pt_mul_n (X : LM) (e : Ent X) (c1 s1 c2 s2 : RS) (i j : Nat) (hi : i < 2) (hj : j < 2) (n : Nat) :
    (rmMul 2 (rmPt X c1 s1) (rmPt X c2 s2) i j).1 n =
      (rmPt X (fun n => sub ratR (ratR.mul (c1 n) (c2 n)) (ratR.mul (dl X) (ratR.mul (s1 n) (s2 n))))
        (fun n => ratR.add (ratR.mul (c1 n) (s2 n)) (ratR.mul (s1 n) (c2 n))) i j).1 n ∧
    (rmMul 2 (rmPt X c1 s1) (rmPt X c2 s2) i j).2 n =
      (rmPt X (fun n => sub ratR (ratR.mul (c1 n) (c2 n)) (ratR.mul (dl X) (ratR.mul (s1 n) (s2 n))))
        (fun n => ratR.add (ratR.mul (c1 n) (s2 n)) (ratR.mul (s1 n) (c2 n))) i j).2 n := by
  rw [mul_re, mul_im]
  unfold rmPt dl
  dsimp only
  have r00 := e.r00
  have r11 := e.r11
  have r10 := e.r10
  have i10 := e.i10
  have i11 := e.i11
  rcases lt2 hi with h1 | h1 <;> rcases lt2 hj with h2 | h2 <;> subst h1 <;> subst h2
  · rw [ci00, ci10, ci01, r00, r10, i10]
    constructor <;> ((try unfold sub); lib_ring)
  · rw [ci00, ci01, ci11, r00, r11, i11]
    constructor <;> ((try unfold sub); lib_ring)
  · rw [ci10, ci00, ci11, r00, r10, r11, i10, i11]
    constructor <;> ((try unfold sub); lib_ring)
  · rw [ci10, ci01, ci11, r10, r11, i10, i11]
    constructor <;> ((try unfold sub); lib_ring)

/-- **(c1 I + s1 X)(c2 I + s2 X) = (c1 c2 − δ s1 s2) I + (c1 s2 + s1 c2) X** -/
theorem pt_mul (X : LM) (e : Ent X) (c1 s1 c2 s2 : RS) :
    rmEq 2 (rmMul 2 (rmPt X c1 s1) (rmPt X c2 s2))
      (rmPt X (fun n => sub ratR (ratR.mul (c1 n) (c2 n)) (ratR.mul (dl X) (ratR.mul (s1 n) (s2 n))))
        (fun n => ratR.add (ratR.mul (c1 n) (s2 n)) (ratR.mul (s1 n) (c2 n)))) := fun i j hi hj =>
  ⟨eqv_ev ⟨0, fun n _ => (pt_mul_n X e c1 s1 c2 s2 i j hi hj n).1⟩,
   eqv_ev ⟨0, fun n _ => (pt_mul_n X e c1 s1 c2 s2 i j hi hj n).2⟩⟩

end Open.YangMillsC.ExpPt

#print axioms Open.YangMillsC.ExpPt.exp_pt
#print axioms Open.YangMillsC.ExpPt.cK
#print axioms Open.YangMillsC.ExpPt.pt_cauchy
#print axioms Open.YangMillsC.ExpPt.pt_congr
#print axioms Open.YangMillsC.ExpPt.ci00
#print axioms Open.YangMillsC.ExpPt.lt2
#print axioms Open.YangMillsC.ExpPt.pt_mul_n
#print axioms Open.YangMillsC.ExpPt.pt_mul
