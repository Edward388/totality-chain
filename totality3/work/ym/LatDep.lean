/-
  ym/LatDep — T45C-CL1-G-e, sixth step of IrrSearch: the test vector determines the polynomial up to null ones.  In the
  run of ym/DualFam every candidate, kept or skipped, depends on the duals: if h(q θ_i) = 0 for every final dual θ_i
  then h(q p) = 0 for every candidate p.  So an integer (or rational) combination f of candidates with h(f θ_i) = 0
  for all i has norm zero, and two combinations with the same test vector differ by a null polynomial.  Together with
  ym/LatList this makes the norm-one vectors of the whole candidate lattice a finite set up to null polynomials.
    Dep          p depends on the duals of the state
    dep_keep     dependence survives a step that keeps a member
    dep_new      a kept candidate depends on the new duals
    dep_skip     a skipped candidate depends on the duals
    dep_run      **every candidate depends on the final duals**
    comb_null    a combination of candidates with zero test vector has norm zero
    vec_inj      **equal test vectors ⇒ the difference has norm zero**
  Lean 4 core only, no axioms.
-/
import ym.LatList

namespace LatDep

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP DualFam AutoRun

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

/-- p vanishes against everything that the duals vanish against -/
def Dep (s : DS) (p : MP) : Prop :=
  ∀ q, OnlyX G.N q → (∀ i, i < s.L → h (mpMul q (s.θ i)) = ratR.zero) → h (mpMul q p) = ratR.zero

include hh in
/-- the zeros of the new duals are zeros of the old duals and of v/c -/
theorem ext_zero (s : DS) (ho : OnlyD G s) (p : MP) (hp : OnlyX G.N p) (q : MP) (hq : OnlyX G.N q)
    (h0 : ∀ i, i < (ext h s p).L → h (mpMul q ((ext h s p).θ i)) = ratR.zero) :
    h (mpMul q (tD h s p)) = ratR.zero ∧ ∀ i, i < s.L → h (mpMul q (s.θ i)) = ratR.zero := by
  have ht : h (mpMul q (tD h s p)) = ratR.zero := by
    have a : h (mpMul q (GSIter.upd (oD h s p) s.L (tD h s p) s.L)) = ratR.zero := h0 s.L (Nat.lt_succ_self _)
    rw [GSIter.upd_eq] at a
    exact a
  refine ⟨ht, fun i hi => ?_⟩
  have a : h (mpMul q (GSIter.upd (oD h s p) s.L (tD h s p) i)) = ratR.zero := h0 i (Nat.lt_succ_of_lt hi)
  rw [GSIter.upd_lt _ _ _ i hi, h_oD G h hh s ho p q hp hq i, ht] at a
  rw [← a]
  generalize h (mpMul q (s.θ i)) = x
  generalize h (mpMul p (s.θ i)) = y
  lib_ring

include hh in
theorem dep_keep (s : DS) (ho : OnlyD G s) (p : MP) (hp : OnlyX G.N p) (r : MP) (hr : Dep G h s r) :
    Dep G h (ext h s p) r := fun q hq h0 =>
  hr q hq (ext_zero G h hh s ho p hp q hq h0).2

include hh in
theorem dep_new (s : DS) (ho : OnlyD G s) (p : MP) (hp : OnlyX G.N p) (hc : cD h s p ≠ ratR.zero) :
    Dep G h (ext h s p) p := fun q hq h0 => by
  obtain ⟨t0, o0⟩ := ext_zero G h hh s ho p hp q hq h0
  have hi : ratR.mul (cD h s p) (invQ (cD h s p)) = ratR.one := ratOF.mul_inv _ hc
  have v0 : h (mpMul q (vD h s p)) = ratR.zero := by
    rw [h_tD G h hh s ho p q hp hq] at t0
    have e : h (mpMul q (vD h s p)) =
        ratR.mul (cD h s p) (ratR.mul (invQ (cD h s p)) (h (mpMul q (vD h s p)))) := by
      have e1 : ratR.mul (cD h s p) (ratR.mul (invQ (cD h s p)) (h (mpMul q (vD h s p)))) =
          ratR.mul (ratR.mul (cD h s p) (invQ (cD h s p))) (h (mpMul q (vD h s p))) := by
        generalize h (mpMul q (vD h s p)) = y
        generalize invQ (cD h s p) = j
        generalize cD h s p = c
        lib_ring
      rw [e1, hi]
      generalize h (mpMul q (vD h s p)) = y
      lib_ring
    rw [e, t0]
    generalize cD h s p = c
    lib_ring
  rw [h_vD G h hh s ho p q hp hq, GSBessel.sum_zero _ s.L (fun i hi' => by
    show ratR.mul (ratR.neg (h (mpMul p (s.χ i)))) (h (mpMul q (s.θ i))) = ratR.zero
    rw [o0 i hi']
    generalize h (mpMul p (s.χ i)) = x
    lib_ring)] at v0
  rw [← v0]
  generalize h (mpMul q p) = x
  lib_ring

include hh in
theorem dep_skip (s : DS) (hs : DInv G h s) (p : MP) (hp : OnlyX G.N p) (hc : cD h s p = ratR.zero) :
    Dep G h s p := fun q hq h0 => by
  rw [null_skip G h hh s hs p hp hc q hq]
  exact GSBessel.sum_zero _ s.L (fun i hi => by
    show ratR.mul (h (mpMul p (s.χ i))) (h (mpMul q (s.θ i))) = ratR.zero
    rw [h0 i hi]
    generalize h (mpMul p (s.χ i)) = x
    lib_ring)

include hh in
theorem dep_step (s : DS) (ho : OnlyD G s) (p : MP) (hp : OnlyX G.N p) (r : MP) (hr : Dep G h s r) :
    Dep G h (dstep h s p) r := by
  unfold dstep
  cases nzQ (cD h s p) with
  | true => exact dep_keep G h hh s ho p hp r hr
  | false => exact hr

include hh in
/-- the candidate of the step depends on the new duals; the case split is the decidable equality of ℚ -/
theorem dep_self (s : DS) (hs : DInv G h s) (p : MP) (hp : OnlyX G.N p) : Dep G h (dstep h s p) p := by
  cases HaarGenS.q_dec (cD h s p) with
  | inl z => exact dep_step G h hh s hs.1 p hp p (dep_skip G h hh s hs p hp z)
  | inr ne =>
    unfold dstep
    cases e : nzQ (cD h s p) with
    | true => exact dep_new G h hh s hs.1 p hp ne
    | false => exact absurd (nz_false _ e) ne

include hh in
theorem dep_mono : ∀ (ps : List MP) (s : DS), DInv G h s → (∀ p, p ∈ ps → OnlyX G.N p) → ∀ r, Dep G h s r →
    Dep G h (drun h s ps) r
  | [], _, _, _, _, hr => hr
  | p :: ps, s, hs, hp, r, hr =>
    dep_mono ps (dstep h s p) (dstep_inv G h hh s hs p (hp p (List.Mem.head _)))
      (fun q hq => hp q (List.Mem.tail _ hq)) r (dep_step G h hh s hs.1 p (hp p (List.Mem.head _)) r hr)

include hh in
/-- **every candidate, kept or skipped, depends on the final duals** -/
theorem dep_run : ∀ (ps : List MP) (s : DS), DInv G h s → (∀ p, p ∈ ps → OnlyX G.N p) → ∀ r, r ∈ ps →
    Dep G h (drun h s ps) r
  | p :: ps, s, hs, hp, r, hr => by
    have hp0 := hp p (List.Mem.head _)
    have hs' := dstep_inv G h hh s hs p hp0
    have hp' : ∀ q, q ∈ ps → OnlyX G.N q := fun q hq => hp q (List.Mem.tail _ hq)
    cases hr with
    | head => exact dep_mono G h hh ps (dstep h s p) hs' hp' p (dep_self G h hh s hs p hp0)
    | tail _ h' => exact dep_run ps (dstep h s p) hs' hp' r h'

include hh in
/-- a combination of dependent polynomials with zero test vector has norm zero -/
theorem comb_null (s : DS) (a : Nat → Q) (p : Nat → MP) (hp : ∀ j, OnlyX G.N (p j)) (M : Nat)
    (hd : ∀ j, j < M → Dep G h s (p j))
    (h0 : ∀ i, i < s.L → h (mpMul (GCharP.wsum a p M) (s.θ i)) = ratR.zero) :
    h (mpMul (GCharP.wsum a p M) (GCharP.wsum a p M)) = ratR.zero := by
  have hf := GCharP.only_wsum G a p hp M
  rw [wsumR G h hh _ hf a p hp M]
  exact GSBessel.sum_zero _ M (fun j hj => by
    show ratR.mul (a j) (h (mpMul (GCharP.wsum a p M) (p j))) = ratR.zero
    rw [hd j hj _ hf h0]
    generalize a j = x
    lib_ring)

include hh in
/-- **two combinations with the same test vector differ by a null polynomial** -/
theorem vec_inj (s : DS) (hs : OnlyD G s) (a b : Nat → Q) (p : Nat → MP) (hp : ∀ j, OnlyX G.N (p j)) (M : Nat)
    (hd : ∀ j, j < M → Dep G h s (p j))
    (he : ∀ i, i < s.L → h (mpMul (GCharP.wsum a p M) (s.θ i)) = h (mpMul (GCharP.wsum b p M) (s.θ i))) :
    h (mpMul (GCharP.wsum (fun j => ratR.add (a j) (ratR.neg (b j))) p M)
      (GCharP.wsum (fun j => ratR.add (a j) (ratR.neg (b j))) p M)) = ratR.zero := by
  refine comb_null G h hh s _ p hp M hd (fun i hi => ?_)
  have e := he i hi
  rw [GSBessel.h_wsumQ G h hh a p hp _ (hs.2 i) M, GSBessel.h_wsumQ G h hh b p hp _ (hs.2 i) M] at e
  rw [GSBessel.h_wsumQ G h hh _ p hp _ (hs.2 i) M]
  have l : ∀ n, ExpProdE.sumR ratR (fun j => ratR.mul (ratR.add (a j) (ratR.neg (b j))) (h (mpMul (p j) (s.θ i)))) n =
      ratR.add (ExpProdE.sumR ratR (fun j => ratR.mul (a j) (h (mpMul (p j) (s.θ i)))) n)
        (ratR.neg (ExpProdE.sumR ratR (fun j => ratR.mul (b j) (h (mpMul (p j) (s.θ i)))) n)) := fun n => by
    induction n with
    | zero =>
      show ratR.zero = ratR.add ratR.zero (ratR.neg ratR.zero)
      lib_ring
    | succ n ih =>
      show ratR.add (ExpProdE.sumR ratR (fun j => ratR.mul (ratR.add (a j) (ratR.neg (b j))) (h (mpMul (p j) (s.θ i)))) n)
        (ratR.mul (ratR.add (a n) (ratR.neg (b n))) (h (mpMul (p n) (s.θ i)))) =
        ratR.add (ratR.add (ExpProdE.sumR ratR (fun j => ratR.mul (a j) (h (mpMul (p j) (s.θ i)))) n)
          (ratR.mul (a n) (h (mpMul (p n) (s.θ i)))))
          (ratR.neg (ratR.add (ExpProdE.sumR ratR (fun j => ratR.mul (b j) (h (mpMul (p j) (s.θ i)))) n)
            (ratR.mul (b n) (h (mpMul (p n) (s.θ i))))))
      rw [ih]
      generalize ExpProdE.sumR ratR (fun j => ratR.mul (a j) (h (mpMul (p j) (s.θ i)))) n = A
      generalize ExpProdE.sumR ratR (fun j => ratR.mul (b j) (h (mpMul (p j) (s.θ i)))) n = B
      generalize h (mpMul (p n) (s.θ i)) = y
      generalize a n = u
      generalize b n = v
      lib_ring
  rw [l M, e]
  generalize ExpProdE.sumR ratR (fun j => ratR.mul (b j) (h (mpMul (p j) (s.θ i)))) M = B
  lib_ring

end

end LatDep

#print axioms LatDep.ext_zero
#print axioms LatDep.dep_keep
#print axioms LatDep.dep_new
#print axioms LatDep.dep_skip
#print axioms LatDep.dep_self
#print axioms LatDep.dep_run
#print axioms LatDep.comb_null
#print axioms LatDep.vec_inj
