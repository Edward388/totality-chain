/-
  ym/GSRep — T45C-CL1-G-e step (e4, finite part): after the Gram–Schmidt run every candidate is represented by the
  final orthogonal family: for some coefficients b,
      h(p q) = Σ_{i<L} b_i h(u_i q)        for every polynomial q in the first matrix.
  Kept candidates are their orthogonalised vector plus a combination of the earlier members; skipped candidates
  carry the certificate h(v v) = 0 and are combinations by GSNull.complete.  With the candidates R(m) of degree
  ≤ d (ym/ReynSpan) this is the completeness of the orthogonal family on the class polynomials of degree ≤ d.
    Rep        p is represented by the family of the state
    sum_neg    Σ (−a_i) x_i = −Σ a_i x_i
    rep_mono   appending a member keeps every representation
    rep_new    a kept candidate is represented after its step
    rep_null   a skipped candidate with h(v v) = 0 is represented before (and after) its step
    Good2      the certificate: kept ⇒ h(v v) ≠ 0, skipped ⇒ h(v v) = 0
    run_rep    after the run, every earlier representation survives and every candidate is represented
  Lean 4 core only, no axioms.
-/
import ym.GSRun
import ym.GSNull

namespace GSRep

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem HaarGenP GSRun

theorem sum_neg (a x : Nat → Q) : ∀ n, ExpProdE.sumR ratR (fun i => ratR.mul (ratR.neg (a i)) (x i)) n =
    ratR.neg (ExpProdE.sumR ratR (fun i => ratR.mul (a i) (x i)) n)
  | 0 => by show ratR.zero = ratR.neg ratR.zero; lib_ring
  | n + 1 => by
    show ratR.add (ExpProdE.sumR ratR (fun i => ratR.mul (ratR.neg (a i)) (x i)) n) (ratR.mul (ratR.neg (a n)) (x n)) =
      ratR.neg (ratR.add (ExpProdE.sumR ratR (fun i => ratR.mul (a i) (x i)) n) (ratR.mul (a n) (x n)))
    rw [sum_neg a x n]
    lib_ring

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

/-- p is represented by the family of s -/
def Rep (s : St) (p : MP) : Prop :=
  ∃ b : Nat → Q, ∀ q, OnlyX G.N q →
    h (mpMul p q) = ExpProdE.sumR ratR (fun i => ratR.mul (b i) (h (mpMul (s.us i) q))) s.L

/-- appending a member keeps a representation -/
theorem rep_mono (s : St) (p v : MP) (nv : Q) (hr : Rep G h s p) :
    Rep G h ⟨GSIter.upd s.us s.L v, GSIter.upd s.n s.L nv, s.L + 1⟩ p := by
  obtain ⟨b, hb⟩ := hr
  refine ⟨GSIter.upd b s.L ratR.zero, fun q hq => ?_⟩
  rw [hb q hq]
  show ExpProdE.sumR ratR (fun i => ratR.mul (b i) (h (mpMul (s.us i) q))) s.L =
    ratR.add (ExpProdE.sumR ratR (fun i => ratR.mul (GSIter.upd b s.L ratR.zero i) (h (mpMul (GSIter.upd s.us s.L v i) q))) s.L)
      (ratR.mul (GSIter.upd b s.L ratR.zero s.L) (h (mpMul (GSIter.upd s.us s.L v s.L) q)))
  have e : ExpProdE.sumR ratR (fun i => ratR.mul (GSIter.upd b s.L ratR.zero i) (h (mpMul (GSIter.upd s.us s.L v i) q))) s.L =
      ExpProdE.sumR ratR (fun i => ratR.mul (b i) (h (mpMul (s.us i) q))) s.L :=
    GChar.sumR_congr_lt ratR _ _ s.L (fun i hi => by
      show ratR.mul (GSIter.upd b s.L ratR.zero i) (h (mpMul (GSIter.upd s.us s.L v i) q)) = ratR.mul (b i) (h (mpMul (s.us i) q))
      rw [GSIter.upd_lt b s.L ratR.zero i hi, GSIter.upd_lt s.us s.L v i hi])
  rw [e, GSIter.upd_eq b s.L ratR.zero]
  lib_ring

include hh in
/-- h((p + W) q) = h(p q) + h(W q) -/
theorem h_addL (p W q : MP) (hp : OnlyX G.N p) (hW : OnlyX G.N W) (hq : OnlyX G.N q) :
    h (mpMul (mpAdd p W) q) = ratR.add (h (mpMul p q)) (h (mpMul W q)) := by
  have pe : PEq (mpMul (mpAdd p W) q) (mpAdd (mpMul p q) (mpMul W q)) := fun ρ => by
    rw [evP_mul, evP_add, evP_add, evP_mul, evP_mul]
    generalize evP ρ p = P; generalize evP ρ W = U; generalize evP ρ q = V
    q_ring
  rw [hh.congr _ _ (HaarGenS.onlyX_mul G.N _ _ (HaarGenS.onlyX_app G.N _ _ hp hW) hq)
    (HaarGenS.onlyX_app G.N _ _ (HaarGenS.onlyX_mul G.N _ _ hp hq) (HaarGenS.onlyX_mul G.N _ _ hW hq)) pe, hh.add]
  rfl

include hh in
/-- **a kept candidate is represented after its step** -/
theorem rep_new (s : St) (hu : ∀ i, OnlyX G.N (s.us i)) (p : MP) (hp : OnlyX G.N p) :
    Rep G h (step h s p true) p := by
  have ow := GCharP.only_wsum G (GSStep.gsA h p s.us s.n) s.us hu s.L
  refine ⟨GSIter.upd (fun i => ratR.neg (GSStep.gsA h p s.us s.n i)) s.L ratR.one, fun q hq => ?_⟩
  show h (mpMul p q) =
    ratR.add (ExpProdE.sumR ratR (fun i => ratR.mul (GSIter.upd (fun i => ratR.neg (GSStep.gsA h p s.us s.n i)) s.L ratR.one i)
        (h (mpMul (GSIter.upd s.us s.L (vOf h s p) i) q))) s.L)
      (ratR.mul (GSIter.upd (fun i => ratR.neg (GSStep.gsA h p s.us s.n i)) s.L ratR.one s.L)
        (h (mpMul (GSIter.upd s.us s.L (vOf h s p) s.L) q)))
  have e : ExpProdE.sumR ratR (fun i => ratR.mul (GSIter.upd (fun i => ratR.neg (GSStep.gsA h p s.us s.n i)) s.L ratR.one i)
        (h (mpMul (GSIter.upd s.us s.L (vOf h s p) i) q))) s.L =
      ExpProdE.sumR ratR (fun i => ratR.mul (ratR.neg (GSStep.gsA h p s.us s.n i)) (h (mpMul (s.us i) q))) s.L :=
    GChar.sumR_congr_lt ratR _ _ s.L (fun i hi => by
      show ratR.mul (GSIter.upd (fun i => ratR.neg (GSStep.gsA h p s.us s.n i)) s.L ratR.one i)
          (h (mpMul (GSIter.upd s.us s.L (vOf h s p) i) q)) = ratR.mul (ratR.neg (GSStep.gsA h p s.us s.n i)) (h (mpMul (s.us i) q))
      rw [GSIter.upd_lt _ s.L ratR.one i hi, GSIter.upd_lt s.us s.L _ i hi])
  rw [e, GSIter.upd_eq _ s.L ratR.one, GSIter.upd_eq s.us s.L, sum_neg]
  have hv : h (mpMul (vOf h s p) q) = ratR.add (h (mpMul p q)) (h (mpMul (GCharP.wsum (GSStep.gsA h p s.us s.n) s.us s.L) q)) :=
    h_addL G h hh p _ q hp ow hq
  rw [hv, GSBessel.h_wsumQ G h hh _ s.us hu q hq s.L]
  lib_ring

include hh in
/-- **a skipped null candidate is represented** -/
theorem rep_null (s : St) (hu : ∀ i, OnlyX G.N (s.us i)) (p : MP) (hp : OnlyX G.N p)
    (h0 : h (mpMul (vOf h s p) (vOf h s p)) = ratR.zero) : Rep G h s p := by
  refine ⟨fun i => ratR.neg (GSStep.gsA h p s.us s.n i), fun q hq => ?_⟩
  have z := GSNull.complete G h hh p hp s.us hu s.n s.L h0 q hq
  show h (mpMul p q) = ExpProdE.sumR ratR (fun i => ratR.mul (ratR.neg (GSStep.gsA h p s.us s.n i)) (h (mpMul (s.us i) q))) s.L
  rw [sum_neg]
  have r : h (mpMul p q) = ratR.add (ratR.add (h (mpMul p q))
      (ExpProdE.sumR ratR (fun i => ratR.mul (GSStep.gsA h p s.us s.n i) (h (mpMul (s.us i) q))) s.L))
      (ratR.neg (ExpProdE.sumR ratR (fun i => ratR.mul (GSStep.gsA h p s.us s.n i) (h (mpMul (s.us i) q))) s.L)) := by
    lib_ring
  rw [z] at r
  rw [r]
  lib_ring

/-- the certificate of a run: kept ⇒ nonzero norm, skipped ⇒ zero norm -/
def Good2 : St → List (MP × Bool) → Prop
  | _, [] => True
  | s, c :: cs => (c.2 = true → h (mpMul (vOf h s c.1) (vOf h s c.1)) ≠ ratR.zero) ∧
      (c.2 = false → h (mpMul (vOf h s c.1) (vOf h s c.1)) = ratR.zero) ∧ Good2 (step h s c.1 c.2) cs

theorem good_of2 : ∀ (cs : List (MP × Bool)) (s : St), Good2 h s cs → Good h s cs
  | [], _, _ => trivial
  | c :: cs, s, hg => by
    have hg' : (c.2 = true → h (mpMul (vOf h s c.1) (vOf h s c.1)) ≠ ratR.zero) ∧
        (c.2 = false → h (mpMul (vOf h s c.1) (vOf h s c.1)) = ratR.zero) ∧ Good2 h (step h s c.1 c.2) cs := hg
    exact ⟨hg'.1, good_of2 cs (step h s c.1 c.2) hg'.2.2⟩

theorem rep_step (s : St) (p c : MP) (keep : Bool) (hr : Rep G h s p) : Rep G h (step h s c keep) p := by
  cases keep with
  | false => exact hr
  | true => exact rep_mono G h s p _ _ hr

include hh in
/-- **after the run every candidate is represented** -/
theorem run_rep : ∀ (cs : List (MP × Bool)) (s : St), Inv G h s → (∀ c, c ∈ cs → OnlyX G.N c.1) → Good2 h s cs →
    (∀ p, Rep G h s p → Rep G h (run h s cs) p) ∧ (∀ c, c ∈ cs → Rep G h (run h s cs) c.1)
  | [], _, _, _, _ => ⟨fun _ hp => hp, fun _ hc => nomatch hc⟩
  | c :: cs, s, hs, hc, hg0 => by
    have hg : (c.2 = true → h (mpMul (vOf h s c.1) (vOf h s c.1)) ≠ ratR.zero) ∧
        (c.2 = false → h (mpMul (vOf h s c.1) (vOf h s c.1)) = ratR.zero) ∧ Good2 h (step h s c.1 c.2) cs := hg0
    have hs3 : (∀ i, OnlyX G.N (s.us i)) ∧
        (∀ i j, i < s.L → j < s.L → h (mpMul (s.us i) (s.us j)) = cond (Nat.beq i j) (s.n i) ratR.zero) ∧
        (∀ i, i < s.L → s.n i ≠ ratR.zero) := hs
    have hc0 : OnlyX G.N c.1 := hc c (List.Mem.head _)
    have hs' := step_inv G h hh s hs c.1 hc0 c.2 hg.1
    have ih := run_rep cs (step h s c.1 c.2) hs' (fun c' h' => hc c' (List.Mem.tail _ h')) hg.2.2
    have hu : ∀ i, OnlyX G.N (s.us i) := hs3.1
    have self : Rep G h (step h s c.1 c.2) c.1 := by
      cases e : c.2 with
      | true => exact rep_new G h hh s hu c.1 hc0
      | false => exact rep_null G h hh s hu c.1 hc0 (hg.2.1 e)
    refine ⟨fun p hp => ih.1 p (rep_step G h s p c.1 c.2 hp), fun c' hc' => ?_⟩
    cases hc' with
    | head => exact ih.1 c.1 self
    | tail _ h' => exact ih.2 c' h'

end

end GSRep

#print axioms GSRep.sum_neg
#print axioms GSRep.rep_mono
#print axioms GSRep.h_addL
#print axioms GSRep.rep_new
#print axioms GSRep.rep_null
#print axioms GSRep.good_of2
#print axioms GSRep.rep_step
#print axioms GSRep.run_rep
