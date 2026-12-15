/-
  ym/ClassRep — T45C-CL1-G-e step (e3 + e4 joined): a class polynomial is represented by the orthogonal family
  produced by the Gram–Schmidt run over the conjugation averages of its monomials:
      h(f q) = Σ_{i<L} b_i h(u_i q)        for every polynomial q in the first matrix,
  when f is a class function (Reyn.reyn_class), every average R(m) of a monomial of f has a polynomial form cand m
  in the first matrix, and every cand m is a candidate of the run (with the Good2 certificate of ym/GSRep).
  The chain of values is
      f(σ) = (shiftB 0 f)[σ] = R f [σ] = Σ a · R(m)[σ] = (Σ a · cand m)(σ)
  (HaarGenJ.evC_shiftB0, Reyn.reyn_class, ReynSpan.reyn_span), and representations are closed under sums,
  scalings and value equality.
    sum_add, sum_scale   Σ (b + b') x = Σ b x + Σ b' x,  Σ (a b) x = a Σ b x
    h_nil                h [] = 0
    rep_nil, rep_add, rep_scale, rep_congr   representations are linear and see only values
    comb                 Σ a · cand m over the terms of f
    only_comb, rep_comb, ev_comb
    class_rep            **a class polynomial is represented by the family after the run**
  Lean 4 core only, no axioms.
-/
import ym.ReynSpan
import ym.GSRep

namespace ClassRep

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.PartH HaarGenP HaarGenI HaarGenJ
  GSRun GSRep

theorem sum_add (b b' x : Nat → Q) : ∀ n, ExpProdE.sumR ratR (fun i => ratR.mul (ratR.add (b i) (b' i)) (x i)) n =
    ratR.add (ExpProdE.sumR ratR (fun i => ratR.mul (b i) (x i)) n) (ExpProdE.sumR ratR (fun i => ratR.mul (b' i) (x i)) n)
  | 0 => by show ratR.zero = ratR.add ratR.zero ratR.zero; lib_ring
  | n + 1 => by
    show ratR.add (ExpProdE.sumR ratR (fun i => ratR.mul (ratR.add (b i) (b' i)) (x i)) n) (ratR.mul (ratR.add (b n) (b' n)) (x n)) =
      ratR.add (ratR.add (ExpProdE.sumR ratR (fun i => ratR.mul (b i) (x i)) n) (ratR.mul (b n) (x n)))
        (ratR.add (ExpProdE.sumR ratR (fun i => ratR.mul (b' i) (x i)) n) (ratR.mul (b' n) (x n)))
    rw [sum_add b b' x n]
    lib_ring

theorem sum_scale (a : Q) (b x : Nat → Q) : ∀ n, ExpProdE.sumR ratR (fun i => ratR.mul (ratR.mul a (b i)) (x i)) n =
    ratR.mul a (ExpProdE.sumR ratR (fun i => ratR.mul (b i) (x i)) n)
  | 0 => by show ratR.zero = ratR.mul a ratR.zero; lib_ring
  | n + 1 => by
    show ratR.add (ExpProdE.sumR ratR (fun i => ratR.mul (ratR.mul a (b i)) (x i)) n) (ratR.mul (ratR.mul a (b n)) (x n)) =
      ratR.mul a (ratR.add (ExpProdE.sumR ratR (fun i => ratR.mul (b i) (x i)) n) (ratR.mul (b n) (x n)))
    rw [sum_scale a b x n]
    lib_ring

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
theorem h_nil : h [] = ratR.zero := by
  have e : h (mpScale zeroQ [] []) = mulQ zeroQ (h []) := hh.smul zeroQ []
  have e2 : h (mpScale zeroQ [] []) = h [] := rfl
  rw [e2] at e
  rw [e]
  show ratR.mul ratR.zero (h []) = ratR.zero
  lib_ring

include hh in
theorem rep_nil (s : St) : Rep G h s [] :=
  ⟨fun _ => ratR.zero, fun q _ => by
    show h [] = _
    rw [h_nil G h hh, GSBessel.sum_zero _ s.L (fun i _ => by show ratR.mul ratR.zero _ = ratR.zero; lib_ring)]⟩

include hh in
theorem rep_add (s : St) (p p' : MP) (hp : OnlyX G.N p) (hp' : OnlyX G.N p') (r : Rep G h s p) (r' : Rep G h s p') :
    Rep G h s (mpAdd p p') := by
  obtain ⟨b, hb⟩ := r
  obtain ⟨b', hb'⟩ := r'
  refine ⟨fun i => ratR.add (b i) (b' i), fun q hq => ?_⟩
  rw [h_addL G h hh p p' q hp hp' hq, hb q hq, hb' q hq]
  exact (sum_add b b' (fun i => h (mpMul (s.us i) q)) s.L).symm

include hh in
theorem rep_scale (s : St) (a : Q) (p : MP) (hp : OnlyX G.N p) (r : Rep G h s p) : Rep G h s (mpScale a [] p) := by
  obtain ⟨b, hb⟩ := r
  refine ⟨fun i => ratR.mul a (b i), fun q hq => ?_⟩
  have pe : PEq (mpMul (mpScale a [] p) q) (mpScale a [] (mpMul p q)) := fun ρ => by
    rw [evP_mul, evP_scale, evP_scale, evP_mul]
    generalize evP ρ p = P; generalize evP ρ q = V; generalize evMono ρ [] = E
    show ratR.mul (ratR.mul (ratR.mul a E) P) V = ratR.mul (ratR.mul a E) (ratR.mul P V)
    lib_ring
  rw [hh.congr _ _ (HaarGenS.onlyX_mul G.N _ _ (only_scale G a p hp) hq)
    (only_scale G a _ (HaarGenS.onlyX_mul G.N _ _ hp hq)) pe, hh.smul, hb q hq]
  exact (sum_scale a b (fun i => h (mpMul (s.us i) q)) s.L).symm

include hh in
theorem rep_congr (s : St) (p p' : MP) (hp : OnlyX G.N p) (hp' : OnlyX G.N p') (e : PEq p p') (r : Rep G h s p) :
    Rep G h s p' := by
  obtain ⟨b, hb⟩ := r
  refine ⟨b, fun q hq => ?_⟩
  have pe : PEq (mpMul p' q) (mpMul p q) := fun ρ => by rw [evP_mul, evP_mul, e ρ]
  rw [hh.congr _ _ (HaarGenS.onlyX_mul G.N _ _ hp' hq) (HaarGenS.onlyX_mul G.N _ _ hp hq) pe, hb q hq]

/-- Σ a · cand m over the terms of f -/
def comb (cand : List Nat → MP) : MP → MP
  | [] => []
  | (a, m) :: r => mpAdd (mpScale a [] (cand m)) (comb cand r)

theorem only_comb (cand : List Nat → MP) (hc : ∀ m, OnlyX G.N (cand m)) : ∀ f, OnlyX G.N (comb cand f)
  | [] => fun _ ht => nomatch ht
  | (a, m) :: r => HaarGenS.onlyX_app G.N _ _ (only_scale G a _ (hc m)) (only_comb cand hc r)

include hh in
theorem rep_comb (s : St) (cand : List Nat → MP) (hc : ∀ m, OnlyX G.N (cand m)) :
    ∀ f : MP, (∀ t, t ∈ f → Rep G h s (cand t.2)) → Rep G h s (comb cand f)
  | [], _ => rep_nil G h hh s
  | (a, m) :: r, hr =>
    rep_add G h hh s _ _ (only_scale G a _ (hc m)) (only_comb G cand hc r)
      (rep_scale G h hh s a _ (hc m) (hr (a, m) (List.Mem.head _)))
      (rep_comb s cand hc r (fun t ht => hr t (List.Mem.tail _ ht)))

include hh in
/-- the value of the combination is the combination of the averages -/
theorem ev_comb (cand : List Nat → MP) (σ : Nat → Q)
    (hcand : ∀ m, evC G.N (Reyn.reyn G h [(oneQ, m)]) [σ] = evP σ (cand m)) :
    ∀ f : MP, ReynSpan.rsum G h [σ] f = evP σ (comb cand f)
  | [] => rfl
  | (a, m) :: r => by
    show addQ (mulQ a (evC G.N (Reyn.reyn G h [(oneQ, m)]) [σ])) (ReynSpan.rsum G h [σ] r) =
      evP σ (mpAdd (mpScale a [] (cand m)) (comb cand r))
    rw [evP_add, evP_scale, hcand m, ev_comb cand σ hcand r]
    show ratR.add (ratR.mul a _) _ = ratR.add (ratR.mul (ratR.mul a ratR.one) _) _
    lib_ring

include hh in
/-- **a class polynomial is represented by the orthogonal family after the run over the averages of its
    monomials** -/
theorem class_rep (f : MP) (hf : OnlyX G.N f) (gs : List (Nat × MP × MP))
    (hgs : ∀ g, g ∈ gs → g.1 = 0 ∧ g.2.1 ∈ G.all ∧ OnlyX G.N g.2.1)
    (hcls : ∀ c', evC G.N (atM G.N (Reyn.conjM G.N) f) c' = evC G.N (mpAdd (shiftB G 1 f) (idealP G gs)) c')
    (cand : List Nat → MP) (hc : ∀ m, OnlyX G.N (cand m))
    (hcand : ∀ m σ, evC G.N (Reyn.reyn G h [(oneQ, m)]) [σ] = evP σ (cand m))
    (cs : List (MP × Bool)) (s : St) (hs : Inv G h s) (hcs : ∀ c, c ∈ cs → OnlyX G.N c.1) (hg : Good2 h s cs)
    (hin : ∀ t, t ∈ f → ∃ k : Bool, (cand t.2, k) ∈ cs) :
    Rep G h (run h s cs) f := by
  have rr := (run_rep G h hh cs s hs hcs hg).2
  have rc : Rep G h (run h s cs) (comb cand f) :=
    rep_comb G h hh (run h s cs) cand hc f (fun t ht => by
      obtain ⟨k, hk⟩ := hin t ht
      exact rr (cand t.2, k) hk)
  refine rep_congr G h hh _ _ _ (only_comb G cand hc f) hf (fun σ => ?_) rc
  have e1 : evC G.N (shiftB G 0 f) [σ] = evP σ f := evC_shiftB0 G f hf σ []
  have e2 : evC G.N (Reyn.reyn G h f) [σ] = evC G.N (shiftB G 0 f) [σ] := Reyn.reyn_class G h hh f gs hgs hcls [σ]
  have e3 : evC G.N (Reyn.reyn G h f) [σ] = ReynSpan.rsum G h [σ] f := ReynSpan.reyn_span G h hh [σ] f
  rw [← ev_comb G h hh cand σ (fun m => hcand m σ) f, ← e3, e2, e1]

end

end ClassRep

#print axioms ClassRep.sum_add
#print axioms ClassRep.sum_scale
#print axioms ClassRep.h_nil
#print axioms ClassRep.rep_nil
#print axioms ClassRep.rep_add
#print axioms ClassRep.rep_scale
#print axioms ClassRep.rep_congr
#print axioms ClassRep.only_comb
#print axioms ClassRep.rep_comb
#print axioms ClassRep.ev_comb
#print axioms ClassRep.class_rep
