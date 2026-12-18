/-
  ym/PtCls — T45C-CL1-G-e step (e9): the orthogonal family consists of class functions.  A polynomial f in one matrix
  is a class function at points if f(Y V Y*) = f(V) for every rational matrix V and every rational point Y of G.
  The averages R(m) have this property (ym/ConjInv.conj_inv, right invariance of the Haar integral), it is kept by
  linear combinations, hence by every step of the Gram–Schmidt run, so every member of the family of ym/AutoRun is a
  class function.  With ClassAlg.ser_pars the truncated one-plaquette weight of every gauge group is expanded in an
  orthogonal family of class functions.
    PtCls                  the property
    pt_nil, pt_add, pt_scale, pt_wsum   linear combinations
    rest_one               the second matrix of the one-link configuration [σ] is σ
    pt_cand                the averages R(m) are class functions
    pt_step, pt_run        the run keeps the property
    pt_fam                 **every member of the family of a class polynomial is a class function**
  Lean 4 core only, no axioms.
-/
import ym.ClassAlg

namespace PtCls

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.PartH HaarGenP HaarGenI HaarGenJ
  PlaqAlg MatEval GSRun AutoRun

section
variable (G : GG)

/-- f(Y V Y*) = f(V) for the rational points Y of G (Y read from the second matrix of τ) -/
def PtCls (f : MP) : Prop := ∀ τ σ σ' : Nat → Q, (∀ g, g ∈ G.at (2 * G.N * G.N) → evP τ g = zeroQ) →
  ConjInv.MEq G.N (evCM σ' (cmVar G.N 0))
    (ConjInv.conjQ G.N (evCM τ (cmVar G.N (2 * G.N * G.N))) (evCM σ (cmVar G.N 0))) → evP σ' f = evP σ f

theorem pt_nil : PtCls G [] := fun _ _ _ _ _ => rfl

theorem pt_add (f g : MP) (hf : PtCls G f) (hg : PtCls G g) : PtCls G (mpAdd f g) := fun τ σ σ' hY hW => by
  rw [evP_add, evP_add, hf τ σ σ' hY hW, hg τ σ σ' hY hW]

theorem pt_scale (a : Q) (f : MP) (hf : PtCls G f) : PtCls G (mpScale a [] f) := fun τ σ σ' hY hW => by
  rw [evP_scale, evP_scale, hf τ σ σ' hY hW]
  rfl

theorem pt_wsum (a : Nat → Q) (us : Nat → MP) (hu : ∀ i, PtCls G (us i)) : ∀ n, PtCls G (GCharP.wsum a us n)
  | 0 => pt_nil G
  | n + 1 => pt_add G _ _ (pt_wsum a us hu n) (pt_scale G (a n) _ (hu n))

/-- the second matrix of the valuation of [σ] is the first matrix of σ -/
theorem rest_one (σ : Nat → Q) :
    ConjInv.MEq G.N (evCM (restV G [σ]) (cmVar G.N (2 * G.N * G.N))) (evCM σ (cmVar G.N 0)) := fun i j hi hj => by
  rw [ev_cmVar, ev_cmVar]
  have k : ∀ u, isX G.N u = true → restV G [σ] (2 * G.N * G.N + u) = σ u := fun u hu => by
    show cond (Nat.blt (2 * G.N * G.N + u - 2 * G.N * G.N) (2 * G.N * G.N)) (σ (2 * G.N * G.N + u - 2 * G.N * G.N)) _ = σ u
    rw [LibNatSub.add_sub_l]
    have hu' : Nat.blt u (2 * G.N * G.N) = true := hu
    rw [hu']
    rfl
  have h0 := k (2 * (i * G.N + j)) (CandPoly.isX_lt _ _ (coord_lt0 G.N i j hi hj))
  have h1 := k (2 * (i * G.N + j) + 1) (CandPoly.isX_lt _ _ (coord_lt1 G.N i j hi hj))
  show (restV G [σ] (2 * G.N * G.N + 2 * (i * G.N + j)), restV G [σ] (2 * G.N * G.N + (2 * (i * G.N + j) + 1))) = _
  rw [h0, h1, Nat.zero_add]

variable (h : MP → Q) (hh : HaarOK G h)

include hh in
/-- **the averages of the monomials are class functions** -/
theorem pt_cand (m : List Nat) : PtCls G (CandPoly.cand G h m) := fun τ σ σ' hY hW => by
  rw [← CandPoly.ev_cand G h m σ', ← CandPoly.ev_cand G h m σ, Reyn.ev_reyn G h hh, Reyn.ev_reyn G h hh]
  refine ConjInv.conj_inv G h hh [(oneQ, m)] τ (restV G [σ]) (restV G [σ']) hY ?_
  exact ConjInv.meq_trans (rest_one G σ') (ConjInv.meq_trans hW
    (ConjInv.conj_congr G.N (ConjInv.meq_refl G.N _) (ConjInv.meq_symm (rest_one G σ))))

theorem pt_step (s : St) (hs : ∀ i, PtCls G (s.us i)) (p : MP) (hp : PtCls G p) (keep : Bool) :
    ∀ i, PtCls G ((step h s p keep).us i) := by
  cases keep with
  | false => exact hs
  | true =>
    intro i
    show PtCls G (GSIter.upd s.us s.L (vOf h s p) i)
    have hv : PtCls G (vOf h s p) := pt_add G _ _ hp (pt_wsum G _ s.us hs s.L)
    unfold GSIter.upd
    generalize Nat.beq i s.L = b
    cases b
    · exact hs i
    · exact hv

theorem pt_run : ∀ (cs : List (MP × Bool)) (s : St), (∀ i, PtCls G (s.us i)) → (∀ c, c ∈ cs → PtCls G c.1) →
    ∀ i, PtCls G ((run h s cs).us i)
  | [], _, hs, _ => hs
  | c :: cs, s, hs, hc =>
    pt_run cs (step h s c.1 c.2) (pt_step G h s hs c.1 (hc c (List.Mem.head _)) c.2)
      (fun c' h' => hc c' (List.Mem.tail _ h'))

include hh in
theorem pt_cands : ∀ (f p : MP), p ∈ cands G h f → PtCls G p
  | [], _, hp => nomatch hp
  | s :: r, p, hp => by
    change p ∈ CandPoly.cand G h s.2 :: cands G h r at hp
    cases hp with
    | head => exact pt_cand G h hh s.2
    | tail _ h' => exact pt_cands r p h'

include hh in
/-- **every member of the orthogonal family of f is a class function at the points of G** -/
theorem pt_fam (f : MP) (i : Nat) : PtCls G ((fam h (cands G h f)).us i) :=
  pt_run G h _ st0 (fun _ => pt_nil G) (fun c hc => pt_cands G h hh f c.1 (auto_fst h _ st0 c hc)) i

end

end PtCls

#print axioms PtCls.pt_add
#print axioms PtCls.pt_scale
#print axioms PtCls.pt_wsum
#print axioms PtCls.rest_one
#print axioms PtCls.pt_cand
#print axioms PtCls.pt_step
#print axioms PtCls.pt_run
#print axioms PtCls.pt_cands
#print axioms PtCls.pt_fam
