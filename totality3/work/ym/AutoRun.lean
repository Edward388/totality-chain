/-
  ym/AutoRun — T45C-CL1-G-e step (e7): the Gram–Schmidt run without a certificate.  Being zero is decidable on Q, so
  the keep flags of the run can be computed: a candidate is kept exactly when its residual v has h(v v) ≠ 0.  The
  certificate Good2 of ym/GSRep then holds for every candidate list, and for every gauge group G with a Haar integral h
  and every finite list of candidates there is an orthogonal family with nonzero norms representing all class
  polynomials whose monomial averages are in the list.  Taking the averages of the monomials of f itself, every class
  polynomial is represented and satisfies the Parseval identity.
    nzI, nzQ            the decision x ≠ 0 on Z and on Q
    nz_true, nz_false   its correctness
    autoF               the candidate list with the computed flags
    auto_good           Good2 holds for the computed flags
    auto_mem, auto_fst  the candidates of autoF are those of the list
    st0, inv0           the empty state
    class_all           one family for all class polynomials over a candidate list
    class_one           every class polynomial is represented by a finite orthogonal family
    class_pars          **finite Parseval identity for every class polynomial of every gauge group**
  Lean 4 core only, no axioms.
-/
import ym.CandPoly
import ym.ClassPars

namespace AutoRun

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.PartH HaarGenP HaarGenI HaarGenJ
  GSRun GSRep

/-! ## deciding zero -/

def nzI : Int → Bool
  | .ofNat 0 => false
  | .ofNat (_ + 1) => true
  | .negSucc _ => true

def nzQ (x : Q) : Bool := nzI x.num

theorem zero_num : zeroQ.num = 0 := by
  have c := normQ_cross 0 1 (Nat.succ_le_succ (Nat.zero_le 0))
  have c' : zeroQ.num * Int.ofNat 1 = 0 * Int.ofNat zeroQ.den := c.symm
  calc zeroQ.num = zeroQ.num * Int.ofNat 1 := by lib_int
    _ = 0 * Int.ofNat zeroQ.den := c'
    _ = 0 := by lib_int

theorem nz_true (x : Q) (h : nzQ x = true) : x ≠ ratR.zero := fun e => by
  have e' : x = zeroQ := e
  unfold nzQ at h
  rw [e', zero_num] at h
  have h2 : false = true := h
  exact Bool.noConfusion h2

theorem nzI_false : ∀ z : Int, nzI z = false → z = 0
  | .ofNat 0, _ => rfl
  | .ofNat (_ + 1), h => Bool.noConfusion h
  | .negSucc _, h => Bool.noConfusion h

theorem nz_false (x : Q) (h : nzQ x = false) : x = ratR.zero := zero_eq x (nzI_false x.num h)

/-! ## the computed flags -/

/-- the candidates with their computed flags: keep exactly when the residual has nonzero norm -/
def autoF (h : MP → Q) : St → List MP → List (MP × Bool)
  | _, [] => []
  | s, p :: ps => (p, nzQ (h (mpMul (vOf h s p) (vOf h s p)))) ::
      autoF h (step h s p (nzQ (h (mpMul (vOf h s p) (vOf h s p))))) ps

theorem auto_good (h : MP → Q) : ∀ (ps : List MP) (s : St), Good2 h s (autoF h s ps)
  | [], _ => trivial
  | p :: ps, s => by
    show (nzQ (h (mpMul (vOf h s p) (vOf h s p))) = true → h (mpMul (vOf h s p) (vOf h s p)) ≠ ratR.zero) ∧
      (nzQ (h (mpMul (vOf h s p) (vOf h s p))) = false → h (mpMul (vOf h s p) (vOf h s p)) = ratR.zero) ∧
      Good2 h (step h s p (nzQ (h (mpMul (vOf h s p) (vOf h s p))))) (autoF h (step h s p (nzQ (h (mpMul (vOf h s p) (vOf h s p))))) ps)
    exact ⟨nz_true _, nz_false _, auto_good h ps _⟩

theorem auto_mem (h : MP → Q) (p : MP) : ∀ (ps : List MP) (s : St), p ∈ ps → ∃ k : Bool, (p, k) ∈ autoF h s ps
  | [], _, hp => nomatch hp
  | q :: ps, s, hp => by
    cases hp with
    | head => exact ⟨_, List.Mem.head _⟩
    | tail _ h' =>
      obtain ⟨k, hk⟩ := auto_mem h p ps (step h s q (nzQ (h (mpMul (vOf h s q) (vOf h s q))))) h'
      exact ⟨k, List.Mem.tail _ hk⟩

theorem auto_fst (h : MP → Q) : ∀ (ps : List MP) (s : St) (c : MP × Bool), c ∈ autoF h s ps → c.1 ∈ ps
  | [], _, _, hc => nomatch hc
  | q :: ps, s, c, hc => by
    change c ∈ (q, nzQ (h (mpMul (vOf h s q) (vOf h s q)))) ::
      autoF h (step h s q (nzQ (h (mpMul (vOf h s q) (vOf h s q))))) ps at hc
    cases hc with
    | head => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail _ (auto_fst h ps _ c h')

/-- the empty state -/
def st0 : St := ⟨fun _ => [], fun _ => ratR.zero, 0⟩

theorem inv0 (G : GG) (h : MP → Q) : Inv G h st0 := inv_nil G h (fun _ => []) (fun _ _ ht => nomatch ht) _

/-! ## class polynomials -/

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

/-- f is a class function on G: f(X V X*) = f(V) modulo the equations of G on X -/
def IsClass (f : MP) : Prop :=
  OnlyX G.N f ∧ ∃ gs : List (Nat × MP × MP),
    (∀ g, g ∈ gs → g.1 = 0 ∧ g.2.1 ∈ G.all ∧ OnlyX G.N g.2.1) ∧
    ∀ c', evC G.N (atM G.N (Reyn.conjM G.N) f) c' = evC G.N (mpAdd (shiftB G 1 f) (idealP G gs)) c'

/-- the family of a candidate list -/
def fam (ps : List MP) : St := run h st0 (autoF h st0 ps)

include hh in
theorem fam_inv (ps : List MP) (hps : ∀ p, p ∈ ps → OnlyX G.N p) : Inv G h (fam h ps) :=
  run_inv G h hh _ st0 (inv0 G h) (fun c hc => hps c.1 (auto_fst h ps st0 c hc))
    (good_of2 h _ st0 (auto_good h ps st0))

include hh in
/-- **one orthogonal family for all class polynomials over a candidate list** -/
theorem class_all (ps : List MP) (hps : ∀ p, p ∈ ps → OnlyX G.N p) (f : MP) (hf : IsClass G f)
    (hin : ∀ t, t ∈ f → CandPoly.cand G h t.2 ∈ ps) : Rep G h (fam h ps) f := by
  obtain ⟨ho, gs, hgs, hcls⟩ := hf
  exact CandPoly.class_rep_cand G h hh f ho gs hgs hcls (autoF h st0 ps) st0 (inv0 G h)
    (fun c hc => hps c.1 (auto_fst h ps st0 c hc)) (auto_good h ps st0)
    (fun t ht => auto_mem h _ ps st0 (hin t ht))

/-- the averages of the monomials of f -/
def cands : MP → List MP
  | [] => []
  | t :: r => CandPoly.cand G h t.2 :: cands r

theorem cands_mem : ∀ (f : MP) (t : Q × List Nat), t ∈ f → CandPoly.cand G h t.2 ∈ cands G h f
  | [], _, ht => nomatch ht
  | s :: r, t, ht => by
    cases ht with
    | head => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail _ (cands_mem r t h')

theorem cands_only : ∀ (f p : MP), p ∈ cands G h f → OnlyX G.N p
  | [], _, hp => nomatch hp
  | s :: r, p, hp => by
    change p ∈ CandPoly.cand G h s.2 :: cands G h r at hp
    cases hp with
    | head => exact CandPoly.only_cand G h s.2
    | tail _ h' => exact cands_only r p h'

include hh in
/-- every class polynomial is represented by a finite orthogonal family with nonzero norms -/
theorem class_one (f : MP) (hf : IsClass G f) :
    Inv G h (fam h (cands G h f)) ∧ Rep G h (fam h (cands G h f)) f :=
  ⟨fam_inv G h hh _ (cands_only G h f), class_all G h hh _ (cands_only G h f) f hf (cands_mem G h f)⟩

include hh in
/-- **finite Parseval identity**: for every class polynomial f and every polynomial q, with (u_i, n_i)_{i<L} the
    orthogonal family of f, h(f q) = Σ_{i<L} (h(f u_i)/n_i) h(q u_i) -/
theorem class_pars (f : MP) (hf : IsClass G f) (q : MP) (hq : OnlyX G.N q) :
    h (mpMul f q) = ExpProdE.sumR ratR
      (fun i => ratR.mul (ratR.mul (h (mpMul f ((fam h (cands G h f)).us i))) (invQ ((fam h (cands G h f)).n i)))
        (h (mpMul q ((fam h (cands G h f)).us i)))) (fam h (cands G h f)).L :=
  ClassPars.pars G h hh _ (class_one G h hh f hf).1 f (class_one G h hh f hf).2 q hq

end

end AutoRun

#print axioms AutoRun.zero_num
#print axioms AutoRun.nz_true
#print axioms AutoRun.nz_false
#print axioms AutoRun.auto_good
#print axioms AutoRun.auto_mem
#print axioms AutoRun.auto_fst
#print axioms AutoRun.inv0
#print axioms AutoRun.fam_inv
#print axioms AutoRun.class_all
#print axioms AutoRun.cands_mem
#print axioms AutoRun.cands_only
#print axioms AutoRun.class_one
#print axioms AutoRun.class_pars
