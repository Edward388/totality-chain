/-
  ym/GSRun — T45C-CL1-G-e step 3: the Gram–Schmidt run over a list of candidates.  A state is an orthogonal family
  (us, n, L); a candidate p with keep flag true is orthogonalised against the family (ym/GSIter.gs_ext) and appended,
  with flag false it is skipped (the dependent members with h(v v) = 0).  The flags are a certificate: the run is
  valid when every kept candidate has h(v v) ≠ 0 at the state where it is met (the predicate Good).  Then the final
  family is orthogonal with nonzero norms, whatever the candidate list.
    St        the state (us, n, L)
    vOf       the orthogonalised candidate p − Σ_{i<L} (h(p u_i)/n_i) u_i
    step      one candidate
    run       the whole list
    Inv       OnlyX members, orthogonal below L with norms n, n_i ≠ 0
    step_inv  one step keeps Inv
    run_inv   the run keeps Inv
    inv_nil   the empty family satisfies Inv
  Lean 4 core only, no axioms.
-/
import ym.GSIter

namespace GSRun

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem HaarGenP

structure St where
  us : Nat → MP
  n : Nat → Q
  L : Nat

def vOf (h : MP → Q) (s : St) (p : MP) : MP := mpAdd p (GCharP.wsum (GSStep.gsA h p s.us s.n) s.us s.L)

def step (h : MP → Q) (s : St) (p : MP) (keep : Bool) : St :=
  cond keep ⟨GSIter.upd s.us s.L (vOf h s p), GSIter.upd s.n s.L (h (mpMul (vOf h s p) (vOf h s p))), s.L + 1⟩ s

def run (h : MP → Q) : St → List (MP × Bool) → St
  | s, [] => s
  | s, c :: cs => run h (step h s c.1 c.2) cs

def Good (h : MP → Q) : St → List (MP × Bool) → Prop
  | _, [] => True
  | s, c :: cs => (c.2 = true → h (mpMul (vOf h s c.1) (vOf h s c.1)) ≠ ratR.zero) ∧ Good h (step h s c.1 c.2) cs

def Inv (G : GG) (h : MP → Q) (s : St) : Prop :=
  (∀ i, OnlyX G.N (s.us i)) ∧
  (∀ i j, i < s.L → j < s.L → h (mpMul (s.us i) (s.us j)) = cond (Nat.beq i j) (s.n i) ratR.zero) ∧
  (∀ i, i < s.L → s.n i ≠ ratR.zero)

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

theorem only_upd (us : Nat → MP) (hu : ∀ i, OnlyX G.N (us i)) (L : Nat) (v : MP) (hv : OnlyX G.N v) (i : Nat) :
    OnlyX G.N (GSIter.upd us L v i) := by
  unfold GSIter.upd
  generalize Nat.beq i L = b
  cases b
  · exact hu i
  · exact hv

theorem only_vOf (s : St) (hs : ∀ i, OnlyX G.N (s.us i)) (p : MP) (hp : OnlyX G.N p) : OnlyX G.N (vOf h s p) :=
  HaarGenS.onlyX_app G.N _ _ hp (GCharP.only_wsum G _ s.us hs s.L)

include hh in
/-- **one candidate keeps the invariant** -/
theorem step_inv (s : St) (hs : Inv G h s) (p : MP) (hp : OnlyX G.N p) (keep : Bool)
    (hk : keep = true → h (mpMul (vOf h s p) (vOf h s p)) ≠ ratR.zero) : Inv G h (step h s p keep) := by
  cases keep with
  | false => exact hs
  | true =>
    have hs' : (∀ i, OnlyX G.N (s.us i)) ∧
        (∀ i j, i < s.L → j < s.L → h (mpMul (s.us i) (s.us j)) = cond (Nat.beq i j) (s.n i) ratR.zero) ∧
        (∀ i, i < s.L → s.n i ≠ ratR.zero) := hs
    obtain ⟨hu, ho, hn⟩ := hs'
    have hv := only_vOf G h s hu p hp
    have k := hk rfl
    show Inv G h ⟨GSIter.upd s.us s.L (vOf h s p), GSIter.upd s.n s.L (h (mpMul (vOf h s p) (vOf h s p))), s.L + 1⟩
    unfold Inv
    refine ⟨only_upd G s.us hu s.L _ hv, ?_, ?_⟩
    · exact GSIter.gs_ext G h hh p hp s.us hu s.n s.L ho hn
    · intro i hi
      cases GSIter.lt_succ_cases i s.L hi with
      | inl ei => show GSIter.upd s.n s.L _ i ≠ ratR.zero; rw [ei, GSIter.upd_eq s.n s.L]; exact k
      | inr li => show GSIter.upd s.n s.L _ i ≠ ratR.zero; rw [GSIter.upd_lt s.n s.L _ i li]; exact hn i li

include hh in
/-- **the run keeps the invariant** -/
theorem run_inv : ∀ (cs : List (MP × Bool)) (s : St), Inv G h s → (∀ c, c ∈ cs → OnlyX G.N c.1) → Good h s cs →
    Inv G h (run h s cs)
  | [], _, hs, _, _ => hs
  | c :: cs, s, hs, hc, hg => by
    have hg' : (c.2 = true → h (mpMul (vOf h s c.1) (vOf h s c.1)) ≠ ratR.zero) ∧ Good h (step h s c.1 c.2) cs := hg
    exact run_inv cs (step h s c.1 c.2) (step_inv G h hh s hs c.1 (hc c (List.Mem.head _)) c.2 hg'.1)
      (fun c' hc' => hc c' (List.Mem.tail _ hc')) hg'.2

/-- the empty family -/
theorem inv_nil (us : Nat → MP) (hu : ∀ i, OnlyX G.N (us i)) (n : Nat → Q) : Inv G h ⟨us, n, 0⟩ := by
  unfold Inv
  exact ⟨hu, fun _ _ hi _ => absurd hi (Nat.not_lt_zero _), fun _ hi => absurd hi (Nat.not_lt_zero _)⟩

end

end GSRun

#print axioms GSRun.only_upd
#print axioms GSRun.only_vOf
#print axioms GSRun.step_inv
#print axioms GSRun.run_inv
#print axioms GSRun.inv_nil
