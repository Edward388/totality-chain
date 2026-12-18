/-
  ym/DualFam — T45C-CL1-G-e, third step of IrrSearch: dual polynomials exist.  Let χ_0 … χ_{L−1} have duals
  θ_0 … θ_{L−1}, h(χ_i θ_k) = δ_ik, and let p be a new candidate.  Put
      v = p − Σ_{i<L} h(p χ_i) θ_i,   c = h(p v).
  Then h(χ_k v) = 0 for k < L, and if c ≠ 0 the family χ, p has the duals θ_k − h(p θ_k) v/c (k < L) and v/c.  If
  c = 0 (and the θ_i vanish on everything the χ_i vanish on, which the construction keeps) then h(v v) = 0, so v acts
  as zero and p acts as the combination Σ h(p χ_i) θ_i.  Since ℚ has decidable equality the choice is computed, and
  every finite list of candidates contains a subfamily with duals on which the other candidates depend.  These duals
  are the hypothesis of ym/IrrBound and ym/IntBox.
    addR, scaleR, wsumR   linearity of h(a ·)
    vD, cD, v_orth        the residual and h(χ_k v) = 0
    Dual, Sp, DInv        the invariants
    dstep_keep            the step with c ≠ 0
    null_skip             the step with c = 0
    drun, drun_inv        the run over a candidate list
    dual_family           **every candidate list has a subfamily with dual polynomials**
  Lean 4 core only, no axioms.
-/
import ym.AutoRun
import ym.IrrBound

namespace DualFam

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP AutoRun

theorem beq_symm : ∀ i k : Nat, Nat.beq i k = Nat.beq k i
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | _ + 1, 0 => rfl
  | i + 1, k + 1 => beq_symm i k

structure DS where
  χ : Nat → MP
  θ : Nat → MP
  L : Nat

def vD (h : MP → Q) (s : DS) (p : MP) : MP := mpAdd p (GCharP.wsum (fun i => ratR.neg (h (mpMul p (s.χ i)))) s.θ s.L)

def cD (h : MP → Q) (s : DS) (p : MP) : Q := h (mpMul p (vD h s p))

/-- v/c -/
def tD (h : MP → Q) (s : DS) (p : MP) : MP := mpScale (invQ (cD h s p)) [] (vD h s p)

/-- the old duals corrected by the new one -/
def oD (h : MP → Q) (s : DS) (p : MP) (k : Nat) : MP :=
  mpAdd (s.θ k) (mpScale (ratR.neg (h (mpMul p (s.θ k)))) [] (tD h s p))

def ext (h : MP → Q) (s : DS) (p : MP) : DS :=
  ⟨GSIter.upd s.χ s.L p, GSIter.upd (oD h s p) s.L (tD h s p), s.L + 1⟩

def dstep (h : MP → Q) (s : DS) (p : MP) : DS := cond (nzQ (cD h s p)) (ext h s p) s

def drun (h : MP → Q) : DS → List MP → DS
  | s, [] => s
  | s, p :: ps => drun h (dstep h s p) ps

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
theorem addR (a b c : MP) (ha : OnlyX G.N a) (hb : OnlyX G.N b) (hc : OnlyX G.N c) :
    h (mpMul a (mpAdd b c)) = ratR.add (h (mpMul a b)) (h (mpMul a c)) := by
  have hbc := HaarGenS.onlyX_app G.N b c hb hc
  rw [GSIter.h_comm G h hh a _ ha hbc, GSRep.h_addL G h hh b c a hb hc ha, GSIter.h_comm G h hh b a hb ha,
    GSIter.h_comm G h hh c a hc ha]

include hh in
theorem scaleR (a b : MP) (x : Q) (ha : OnlyX G.N a) (hb : OnlyX G.N b) :
    h (mpMul a (mpScale x [] b)) = ratR.mul x (h (mpMul a b)) := by
  have pe : PEq (mpMul a (mpScale x [] b)) (mpScale x [] (mpMul a b)) := fun ρ => by
    rw [evP_mul, evP_scale, evP_scale, evP_mul]
    generalize evP ρ a = A; generalize evP ρ b = B; generalize evMono ρ [] = M
    q_ring
  rw [hh.congr _ _ (HaarGenS.onlyX_mul G.N _ _ ha (HaarGenI.only_scale G x b hb))
    (HaarGenI.only_scale G x _ (HaarGenS.onlyX_mul G.N _ _ ha hb)) pe, hh.smul]
  rfl

include hh in
theorem wsumR (q : MP) (hq : OnlyX G.N q) (a : Nat → Q) (θ : Nat → MP) (hθ : ∀ i, OnlyX G.N (θ i)) (L : Nat) :
    h (mpMul q (GCharP.wsum a θ L)) = ExpProdE.sumR ratR (fun i => ratR.mul (a i) (h (mpMul q (θ i)))) L := by
  rw [GSIter.h_comm G h hh q _ hq (GCharP.only_wsum G a θ hθ L), GSBessel.h_wsumQ G h hh a θ hθ q hq L]
  exact GChar.sumR_congr_lt ratR _ _ L (fun i _ => by rw [GSIter.h_comm G h hh (θ i) q (hθ i) hq])

/-- the polynomials of the state involve only the first matrix -/
def OnlyD (s : DS) : Prop := (∀ i, OnlyX G.N (s.χ i)) ∧ ∀ i, OnlyX G.N (s.θ i)

/-- h(χ_i θ_k) = δ_ik -/
def Dual (s : DS) : Prop :=
  ∀ i k, i < s.L → k < s.L → h (mpMul (s.χ i) (s.θ k)) = cond (Nat.beq i k) ratR.one ratR.zero

/-- the duals vanish on everything the family vanishes on -/
def Sp (s : DS) : Prop := ∀ q, OnlyX G.N q → (∀ k, k < s.L → h (mpMul q (s.χ k)) = ratR.zero) →
  ∀ i, i < s.L → h (mpMul q (s.θ i)) = ratR.zero

def DInv (s : DS) : Prop := OnlyD G s ∧ Dual h s ∧ Sp G h s

theorem only_vD (s : DS) (ho : OnlyD G s) (p : MP) (hp : OnlyX G.N p) : OnlyX G.N (vD h s p) :=
  HaarGenS.onlyX_app G.N _ _ hp (GCharP.only_wsum G _ s.θ ho.2 s.L)

theorem only_tD (s : DS) (ho : OnlyD G s) (p : MP) (hp : OnlyX G.N p) : OnlyX G.N (tD h s p) :=
  HaarGenI.only_scale G _ _ (only_vD G h s ho p hp)

include hh in
/-- h(q v) = h(q p) − Σ h(p χ_i) h(q θ_i) -/
theorem h_vD (s : DS) (ho : OnlyD G s) (p q : MP) (hp : OnlyX G.N p) (hq : OnlyX G.N q) :
    h (mpMul q (vD h s p)) = ratR.add (h (mpMul q p))
      (ExpProdE.sumR ratR (fun i => ratR.mul (ratR.neg (h (mpMul p (s.χ i)))) (h (mpMul q (s.θ i)))) s.L) := by
  show h (mpMul q (mpAdd p _)) = _
  rw [addR G h hh q p _ hq hp (GCharP.only_wsum G _ s.θ ho.2 s.L), wsumR G h hh q hq _ s.θ ho.2 s.L]

include hh in
/-- **the residual is orthogonal to the family** -/
theorem v_orth (s : DS) (hs : DInv G h s) (p : MP) (hp : OnlyX G.N p) (k : Nat) (hk : k < s.L) :
    h (mpMul (s.χ k) (vD h s p)) = ratR.zero := by
  obtain ⟨ho, hd, _⟩ := hs
  rw [h_vD G h hh s ho p (s.χ k) hp (ho.1 k)]
  have e : ExpProdE.sumR ratR (fun i => ratR.mul (ratR.neg (h (mpMul p (s.χ i)))) (h (mpMul (s.χ k) (s.θ i)))) s.L =
      ratR.neg (h (mpMul p (s.χ k))) := by
    refine Eq.trans (GChar.sumR_congr_lt ratR _
      (fun i => ratR.mul (ratR.neg (h (mpMul p (s.χ i)))) (cond (Nat.beq i k) ratR.one ratR.zero)) s.L
      (fun i hi => by rw [hd k i hk hi, beq_symm k i])) ?_
    exact GChar.sum_delta ratR (fun i => ratR.neg (h (mpMul p (s.χ i)))) k s.L hk
  rw [e, GSIter.h_comm G h hh (s.χ k) p (ho.1 k) hp]
  generalize h (mpMul p (s.χ k)) = x
  lib_ring

include hh in
theorem h_tD (s : DS) (ho : OnlyD G s) (p q : MP) (hp : OnlyX G.N p) (hq : OnlyX G.N q) :
    h (mpMul q (tD h s p)) = ratR.mul (invQ (cD h s p)) (h (mpMul q (vD h s p))) :=
  scaleR G h hh q _ _ hq (only_vD G h s ho p hp)

include hh in
theorem h_oD (s : DS) (ho : OnlyD G s) (p q : MP) (hp : OnlyX G.N p) (hq : OnlyX G.N q) (k : Nat) :
    h (mpMul q (oD h s p k)) =
      ratR.add (h (mpMul q (s.θ k))) (ratR.mul (ratR.neg (h (mpMul p (s.θ k)))) (h (mpMul q (tD h s p)))) := by
  have ht := only_tD G h s ho p hp
  show h (mpMul q (mpAdd (s.θ k) (mpScale _ [] (tD h s p)))) = _
  rw [addR G h hh q _ _ hq (ho.2 k) (HaarGenI.only_scale G _ _ ht), scaleR G h hh q _ _ hq ht]

include hh in
/-- **the extended family has duals** -/
theorem dstep_keep (s : DS) (hs : DInv G h s) (p : MP) (hp : OnlyX G.N p) (hc : cD h s p ≠ ratR.zero) :
    DInv G h (ext h s p) := by
  have hs' := hs
  obtain ⟨ho, hd, hsp⟩ := hs'
  have ht := only_tD G h s ho p hp
  have hoD : ∀ k, OnlyX G.N (oD h s p k) := fun k =>
    HaarGenS.onlyX_app G.N _ _ (ho.2 k) (HaarGenI.only_scale G _ _ ht)
  have hi : ratR.mul (cD h s p) (invQ (cD h s p)) = ratR.one := ratOF.mul_inv _ hc
  -- values of the new dual
  have t1 : ∀ i, i < s.L → h (mpMul (s.χ i) (tD h s p)) = ratR.zero := fun i hil => by
    rw [h_tD G h hh s ho p (s.χ i) hp (ho.1 i), v_orth G h hh s hs p hp i hil]
    generalize invQ (cD h s p) = j
    lib_ring
  have t2 : h (mpMul p (tD h s p)) = ratR.one := by
    rw [h_tD G h hh s ho p p hp hp]
    show ratR.mul (invQ (cD h s p)) (cD h s p) = ratR.one
    rw [← hi]
    generalize invQ (cD h s p) = j
    lib_ring
  refine ⟨⟨fun i => ?_, fun i => ?_⟩, ?_, ?_⟩
  · exact GSRun.only_upd G s.χ ho.1 s.L p hp i
  · exact GSRun.only_upd G (oD h s p) hoD s.L (tD h s p) ht i
  · intro i k hil hkl
    show h (mpMul (GSIter.upd s.χ s.L p i) (GSIter.upd (oD h s p) s.L (tD h s p) k)) = _
    cases GSIter.lt_succ_cases i s.L hil with
    | inl ei =>
      subst ei
      rw [GSIter.upd_eq]
      cases GSIter.lt_succ_cases k s.L hkl with
      | inl ek =>
        subst ek
        rw [GSIter.upd_eq, t2, GChar.beq_self]
        rfl
      | inr lk =>
        rw [GSIter.upd_lt _ _ _ k lk, h_oD G h hh s ho p p hp hp k, t2, GChar.beq_gt _ k lk]
        generalize h (mpMul p (s.θ k)) = x
        show ratR.add x (ratR.mul (ratR.neg x) ratR.one) = ratR.zero
        lib_ring
    | inr li =>
      rw [GSIter.upd_lt _ _ _ i li]
      cases GSIter.lt_succ_cases k s.L hkl with
      | inl ek =>
        subst ek
        rw [GSIter.upd_eq, t1 i li, GChar.beq_lt i _ li]
        rfl
      | inr lk =>
        rw [GSIter.upd_lt _ _ _ k lk, h_oD G h hh s ho p (s.χ i) hp (ho.1 i) k, t1 i li, hd i k li lk]
        generalize cond (Nat.beq i k) ratR.one ratR.zero = x
        generalize h (mpMul p (s.θ k)) = y
        lib_ring
  · intro q hq h0 i hil
    have q0 : ∀ k, k < s.L → h (mpMul q (s.χ k)) = ratR.zero := fun k hk => by
      have a : h (mpMul q (GSIter.upd s.χ s.L p k)) = ratR.zero := h0 k (Nat.lt_succ_of_lt hk)
      rw [GSIter.upd_lt _ _ _ k hk] at a
      exact a
    have qp : h (mpMul q p) = ratR.zero := by
      have a : h (mpMul q (GSIter.upd s.χ s.L p s.L)) = ratR.zero := h0 s.L (Nat.lt_succ_self _)
      rw [GSIter.upd_eq] at a
      exact a
    have qt := hsp q hq q0
    have qv : h (mpMul q (vD h s p)) = ratR.zero := by
      rw [h_vD G h hh s ho p q hp hq, qp, GSBessel.sum_zero _ s.L (fun i hi' => by
        show ratR.mul (ratR.neg (h (mpMul p (s.χ i)))) (h (mpMul q (s.θ i))) = ratR.zero
        rw [qt i hi']
        lib_ring)]
      lib_ring
    have qT : h (mpMul q (tD h s p)) = ratR.zero := by
      rw [h_tD G h hh s ho p q hp hq, qv]
      generalize invQ (cD h s p) = j
      lib_ring
    show h (mpMul q (GSIter.upd (oD h s p) s.L (tD h s p) i)) = ratR.zero
    cases GSIter.lt_succ_cases i s.L hil with
    | inl ei =>
      subst ei
      rw [GSIter.upd_eq]
      exact qT
    | inr li =>
      rw [GSIter.upd_lt _ _ _ i li, h_oD G h hh s ho p q hp hq i, qT, qt i li]
      lib_ring

include hh in
/-- **a skipped candidate depends on the family**: c = 0 ⇒ h(q p) = Σ h(p χ_i) h(q θ_i) for every q -/
theorem null_skip (s : DS) (hs : DInv G h s) (p : MP) (hp : OnlyX G.N p) (hc : cD h s p = ratR.zero) (q : MP)
    (hq : OnlyX G.N q) : h (mpMul q p) =
      ExpProdE.sumR ratR (fun i => ratR.mul (h (mpMul p (s.χ i))) (h (mpMul q (s.θ i)))) s.L := by
  have hs' := hs
  obtain ⟨ho, _, hsp⟩ := hs'
  have hv := only_vD G h s ho p hp
  have v0 : ∀ k, k < s.L → h (mpMul (vD h s p) (s.χ k)) = ratR.zero := fun k hk => by
    rw [GSIter.h_comm G h hh _ _ hv (ho.1 k)]
    exact v_orth G h hh s hs p hp k hk
  have vt := hsp _ hv v0
  have vv : h (mpMul (vD h s p) (vD h s p)) = ratR.zero := by
    rw [h_vD G h hh s ho p _ hp hv, GSBessel.sum_zero _ s.L (fun i hi => by
      show ratR.mul (ratR.neg (h (mpMul p (s.χ i)))) (h (mpMul (vD h s p) (s.θ i))) = ratR.zero
      rw [vt i hi]
      lib_ring), GSIter.h_comm G h hh _ p hv hp]
    show ratR.add (cD h s p) ratR.zero = ratR.zero
    rw [hc]
    lib_ring
  have z : h (mpMul q (vD h s p)) = ratR.zero := by
    rw [GSIter.h_comm G h hh q _ hq hv]
    exact GSNull.sq_zero _ (GSNull.null_orth G h hh _ q hv hq vv)
  rw [h_vD G h hh s ho p q hp hq] at z
  have n : ExpProdE.sumR ratR (fun i => ratR.mul (ratR.neg (h (mpMul p (s.χ i)))) (h (mpMul q (s.θ i)))) s.L =
      ratR.neg (ExpProdE.sumR ratR (fun i => ratR.mul (h (mpMul p (s.χ i))) (h (mpMul q (s.θ i)))) s.L) :=
    GSRep.sum_neg (fun i => h (mpMul p (s.χ i))) (fun i => h (mpMul q (s.θ i))) s.L
  rw [n] at z
  generalize h (mpMul q p) = a at z ⊢
  generalize ExpProdE.sumR ratR (fun i => ratR.mul (h (mpMul p (s.χ i))) (h (mpMul q (s.θ i)))) s.L = b at z ⊢
  have e : a = ratR.add (ratR.add a (ratR.neg b)) b := by lib_ring
  rw [e, z]
  lib_ring

include hh in
theorem dstep_inv (s : DS) (hs : DInv G h s) (p : MP) (hp : OnlyX G.N p) : DInv G h (dstep h s p) := by
  unfold dstep
  cases e : nzQ (cD h s p) with
  | true => exact dstep_keep G h hh s hs p hp (nz_true _ e)
  | false => exact hs

include hh in
theorem drun_inv : ∀ (ps : List MP) (s : DS), DInv G h s → (∀ p, p ∈ ps → OnlyX G.N p) → DInv G h (drun h s ps)
  | [], _, hs, _ => hs
  | p :: ps, s, hs, hp =>
    drun_inv ps (dstep h s p) (dstep_inv G h hh s hs p (hp p (List.Mem.head _))) (fun q hq => hp q (List.Mem.tail _ hq))

/-- the members of the family come from the old family or the list -/
theorem drun_mem : ∀ (ps : List MP) (s : DS) (i : Nat), i < (drun h s ps).L →
    (i < s.L ∧ (drun h s ps).χ i = s.χ i) ∨ (drun h s ps).χ i ∈ ps
  | [], _, _, hi => Or.inl ⟨hi, rfl⟩
  | p :: ps, s, i, hi => by
    cases drun_mem ps (dstep h s p) i hi with
    | inr hm => exact Or.inr (List.Mem.tail _ hm)
    | inl hl =>
      obtain ⟨h1, h2⟩ := hl
      have e2 : (drun h s (p :: ps)).χ i = (dstep h s p).χ i := h2
      unfold dstep at h1 e2
      cases e : nzQ (cD h s p) with
      | false =>
        rw [e] at h1 e2
        exact Or.inl ⟨h1, e2⟩
      | true =>
        rw [e] at h1 e2
        have e3 : (drun h s (p :: ps)).χ i = GSIter.upd s.χ s.L p i := e2
        cases GSIter.lt_succ_cases i s.L h1 with
        | inl ei =>
          right
          rw [e3, ei, GSIter.upd_eq]
          exact List.Mem.head _
        | inr li =>
          left
          rw [e3, GSIter.upd_lt _ _ _ i li]
          exact ⟨li, rfl⟩

/-- the empty family -/
def d0 : DS := ⟨fun _ => [], fun _ => [], 0⟩

theorem d0_inv : DInv G h d0 :=
  ⟨⟨fun _ _ ht => (nomatch ht), fun _ _ ht => (nomatch ht)⟩, fun _ _ hi => absurd hi (Nat.not_lt_zero _),
    fun _ _ _ _ hi => absurd hi (Nat.not_lt_zero _)⟩

include hh in
/-- **every candidate list has a subfamily with dual polynomials** -/
theorem dual_family (ps : List MP) (hps : ∀ p, p ∈ ps → OnlyX G.N p) :
    DInv G h (drun h d0 ps) ∧ ∀ i, i < (drun h d0 ps).L → (drun h d0 ps).χ i ∈ ps := by
  refine ⟨drun_inv G h hh ps d0 (d0_inv G h) hps, fun i hi => ?_⟩
  cases drun_mem h ps d0 i hi with
  | inl hl => exact absurd hl.1 (Nat.not_lt_zero _)
  | inr hm => exact hm

end

end DualFam

#print axioms DualFam.beq_symm
#print axioms DualFam.addR
#print axioms DualFam.scaleR
#print axioms DualFam.wsumR
#print axioms DualFam.h_vD
#print axioms DualFam.v_orth
#print axioms DualFam.dstep_keep
#print axioms DualFam.null_skip
#print axioms DualFam.dstep_inv
#print axioms DualFam.drun_inv
#print axioms DualFam.drun_mem
#print axioms DualFam.dual_family
