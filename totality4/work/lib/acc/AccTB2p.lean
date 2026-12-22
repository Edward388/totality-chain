/-
  lib/acc/AccTB2p.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 209 (walls W34a/W34b for
  MOD_{2p} gates, p an odd prime): K gates of degree d modulo 2p that accept the empty input accept a common
  nonempty F ⊆ [0, n) once n ≥ need (K·d) (K·(p−1)·d + 1) 0 = 2^{O(Kpd)} (degd_tb2p). The modulus 2p is split
  by CRT for an odd q (two_q: 2 | c and q | c give 2q | c), the witness comes from a finite search over the
  subsets of [0, n) (no excluded middle), and the bound is lib/acc/AccTBModP.tb_andP.
    two_q, md2_of, mdq_of, okM, okM_true, okM_false, degd_tb2p
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccTBModP

namespace LibAccTB2p
open LibMod LibAccSubs LibAccDegDSym LibAccCube2 LibAccCubeDeg LibAccTBStack LibAccTBMulti LibAccTBModP
open LibAccTBFail LibAccDeg2Ramsey

/-- **CRT for 2 and an odd q.** -/
theorem two_q (s c : Nat) (h2 : md 2 c = 0) (hq : md (s + s + 1) c = 0) : 2 * (s + s + 1) ∣ c := by
  match dvd_of_md_zero hq with
  | ⟨a, ha⟩ =>
    match LibAccZeroSum.duoN a with
    | ⟨t, Or.inl e⟩ => exact ⟨t, by rw [ha, e]; generalize t = u; generalize s = v; lib_nat⟩
    | ⟨t, Or.inr e⟩ =>
      have hc : c = 2 * (s * t + s * t + s + t) + 1 := by rw [ha, e]; generalize t = u; generalize s = v; lib_nat
      have mu := md_unique (by decide : 1 < 2) hc
      rw [h2] at mu
      exact Nat.noConfusion mu.1

theorem md2_of (q x : Nat) : md 2 x = md 2 (md (2 * q) x) := by
  have e : 2 * q * dv (2 * q) x + md (2 * q) x = md (2 * q) x + 2 * (q * dv (2 * q) x) := by
    generalize dv (2 * q) x = a; generalize md (2 * q) x = r; generalize q = v; lib_nat
  exact (congrArg (md 2) ((spec (2 * q) x).trans e)).trans (md_add_mul (by decide : 0 < 2) _ _)

theorem mdq_of (q x : Nat) (hq : 0 < q) : md q x = md q (md (2 * q) x) := by
  have e : 2 * q * dv (2 * q) x + md (2 * q) x = md (2 * q) x + q * (2 * dv (2 * q) x) := by
    generalize dv (2 * q) x = a; generalize md (2 * q) x = r; generalize q = v; lib_nat
  exact (congrArg (md q) ((spec (2 * q) x).trans e)).trans (md_add_mul hq _ _)

/-- all of the first K gates accept F modulo M. -/
def okM (M : Nat) (a : Nat → List Nat → Nat) (d : Nat) : Nat → List Nat → Bool
  | 0, _ => true
  | j + 1, F => Nat.beq (md M (gv0 (a j) F d)) 0 && okM M a d j F

theorem okM_true (M : Nat) (a : Nat → List Nat → Nat) (d : Nat) (F : List Nat) : ∀ K, okM M a d K F = true →
    ∀ j, j < K → md M (gv0 (a j) F d) = 0
  | 0, _, j, hj => absurd hj (Nat.not_lt_zero j)
  | K + 1, h, j, hj => by
    have h' : (Nat.beq (md M (gv0 (a K) F d)) 0 && okM M a d K F) = true := h
    match e1 : Nat.beq (md M (gv0 (a K) F d)) 0, e2 : okM M a d K F with
    | true, true =>
      match Nat.lt_or_ge j K with
      | Or.inl hl => exact okM_true M a d F K e2 j hl
      | Or.inr hg =>
        have e : j = K := Nat.le_antisymm (Nat.le_of_lt_succ hj) hg
        rw [e]; exact Nat.eq_of_beq_eq_true e1
    | true, false => rw [e1, e2] at h'; exact Bool.noConfusion h'
    | false, _ => rw [e1] at h'; exact Bool.noConfusion h'

theorem okM_false (M : Nat) (a : Nat → List Nat → Nat) (d : Nat) (F : List Nat) : ∀ K, okM M a d K F = false →
    ∃ j, j < K ∧ md M (gv0 (a j) F d) ≠ 0
  | 0, h => Bool.noConfusion h
  | K + 1, h => by
    have h' : (Nat.beq (md M (gv0 (a K) F d)) 0 && okM M a d K F) = false := h
    match e1 : Nat.beq (md M (gv0 (a K) F d)) 0, e2 : okM M a d K F with
    | true, true => rw [e1, e2] at h'; exact Bool.noConfusion h'
    | true, false =>
      obtain ⟨j, hj, hne⟩ := okM_false M a d F K e2
      exact ⟨j, Nat.lt_trans hj (Nat.lt_succ_self K), hne⟩
    | false, _ =>
      refine ⟨K, Nat.lt_succ_self K, fun z => ?_⟩
      rw [z] at e1; exact Bool.noConfusion e1

/-- **K MOD_{2p} gates of degree d accepting the empty input accept a common nonempty F ⊆ [0, n).** -/
theorem degd_tb2p (s K d n : Nat) (hs : 1 ≤ s + s) (hp : LibZp.Prime1 (s + s)) (a : Nat → List Nat → Nat)
    (h0 : ∀ j, j < K → md (2 * (s + s + 1)) (gv0 (a j) [] d) = 0)
    (hn : need (K * d) (K * ((s + s) * d) + 1) 0 ≤ n) :
    ∃ F, F ∈ pw (up 0 n) ∧ F ≠ [] ∧ ∀ j, j < K → md (2 * (s + s + 1)) (gv0 (a j) F d) = 0 := by
  match e : srch (fun F => nz' F && okM (2 * (s + s + 1)) a d K F) (pw (up 0 n)) with
  | some F =>
    obtain ⟨hm, hp'⟩ := srch_some _ F _ e
    match F, hm, hp' with
    | [], _, hp' => exact Bool.noConfusion hp'
    | f :: F', hm, hp' =>
      have hok : okM (2 * (s + s + 1)) a d K (f :: F') = true := hp'
      exact ⟨f :: F', hm, List.cons_ne_nil f F', okM_true _ a d (f :: F') K hok⟩
  | none =>
    have hall := srch_none _ _ e
    have hq : 0 < s + s + 1 := Nat.succ_pos _
    have H1 : ∀ Y, Y ∈ pw (up 0 n) → Y ≠ [] →
        ∃ P, P ∈ gl a d K ∧ (md 2 (P Y) ≠ 0 ∨ md (s + s + 1) (P Y) ≠ 0) := by
      intro Y hY hne
      match Y, hY, hne with
      | [], _, hne => exact absurd rfl hne
      | y :: Y', hY, _ =>
        have hf : okM (2 * (s + s + 1)) a d K (y :: Y') = false := hall (y :: Y') hY
        obtain ⟨j, hj, hz⟩ := okM_false _ a d (y :: Y') K hf
        refine ⟨_, gl_mem a d K j hj, ?_⟩
        match e2 : md 2 (gv0 (a j) (y :: Y') d), e3 : md (s + s + 1) (gv0 (a j) (y :: Y') d) with
        | 0, 0 => exact absurd (md_zero_of_dvd (Nat.mul_pos (by decide : 0 < 2) hq) (two_q s _ e2 e3)) hz
        | 0, r + 1 => exact Or.inr (fun c => Nat.noConfusion c)
        | r + 1, _ => exact Or.inl (fun c => Nat.noConfusion c)
    have hCD : ∀ P, P ∈ gl a d K → ∀ m, CD m (up 0 n) d P := by
      intro P hP m
      obtain ⟨j, _, eP⟩ := mem_gl a d K P hP
      rw [eP]; exact CD_gv0 m (up 0 n) (a j) d
    have H0 : ∀ P, P ∈ gl a d K → md 2 (P []) = 0 ∧ md (s + s + 1) (P []) = 0 := by
      intro P hP
      obtain ⟨j, hj, eP⟩ := mem_gl a d K P hP
      rw [eP]
      show md 2 (gv0 (a j) [] d) = 0 ∧ md (s + s + 1) (gv0 (a j) [] d) = 0
      rw [md2_of (s + s + 1), mdq_of (s + s + 1) _ hq, h0 j hj]
      exact ⟨rfl, md_of_lt hq hq⟩
    have hb := tb_andP (s + s) hs hp (gl a d K) d (up 0 n) hCD H0 H1
    rw [len_gl, len_up] at hb
    exact absurd (Nat.lt_of_lt_of_le hb hn) (Nat.lt_irrefl n)

end LibAccTB2p

#print axioms LibAccTB2p.two_q
#print axioms LibAccTB2p.md2_of
#print axioms LibAccTB2p.mdq_of
#print axioms LibAccTB2p.okM_true
#print axioms LibAccTB2p.okM_false
#print axioms LibAccTB2p.degd_tb2p
