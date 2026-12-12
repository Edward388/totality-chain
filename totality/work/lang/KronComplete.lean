/-
  lang/KronComplete — completeness of Kronecker's search (TowerExists step T4, number-field route, step K6c-4).
  If f = g h with g monic of degree d ≥ 1 and f not the zero list, the candidate built from the value tuple of g at
  the nodes of degree d passes the acceptance test, so searchD f m finds a candidate for every m ≥ d.
    mem_map            a ∈ l ⇒ f a ∈ l.map f
    vals_eq            xs.map (ev g') = vals g xs when g' = g coefficientwise
    mul_peq_r          q = q' coefficientwise ⇒ p q = p q' coefficientwise
    interp_cf          the interpolant of the values of g' (length ≤ d + 1) has the coefficients of g'
    cand_ok            some candidate of degree d passes okC
    le_or_eq           d ≤ m + 1 ⇒ d ≤ m ∨ d = m + 1
    search_complete    d ≤ m ⇒ searchD f m = some g' for some g'
  Lean 4 core plus lang/KronSearch, lang/KronTrunc, lang/KronUniq, lang/ZPMod and lang/FactorRoot; proofs by hand,
  no axioms.
-/
import lang.KronSearch
import lang.KronTrunc
import lang.ZPMod

namespace KronComplete

open NumField (ZP cf PEq mulZ Monic degZ)
open LibPoly (ev AllZ)
open LibInt (intR)
open LibRat (ratR rat_noZD)
open RatFieldT (ratFT)
open Found.Mot57 (coef)
open KronCast (castQ castQ_add castQ_mul castQ_zero numL numL_of coef_sub and_tt)
open KronMap (mulZ_eq cf_eq peq_ext)
open KronDivZ (castH divTest divTest_complete)
open KronCand (vals valLists cand_mem)
open KronSearch (candG cands okC eqN eqN_refl findL findL_of_mem orO searchD)

theorem mem_map {α β : Type} (f : α → β) (a : α) : ∀ l : List α, List.Mem a l → List.Mem (f a) (l.map f)
  | [], h => nomatch h
  | b :: l, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ ht => exact List.Mem.tail _ (mem_map f a l ht)

theorem vals_eq (g g' : ZP) (hg : PEq g' g) : ∀ xs : List Int, xs.map (ev intR g') = vals g xs
  | [] => rfl
  | x :: xs => by
    show ev intR g' x :: xs.map (ev intR g') = ev intR g x :: vals g xs
    rw [KronEval.ev_peq x g' g hg, vals_eq g g' hg xs]

theorem mul_peq_r (p q q' : ZP) (h : PEq q q') : PEq (mulZ p q) (mulZ p q') := fun i => by
  rw [cf_eq, cf_eq, mulZ_eq, mulZ_eq]
  exact Found.Mot58.mul_congr_r intR q q' (peq_ext q q' h) p i

/-- the interpolant over ℚ of the values of g' at distinct nodes (|g'| ≤ number of nodes) has the coefficients of
  g'. -/
theorem interp_cf (g' xs : List Int) (hd : KronZero.DistL (xs.map castQ)) (hl : g'.length ≤ xs.length) (i : Nat) :
    coef ratR (KronInterp.interp ratR ratFT (xs.map castQ) ((xs.map (ev intR g')).map castQ)) i = castQ (cf g' i) :=
  have hz := KronUniq.factor_interp intR ratR castQ castQ_add castQ_mul castQ_zero ratFT rat_noZD g' xs hd hl
  (coef_sub ratR _ _ hz i).symm.trans
    ((FactorRoot.coef_mapH intR ratR castH g' i).trans (congrArg castQ (cf_eq g' i).symm))

/-- **some candidate of degree d passes the test**. -/
theorem cand_ok (f g h : ZP) (hg : Monic g) (e : PEq (mulZ g h) f) (hf : ¬ AllZ intR f) (d : Nat)
    (hd : degZ g = d) : Exists fun c => List.Mem c (cands f d) ∧ okC f d c = true := by
  have mv := KronTrunc.monic_van g d hg hd
  have tr := KronTrunc.trunc g d mv.1
  have hl : (g.take (d + 1)).length ≤ (KronNodes2.nodes f d).length := by
    rw [KronNodes2.nodes_len f hf d]; exact tr.2
  have ic := interp_cf (g.take (d + 1)) (KronNodes2.nodes f d) (KronNodes2.nodes_cast f d) hl
  rw [vals_eq g (g.take (d + 1)) tr.1] at ic
  have nl := numL_of _ (g.take (d + 1)) ic
  have pg : PEq (numL (KronInterp.interp ratR ratFT ((KronNodes2.nodes f d).map castQ)
      ((vals g (KronNodes2.nodes f d)).map castQ))) g := fun i => (nl.2 i).trans (tr.1 i)
  have ta := KronTrunc.take_app g _ d mv.1 mv.2 pg
  refine ⟨candG (KronNodes2.nodes f d) d (vals g (KronNodes2.nodes f d)),
    mem_map (candG (KronNodes2.nodes f d) d) (vals g (KronNodes2.nodes f d)) _
      (cand_mem g h f e _ (KronNodes2.nodes_nz f d)), ?_⟩
  have e2 : PEq (mulZ h (candG (KronNodes2.nodes f d) d (vals g (KronNodes2.nodes f d)) ++ [1])) f :=
    fun i => ((mul_peq_r h _ g ta.2) i).trans ((ZPMod.mul_comm_cf h g i).trans (e i))
  show (eqN (candG (KronNodes2.nodes f d) d (vals g (KronNodes2.nodes f d))).length d
    && divTest (candG (KronNodes2.nodes f d) d (vals g (KronNodes2.nodes f d))) f) = true
  refine and_tt _ _ ?_ (divTest_complete _ h f e2)
  have l2 : (candG (KronNodes2.nodes f d) d (vals g (KronNodes2.nodes f d))).length = d := ta.1
  rw [l2]
  exact eqN_refl d

theorem le_or_eq : ∀ d m : Nat, d ≤ m + 1 → d ≤ m ∨ d = m + 1
  | 0, _, _ => Or.inl (Nat.zero_le _)
  | 1, 0, _ => Or.inr rfl
  | d + 2, 0, h => absurd (Nat.le_of_succ_le_succ h) (Nat.not_succ_le_zero d)
  | d + 1, m + 1, h =>
    match le_or_eq d m (Nat.le_of_succ_le_succ h) with
    | Or.inl l => Or.inl (Nat.succ_le_succ l)
    | Or.inr q => Or.inr (congrArg Nat.succ q)

/-- **completeness of the search**. -/
theorem search_complete (f g h : ZP) (hg : Monic g) (e : PEq (mulZ g h) f) (hf : ¬ AllZ intR f) (d : Nat)
    (hd : degZ g = d) (h1 : 1 ≤ d) : ∀ m : Nat, d ≤ m → Exists fun g' => searchD f m = some g'
  | 0, hm => absurd (Nat.le_trans h1 hm) (Nat.not_succ_le_zero 0)
  | m + 1, hm =>
    match le_or_eq d m hm with
    | Or.inl hle =>
      match search_complete f g h hg e hf d hd h1 m hle with
      | ⟨g', hs⟩ => by
        show Exists fun g'' => orO (findL (okC f (m + 1)) (cands f (m + 1))) (searchD f m) = some g''
        rw [hs]
        cases findL (okC f (m + 1)) (cands f (m + 1)) with
        | some a => exact ⟨a, rfl⟩
        | none => exact ⟨g', rfl⟩
    | Or.inr heq =>
      match cand_ok f g h hg e hf d hd with
      | ⟨c, hc, ok⟩ => by
        rw [heq] at hc ok
        match findL_of_mem (okC f (m + 1)) (cands f (m + 1)) c hc ok with
        | ⟨g', hs⟩ =>
          show Exists fun g'' => orO (findL (okC f (m + 1)) (cands f (m + 1))) (searchD f m) = some g''
          rw [hs]
          exact ⟨g', rfl⟩

end KronComplete

#print axioms KronComplete.mem_map
#print axioms KronComplete.vals_eq
#print axioms KronComplete.mul_peq_r
#print axioms KronComplete.interp_cf
#print axioms KronComplete.cand_ok
#print axioms KronComplete.le_or_eq
#print axioms KronComplete.search_complete
