/-
  lang/NFBez — Bézout modulo an irreducible f in ℤ[y] (tool F4 of NFDom). Let f be monic of degree n + 1 with IrrQ f.
  For every nonzero g of degree ≤ n there are c ≠ 0 and u, v ∈ ℤ[y] with
      u f + v g = c.
  Descent on deg g: pseudo-divide l^k f = q g + r (PDiv). If r = 0, then deg q ≥ 1 by degrees and Gauss's lemma
  (GaussL.no_factor) contradicts IrrQ f; otherwise deg r < deg g and r = l^k f − q g, so the identity for r gives
  one for g.
    nz_val, ipw_ne, top_ne, van_len, len_lt    trimmed lists: top coefficient, length bounds
    bez                                        the Bézout identity
  Lean 4 core plus lang/GaussL, lang/PDiv; proofs by hand (lib_ring), no axioms.
-/
import lang.GaussL
import lang.PDiv

namespace NFBez

open NumField ZPDeg ZPDeg2 ZPRed2 ZPMod ZPRing PDiv

theorem nz_val (g : T) : nz g.1 = g := ext _ _ g.2

theorem ipw_ne (l : Int) (hl : l ≠ 0) : ∀ k, ipw l k ≠ 0
  | 0 => fun e => zero_ne_one' e.symm
  | k + 1 => fun e => match AutI.mul_zero_or _ _ e with
    | Or.inl h => ipw_ne l hl k h
    | Or.inr h => hl h

theorem top_ne (g : T) (a : Int) (t : ZP) (hg : g.1 = a :: t) : cf g.1 t.length ≠ 0 := by
  rw [hg, cf_last]
  exact last_trim g.1 a t (g.2.trans hg)

theorem van_len (g : T) (a : Int) (t : ZP) (hg : g.1 = a :: t) : VanAbove g.1 t.length := fun i => by
  rw [hg]
  exact cf_len (a :: t) i

theorem len_lt (r : T) (a : Int) (t : ZP) (hr1 : r.1 = a :: t) (M : Nat) (hz : ∀ i, cf r.1 (i + M) = 0) :
    t.length < M :=
  match Nat.decLt t.length M with
  | isTrue h => h
  | isFalse h =>
    match le_ex (ZPRed3.not_lt_le _ _ h) with
    | ⟨j, hj⟩ => absurd (by rw [hj]; exact hz j : cf r.1 t.length = 0) (top_ne r a t hr1)

/-- **Bézout modulo f**: u f + v g = c ≠ 0 for every nonzero g of degree ≤ n. -/
theorem bez (f : ZP) (hirr : IrrQ f) (n : Nat) (hfv : VanAbove f (n + 1)) (hft : cf f (n + 1) = 1) :
    ∀ (B : Nat) (g : T) (a : Int) (t : ZP), g.1 = a :: t → t.length ≤ B → t.length ≤ n →
      Exists fun c : Int => Exists fun u : T => Exists fun v : T =>
        c ≠ 0 ∧ polyR.add (polyR.mul u (nz f)) (polyR.mul v g) = cst c
  | _, g, a, [], hg, _, _ => by
    have hgc : g = cst a := eqT _ _ fun i => by
      rw [hg]
      exact (cf_nz [a] i).symm
    refine ⟨a, polyR.zero, polyR.one, fun e => top_ne g a [] hg (by rw [hg]; exact e), ?_⟩
    rw [hgc]
    lib_ring
  | 0, _, _, _ :: _, _, hB, _ => absurd hB (Nat.not_succ_le_zero _)
  | B + 1, g, a, b :: t', hg, hB, hn => by
    have hgv : VanAbove g.1 (t'.length + 1) := van_len g a (b :: t') hg
    have hl0 : cf g.1 (t'.length + 1) ≠ 0 := top_ne g a (b :: t') hg
    have hc := ipw_ne _ hl0
    match pdiv g.1 t'.length hgv (n + 1) f hfv with
    | ⟨k, q, r, heq0, hr⟩ =>
      have heq : polyR.mul (cst (ipw (cf g.1 (t'.length + 1)) k)) (nz f) = polyR.add (polyR.mul q g) r := by
        rw [nz_val g] at heq0
        exact heq0
      match hr1 : r.1 with
      | [] =>
        have hcf : ∀ i, ipw (cf g.1 (t'.length + 1)) k * cf f i = cf (mulZ q.1 g.1) i := fun i =>
          have e1 : cf (polyR.mul (cst (ipw (cf g.1 (t'.length + 1)) k)) (nz f)).1 i
              = ipw (cf g.1 (t'.length + 1)) k * cf f i :=
            (congrArg (fun t : T => cf t.1 i) (nz_sc (ipw (cf g.1 (t'.length + 1)) k) f).symm).trans ((cf_nz _ i).trans (cf_scZ _ f i))
          have e2 : cf (polyR.add (polyR.mul q g) r).1 i = cf (mulZ q.1 g.1) i :=
            (cfA (polyR.mul q g) r i).trans ((congrArg (fun x => x + cf r.1 i) (cfM q g i)).trans (by rw [hr1, cf_nil]; lib_int))
          e1.symm.trans ((congrArg (fun t : T => cf t.1 i) heq).trans e2)
        exact False.elim (match hq1 : q.1 with
          | [] => hc k (by
              have h := hcf (n + 1)
              rw [hq1, hft] at h
              exact (by lib_int : ipw (cf g.1 (t'.length + 1)) k = ipw (cf g.1 (t'.length + 1)) k * 1).trans
                (h.trans (cf_nil (n + 1))))
          | a2 :: t2 =>
            have hqv : VanAbove q.1 t2.length := van_len q a2 t2 hq1
            have hq0 : cf q.1 t2.length ≠ 0 := top_ne q a2 t2 hq1
            have top := top_mul g.1 (t'.length + 1) hgv q.1 t2.length hqv
            have htop0 : cf (mulZ q.1 g.1) (t'.length + 1 + t2.length) ≠ 0 := by
              rw [top.2]
              exact fun e => match AutI.mul_zero_or _ _ e with
                | Or.inl h => hq0 h
                | Or.inr h => hl0 h
            match Nat.decLt (t'.length + 1 + t2.length) (n + 1) with
            | isTrue hlt =>
              match le_ex hlt with
              | ⟨j, hj⟩ => hc k (by
                  have h := hcf (n + 1)
                  rw [hft, hj, top.1 j] at h
                  exact (by lib_int : ipw (cf g.1 (t'.length + 1)) k = ipw (cf g.1 (t'.length + 1)) k * 1).trans h)
            | isFalse hge =>
              match le_ex (ZPRed3.not_lt_le _ _ hge) with
              | ⟨0, hd⟩ =>
                have heq2 : t'.length + 1 + t2.length = n + 1 := hd.trans (by lib_nat)
                match h0 : t2.length with
                | 0 => by
                  rw [h0] at heq2
                  have e : t'.length = n := Nat.succ.inj heq2
                  have hn' : t'.length + 1 ≤ n := hn
                  rw [e] at hn'
                  exact Nat.not_succ_le_self n hn'
                | s' + 1 =>
                  have hs : t2.length = s' + 1 := h0
                  GaussL.no_factor f hirr t'.length s' (by rw [← hs, heq2]; exact hfv) (by rw [← hs, heq2]; exact hft)
                    _ (hc k) q.1 g.1 hgv hl0 (by rw [← hs]; exact hqv) hcf
              | ⟨j + 1, hd⟩ => htop0 (by
                  rw [hd, (by lib_nat : j + 1 + (n + 1) = j + (n + 1 + 1))]
                  have h := hcf (j + (n + 1 + 1))
                  rw [hfv j] at h
                  exact h.symm.trans (by lib_int)))
      | a1 :: t1 =>
        have hlen : t1.length < t'.length + 1 := len_lt r a1 t1 hr1 (t'.length + 1) hr
        have hB' : t1.length ≤ B := Nat.le_trans (Nat.le_of_lt_succ hlen) (Nat.le_of_succ_le_succ hB)
        have hn' : t1.length ≤ n := Nat.le_trans (Nat.le_of_lt hlen) hn
        match bez f hirr n hfv hft B r a1 t1 hr1 hB' hn' with
        | ⟨c', u', v', hc', he'⟩ =>
          have hrr : polyR.add (polyR.mul (cst (ipw (cf g.1 (t'.length + 1)) k)) (nz f)) (polyR.neg (polyR.mul q g)) = r :=
            calc _ = polyR.add (polyR.add (polyR.mul q g) r) (polyR.neg (polyR.mul q g)) := by rw [heq]
              _ = r := by lib_ring
          exact ⟨c', polyR.add u' (polyR.mul v' (cst (ipw (cf g.1 (t'.length + 1)) k))), polyR.neg (polyR.mul v' q), hc', by
            calc polyR.add (polyR.mul (polyR.add u' (polyR.mul v' (cst (ipw (cf g.1 (t'.length + 1)) k)))) (nz f))
                  (polyR.mul (polyR.neg (polyR.mul v' q)) g)
                = polyR.add (polyR.mul u' (nz f)) (polyR.mul v' (polyR.add (polyR.mul (cst (ipw (cf g.1 (t'.length + 1)) k)) (nz f))
                    (polyR.neg (polyR.mul q g)))) := by lib_ring
              _ = polyR.add (polyR.mul u' (nz f)) (polyR.mul v' r) := by rw [hrr]
              _ = cst c' := he'⟩

end NFBez

#print axioms NFBez.nz_val
#print axioms NFBez.ipw_ne
#print axioms NFBez.top_ne
#print axioms NFBez.van_len
#print axioms NFBez.len_lt
#print axioms NFBez.bez
