/-
  lib/TraceSum.lean — T46 shared library (G1638): the trace is the sum of the evaluations at the roots.
  If φ : R → S is a ring map into a ring without zero divisors (1 ≠ 0) and z_0, …, z_N are distinct roots of G^φ, then
  φ(Tr(A)) = Σ_j A(z_j) for every A ∈ R[x]/(G).

    idM_symm      [i = k] = [k = i]
    sc_r, sc_l    multiplication by d·I
    adj_two       L·V = d·I, V·R = d·I, d ≠ 0 (NoZD) ⇒ L = R on the index range
    vand_adjL     V·adjL(V) = det V·I   (for det V ≠ 0)
    trace_sum     φ(Tr A) = Σ_{j≤N} A(z_j)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NormProd
import lib.TraceQ
import lib.Adjugate

namespace LibTraceSum
open DetChain LibRing LibTPoly LibMonicQuot LibQNorm LibQuotEval LibHeckeHom LibVandEval LibSum LibSemi LibMat LibDet
  LibLegSum LibTraceQ

section Mat
variable {S : Type} (L : CRing S)

theorem idM_symm (i k : Nat) : idM L i k = idM L k i := by
  cases Nat.decEq i k with
  | isTrue e => rw [e]
  | isFalse e => rw [LibNormChar.idM_ne L e, LibNormChar.idM_ne L (fun e' => e e'.symm)]

theorem sc_r (n : Nat) (X : Nat → Nat → S) (d : S) (i k : Nat) (hk : k < n) :
    mmul (toSemi L) n X (fun j k => L.mul (idM L j k) d) i k = L.mul (X i k) d := by
  show sum (toSemi L) (fun j => L.mul (X i j) (L.mul (idM L j k) d)) (rng n) = _
  rw [sum_ext (toSemi L) _ (fun j => L.mul (L.mul (X i j) (idM L j k)) d) (fun j => by
      generalize X i j = a; generalize idM L j k = b; lib_ring)]
  exact (sum_mul (toSemi L) d (fun j => L.mul (X i j) (idM L j k)) (rng n)).symm.trans
    (congrArg (fun u => L.mul u d) (mmul_ident_r (toSemi L) n X i hk))

theorem sc_l (n : Nat) (X : Nat → Nat → S) (d : S) (i k : Nat) (hi : i < n) :
    mmul (toSemi L) n (fun i j => L.mul (idM L i j) d) X i k = L.mul d (X i k) := by
  show sum (toSemi L) (fun j => L.mul (L.mul (idM L i j) d) (X j k)) (rng n) = _
  rw [sum_ext (toSemi L) _ (fun j => L.mul d (L.mul (idM L i j) (X j k))) (fun j => by
      generalize X j k = a; generalize idM L i j = b; lib_ring)]
  exact (mul_sum (toSemi L) d (fun j => L.mul (idM L i j) (X j k)) (rng n)).symm.trans
    (congrArg (fun u => L.mul d u) (mmul_ident_l (toSemi L) n X hi k))

/-- **Two-sided adjugates agree.** -/
theorem adj_two (hL : NoZD L) (n : Nat) (V Lm Rm : Nat → Nat → S) (d : S) (hd : d ≠ L.zero)
    (hl : ∀ i k, i < n → k < n → mmul (toSemi L) n Lm V i k = L.mul (idM L i k) d)
    (hr : ∀ i k, i < n → k < n → mmul (toSemi L) n V Rm i k = L.mul (idM L i k) d) (i k : Nat) (hi : i < n) (hk : k < n) :
    Lm i k = Rm i k := by
  have e1 : mmul (toSemi L) n Lm (mmul (toSemi L) n V Rm) i k = L.mul (Lm i k) d :=
    (LibAdj.mmul_congr_r L n Lm _ _ i k (fun j hj => hr j k hj hk)).trans (sc_r L n Lm d i k hk)
  have e2 : mmul (toSemi L) n (mmul (toSemi L) n Lm V) Rm i k = L.mul d (Rm i k) :=
    (LibAdj.mmul_congr_l L n _ _ Rm i k (fun j hj => hl i j hi hj)).trans (sc_l L n Rm d i k hi)
  have e3 := (mmul_assoc (toSemi L) n Lm V Rm i k).symm.trans e2
  rw [e1] at e3
  exact LibNormProd.cancel_l L hL d _ _ hd ((L.mul_comm _ _).trans (e3.trans (L.mul_comm _ _)))

/-- **V·adjL(V) = det V·I.** -/
theorem vand_adjL (hL : NoZD L) (n : Nat) (V : Nat → Nat → S) (hd : det L n V ≠ L.zero) (i k : Nat) (hi : i < n) (hk : k < n) :
    mmul (toSemi L) n V (LibAdj.adjL L n V) i k = L.mul (idM L i k) (det L n V) := by
  rw [LibAdj.mmul_congr_r L n V _ (LibAdj.adj L n V) i k (fun j hj =>
      adj_two L hL n V _ _ (det L n V) hd
        (fun a b ha hb => (LibAdj.adjL_left L n V a b ha hb).trans (by rw [idM_symm L b a]))
        (fun a b ha hb => LibAdj.adj_right L n V a b ha hb) j k hj hk)]
  exact LibAdj.adj_right L n V i k hi hk

end Mat

section Main
variable {R S : Type} (K : CRing R) (L : CRing S) (φ : R → S) (hφ : IsHom K L φ)
  (N : Nat) (g : Nat → R) (hg : Supp K g (N + 1)) (z : Nat → S)
  (hz : ∀ j, j < N + 1 → L.add (evS L φ (z j) g (N + 1)) (pw L (z j) (N + 1)) = L.zero)

include hφ hz in
/-- **φ(Tr A) = Σ_j A(z_j).** -/
theorem trace_sum (hL : NoZD L) (h10 : L.one ≠ L.zero) (hd : ∀ i j, i < N + 1 → j < N + 1 → i ≠ j → z i ≠ z j)
    (hN : 1 ≤ N) (A : TP R N) :
    φ (trQ K N g hg A) = sum (toSemi L) (fun j => evq K L φ (z j) N A) (rng (N + 1)) := by
  have hdv := LibVandDet.vand_ne L hL h10 (N + 1) z hd
  -- notation
  have hM : ∀ i, φ (MA K N g hg A i i) = (fun k m => φ (MA K N g hg A k m)) i i := fun _ => rfl
  let V := LibVandDet.vand L z
  let M' := fun k m => φ (MA K N g hg A k m)
  let Lp := LibAdj.adjL L (N + 1) V
  let d := det L (N + 1) V
  let c := fun j => evq K L φ (z j) N A
  have hphi : φ (trQ K N g hg A) = sum (toSemi L) (fun i => M' i i) (rng (N + 1)) :=
    LibNormHom.hom_sum K L φ hφ _ _
  -- T = Σ_i (Lp (V M'))_{ii}
  have ha : sum (toSemi L) (fun i => mmul (toSemi L) (N + 1) Lp (mmul (toSemi L) (N + 1) V M') i i) (rng (N + 1))
      = L.mul d (sum (toSemi L) (fun i => M' i i) (rng (N + 1))) := by
    refine Eq.trans ?_ (mul_sum (toSemi L) d (fun i => M' i i) (rng (N + 1))).symm
    apply sum_ext_mem (toSemi L); intro i hi
    have hi' := LibBinom.mem_rng hi
    rw [← mmul_assoc (toSemi L) (N + 1) Lp V M' i i,
      LibAdj.mmul_congr_l L (N + 1) _ (fun i j => L.mul (idM L i j) d) M' i i (fun j hj =>
        (LibAdj.adjL_left L (N + 1) V i j hi' hj).trans (by rw [idM_symm L j i])),
      sc_l L (N + 1) M' d i i hi']; rfl
  have hb : sum (toSemi L) (fun i => mmul (toSemi L) (N + 1) Lp (mmul (toSemi L) (N + 1) V M') i i) (rng (N + 1))
      = L.mul (sum (toSemi L) c (rng (N + 1))) d := by
    have hb1 : sum (toSemi L) (fun i => mmul (toSemi L) (N + 1) Lp (mmul (toSemi L) (N + 1) V M') i i) (rng (N + 1))
        = sum (toSemi L) (fun i => sum (toSemi L) (fun j => L.mul (Lp i j) (L.mul (c j) (V j i))) (rng (N + 1))) (rng (N + 1)) :=
      sum_ext_mem (toSemi L) _ _ (rng (N + 1)) (fun i _ => sum_ext_mem (toSemi L) _ _ (rng (N + 1)) (fun j hj => by
        show L.mul (Lp i j) (mmul (toSemi L) (N + 1) V M' j i) = _
        rw [vand_row K L φ hφ N g hg z hz hN A j i (LibBinom.mem_rng hj)]))
    rw [hb1, sum_swap (toSemi L)]
    refine Eq.trans ?_ (sum_mul (toSemi L) d c (rng (N + 1))).symm
    apply sum_ext_mem (toSemi L); intro j hj
    have hj' := LibBinom.mem_rng hj
    have e : sum (toSemi L) (fun i => L.mul (Lp i j) (L.mul (c j) (V j i))) (rng (N + 1))
        = L.mul (c j) (mmul (toSemi L) (N + 1) V Lp j j) := by
      show _ = L.mul (c j) (sum (toSemi L) (fun i => L.mul (V j i) (Lp i j)) (rng (N + 1)))
      refine Eq.trans ?_ (mul_sum (toSemi L) (c j) (fun i => L.mul (V j i) (Lp i j)) (rng (N + 1))).symm
      apply sum_ext (toSemi L); intro i
      show L.mul (Lp i j) (L.mul (c j) (V j i)) = L.mul (c j) (L.mul (V j i) (Lp i j))
      generalize Lp i j = a; generalize c j = b; generalize V j i = w; lib_ring
    rw [e, vand_adjL L hL (N + 1) V hdv j j hj' hj', LibNormChar.idM_eq L j]
    show L.mul (c j) (L.mul L.one (det L (N + 1) V)) = L.mul (c j) (det L (N + 1) V)
    generalize c j = b; generalize det L (N + 1) V = w; lib_ring
  rw [hphi]
  exact LibNormProd.cancel_l L hL d _ _ hdv (ha.symm.trans hb)

end Main

end LibTraceSum

#print axioms LibTraceSum.idM_symm
#print axioms LibTraceSum.sc_r
#print axioms LibTraceSum.sc_l
#print axioms LibTraceSum.adj_two
#print axioms LibTraceSum.vand_adjL
#print axioms LibTraceSum.trace_sum
