/-
  hodge/CoefOKS.lean — HODGE goal HC-T3s-3 (shell continuity along a simplex away from 0 gives CoefOK): if sigma.map
  is uniformly continuous on the simplex, stays uniformly away from 0 (ShellOn of stmt/hodgef/TriangS: |sigma(t)|^2 >= r^2
  from some index on) and the coefficient f of a term is uniformly continuous on the shells 1/R^2 <= |z|^2 <= R^2 (the
  clause of ContCoefS of stmt/hodgef/Basic2 for one term), then the coefficient along sigma satisfies CoefOK
  (hodge/CoefOK), so the Riemann-net chain of the K modules applies. The shell radius is R = 1/r + (N+1)(B+1)^2 + 1
  with B the uniform coordinate bound of hodge/UnifBd.
    cmul, cmul_nn   n C
    fold_bd, sum_bd |z|^2 <= n C for n coordinates each <= C
    R_pos           R > 0
    shell_lo        1/R^2 <= S when r^2 <= S
    shell_hi        S <= R^2 when S <= (N+1)(B+1)^2
    coef_oks        the statement
  Lean 4 core plus hodge/CoefOK, hodge/QAbs, hodge/LoDir2, stmt/hodgef/TriangS, stmt/hodgef/Basic2. Proofs by hand.
-/
import hodge.CoefOK
import hodge.QAbs
import hodge.LoDir2
import stmt.hodgef.TriangS
import stmt.hodgef.Basic2

namespace CoefOKS
open Open.HodgeF LibRat Open.RQ LibRing GridBd CoefClose CoefUnif

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- n C. -/
def cmul (C : Q) : Nat → Q
  | 0 => ratR.zero
  | n + 1 => A (cmul C n) C

theorem cmul_nn (C : Q) (hC : ratPos.nn C) : ∀ n, ratPos.nn (cmul C n)
  | 0 => ratPos.nn_zero
  | n + 1 => ratPos.nn_add _ _ (cmul_nn C hC n) hC

/-- **The left fold of the squared norms is at most a + n C.** -/
theorem fold_bd (C : Q) : ∀ (z : List GQ) (a : Q),
    (∀ i, i < z.length → ratPos.nn (A C (N (gnorm2 (nthD z i gzero))))) →
    ratPos.nn (A (A a (cmul C z.length)) (N ((z.map gnorm2).foldl addQ a)))
  | [], a, _ => by
    show ratPos.nn (A (A a ratR.zero) (N a))
    exact GNormBd.nn_eq _ ratR.zero (by lib_ring) ratPos.nn_zero
  | g :: z, a, h => by
    have ih : ratPos.nn (A (A (A a (gnorm2 g)) (cmul C z.length)) (N ((z.map gnorm2).foldl addQ (addQ a (gnorm2 g))))) :=
      fold_bd C z (addQ a (gnorm2 g)) (fun i hi => h (i + 1) (Nat.succ_lt_succ hi))
    have h0 : ratPos.nn (A C (N (gnorm2 g))) := h 0 (Nat.zero_lt_succ _)
    show ratPos.nn (A (A a (A (cmul C z.length) C)) (N ((z.map gnorm2).foldl addQ (addQ a (gnorm2 g)))))
    exact GNormBd.nn_eq _ _ (by
        generalize (z.map gnorm2).foldl addQ (addQ a (gnorm2 g)) = F
        generalize cmul C z.length = c
        generalize gnorm2 g = x
        lib_ring)
      (ratPos.nn_add _ _ ih h0)

/-- **|z|^2 <= n C when z has n coordinates, each of squared norm at most C.** -/
theorem sum_bd (C : Q) (z : List GQ) (n : Nat) (hl : z.length = n)
    (h : ∀ i, i < n → ratPos.nn (A C (N (gnorm2 (nthD z i gzero))))) :
    ratPos.nn (A (cmul C n) (N (sumQL (z.map gnorm2)))) := by
  subst hl
  have f := fold_bd C z zeroQ h
  exact GNormBd.nn_eq _ _ (by
      show A (cmul C z.length) (N ((z.map gnorm2).foldl addQ zeroQ)) = _
      generalize (z.map gnorm2).foldl addQ zeroQ = F
      generalize cmul C z.length = c
      show A c (N F) = A (A ratR.zero c) (N F)
      lib_ring) f

/-- **R = 1/r + X + 1 > 0.** -/
theorem R_pos (r X : Q) (hr : PosQ r) (hX : ratPos.nn X) : PosQ (A (A (invQ r) X) ratR.one) :=
  pos_add1 _ (ratPos.nn_add _ _ (LoDir2.nn_inv r (CauchyBr.nn_of_posQ r hr)) hX)

/-- **1/R^2 <= S when r^2 <= S.** -/
theorem shell_lo (r X S : Q) (hr : PosQ r) (hX : ratPos.nn X) (hS : leQ (mulQ r r) S) :
    leQ (invQ (mulQ (A (A (invQ r) X) ratR.one) (A (A (invQ r) X) ratR.one))) S := by
  have hRp := R_pos r X hr hX
  have hRRp : PosQ (mulQ (A (A (invQ r) X) ratR.one) (A (A (invQ r) X) ratR.one)) := UpPick.pos_mul2 _ _ hRp hRp
  have hir : M r (invQ r) = ratR.one := mul_invQ r (QAbs.ne_of_pos r hr)
  have hiRR : M (M (A (A (invQ r) X) ratR.one) (A (A (invQ r) X) ratR.one))
      (invQ (M (A (A (invQ r) X) ratR.one) (A (A (invQ r) X) ratR.one))) = ratR.one :=
    mul_invQ _ (QAbs.ne_of_pos _ hRRp)
  have hiRRn : ratPos.nn (invQ (M (A (A (invQ r) X) ratR.one) (A (A (invQ r) X) ratR.one))) :=
    LoDir2.nn_inv _ (CauchyBr.nn_of_posQ _ hRRp)
  have hrn := CauchyBr.nn_of_posQ r hr
  have hRr : M (A (A (invQ r) X) ratR.one) r = A ratR.one (M (A X ratR.one) r) :=
    calc M (A (A (invQ r) X) ratR.one) r = A (M r (invQ r)) (M (A X ratR.one) r) := by lib_ring
      _ = A ratR.one (M (A X ratR.one) r) := by rw [hir]
  have hu : ratPos.nn (M (A X ratR.one) r) := ratPos.nn_mul _ _ (ratPos.nn_add _ _ hX ex_one_nn) hrn
  have hS' : ratPos.nn (A S (N (M r r))) := QLe.nn_sub_of_le hS
  apply QLe.le_of_nn_sub
  show ratPos.nn (A S (N (invQ (M (A (A (invQ r) X) ratR.one) (A (A (invQ r) X) ratR.one)))))
  have e : A S (N (invQ (M (A (A (invQ r) X) ratR.one) (A (A (invQ r) X) ratR.one))))
      = A (A S (N (M r r))) (M (invQ (M (A (A (invQ r) X) ratR.one) (A (A (invQ r) X) ratR.one)))
          (A (A (M (A X ratR.one) r) (M (A X ratR.one) r)) (M (M (A X ratR.one) r) (M (A X ratR.one) r)))) :=
    calc A S (N (invQ (M (A (A (invQ r) X) ratR.one) (A (A (invQ r) X) ratR.one))))
        = A (A S (N (M r r))) (A (M (M (M (A (A (invQ r) X) ratR.one) (A (A (invQ r) X) ratR.one))
            (invQ (M (A (A (invQ r) X) ratR.one) (A (A (invQ r) X) ratR.one)))) (M r r))
            (N (invQ (M (A (A (invQ r) X) ratR.one) (A (A (invQ r) X) ratR.one))))) := by
          rw [hiRR]
          generalize invQ (M (A (A (invQ r) X) ratR.one) (A (A (invQ r) X) ratR.one)) = j
          lib_ring
      _ = A (A S (N (M r r))) (M (invQ (M (A (A (invQ r) X) ratR.one) (A (A (invQ r) X) ratR.one)))
            (A (M (M (A (A (invQ r) X) ratR.one) r) (M (A (A (invQ r) X) ratR.one) r)) (N ratR.one))) := by
          generalize invQ (M (A (A (invQ r) X) ratR.one) (A (A (invQ r) X) ratR.one)) = j
          generalize invQ r = ir
          lib_ring
      _ = A (A S (N (M r r))) (M (invQ (M (A (A (invQ r) X) ratR.one) (A (A (invQ r) X) ratR.one)))
            (A (M (A ratR.one (M (A X ratR.one) r)) (A ratR.one (M (A X ratR.one) r))) (N ratR.one))) := by
          rw [hRr]
      _ = _ := by
          generalize invQ (M (A (A (invQ r) X) ratR.one) (A (A (invQ r) X) ratR.one)) = j
          lib_ring
  rw [e]
  exact ratPos.nn_add _ _ hS' (ratPos.nn_mul _ _ hiRRn
    (ratPos.nn_add _ _ (ratPos.nn_add _ _ hu hu) (ratPos.nn_mul _ _ hu hu)))

/-- **S <= R^2 when S <= X.** -/
theorem shell_hi (r X S : Q) (hr : PosQ r) (hX : ratPos.nn X) (hS : ratPos.nn (A X (N S))) :
    leQ S (mulQ (A (A (invQ r) X) ratR.one) (A (A (invQ r) X) ratR.one)) := by
  have hir := LoDir2.nn_inv r (CauchyBr.nn_of_posQ r hr)
  have hRn := CauchyBr.nn_of_posQ _ (R_pos r X hr hX)
  apply QLe.le_of_nn_sub
  show ratPos.nn (A (M (A (A (invQ r) X) ratR.one) (A (A (invQ r) X) ratR.one)) (N S))
  exact GNormBd.nn_eq _ (A (A (A X (N S)) (A (invQ r) ratR.one)) (M (A (A (invQ r) X) ratR.one) (A (invQ r) X)))
    (by generalize invQ r = ir; lib_ring)
    (ratPos.nn_add _ _ (ratPos.nn_add _ _ hS (ratPos.nn_add _ _ hir ex_one_nn)) (ratPos.nn_mul _ _ hRn (ratPos.nn_add _ _ hir hX)))

/-- **The coordinate bound and the shell bounds at one point and index.** -/
theorem in_shell (σ : SSimplex) (Nn : Nat) (r B : Q) (hr : PosQ r) (hB : ratPos.nn B) (t : List Q) (n : Nat)
    (hl : (σ.map t).length = Nn + 1)
    (hb : ∀ i, i < Nn + 1 → leQ (gnorm2 (nthD (σ.map t) i zeroC n)) (mulQ (A B ratR.one) (A B ratR.one)))
    (hs : leQ (mulQ r r) (sumQL (((σ.map t).map (fun c => c n)).map gnorm2))) :
    leQ (invQ (mulQ (A (A (invQ r) (cmul (M (A B ratR.one) (A B ratR.one)) (Nn + 1))) ratR.one)
        (A (A (invQ r) (cmul (M (A B ratR.one) (A B ratR.one)) (Nn + 1))) ratR.one)))
      (sumQL (((σ.map t).map (fun c => c n)).map gnorm2)) ∧
    leQ (sumQL (((σ.map t).map (fun c => c n)).map gnorm2))
      (mulQ (A (A (invQ r) (cmul (M (A B ratR.one) (A B ratR.one)) (Nn + 1))) ratR.one)
        (A (A (invQ r) (cmul (M (A B ratR.one) (A B ratR.one)) (Nn + 1))) ratR.one)) := by
  have hC : ratPos.nn (M (A B ratR.one) (A B ratR.one)) :=
    ratPos.nn_mul _ _ (ratPos.nn_add _ _ hB ex_one_nn) (ratPos.nn_add _ _ hB ex_one_nn)
  have hX := cmul_nn _ hC (Nn + 1)
  refine ⟨shell_lo r _ _ hr hX hs, shell_hi r _ _ hr hX (sum_bd _ _ (Nn + 1) ((len_map' n _).trans hl) (fun i hi => ?_))⟩
  rw [nthD_ev n]
  exact QLe.nn_sub_of_le (hb i hi)

/-- **Shell continuity along a simplex away from 0 gives CoefOK.** -/
theorem coef_oks (σ : SSimplex) (τ : FTerm) (Nn : Nat) (hm : UnifCont σ.d Nn σ.map) (hsh : ShellOn σ)
    (hτ : ∀ R e, PosQ R → PosQ e → ∃ δ, PosQ δ ∧ ∀ z w : List GQ, z.length = Nn + 1 → w.length = Nn + 1 →
      leQ (invQ (mulQ R R)) (sumQL (z.map gnorm2)) → leQ (sumQL (z.map gnorm2)) (mulQ R R) →
      leQ (invQ (mulQ R R)) (sumQL (w.map gnorm2)) → leQ (sumQL (w.map gnorm2)) (mulQ R R) →
      (∀ i, i ≤ Nn → leQ (gnorm2 (gsub (nthD z i gzero) (nthD w i gzero))) (mulQ δ δ)) →
      leQ (gnorm2 (gsub (τ.coef z) (τ.coef w))) (mulQ e e)) : CoefOK.CoefOK σ τ := by
  obtain ⟨B, hB, hall⟩ := UnifBd.unif_bd σ.d Nn σ.map hm
  obtain ⟨r, hr, hs⟩ := hsh
  have hC : ratPos.nn (M (A B ratR.one) (A B ratR.one)) :=
    ratPos.nn_mul _ _ (ratPos.nn_add _ _ hB ex_one_nn) (ratPos.nn_add _ _ hB ex_one_nn)
  have hRp := R_pos r _ hr (cmul_nn _ hC (Nn + 1))
  refine ⟨fun t ht => ⟨rfl, fun c hc => ?_⟩, fun e he => ?_⟩
  · cases hc with
    | tail _ h => exact nomatch h
    | head =>
      intro e he
      obtain ⟨δ0, hδ0, hcoef⟩ := hτ _ e hRp he
      have hl : (σ.map t).length = Nn + 1 := (hm.1 t ht).1
      obtain ⟨K3, hK3⟩ := hs t ht
      obtain ⟨n0, hn0⟩ := FinN.fin_N (fun i K => i < Nn + 1 → ∀ m n, K ≤ m → K ≤ n →
          leQ (gnorm2 (nthD (σ.map t) i zeroC m)) (mulQ (A B ratR.one) (A B ratR.one)) ∧
          leQ (gnorm2 (gsub (nthD (σ.map t) i zeroC m) (nthD (σ.map t) i zeroC n))) (mulQ δ0 δ0))
        (GridIdx.rng (Nn + 1)) (fun i _ => match Nat.decLt i (Nn + 1) with
          | isFalse hi => ⟨0, fun _ _ h => absurd h hi⟩
          | isTrue hi => by
            obtain ⟨K1, hK1⟩ := hall t ht i (by rw [hl]; exact hi)
            obtain ⟨K2, hK2⟩ := (hm.1 t ht).2 _ (nthD_mem zeroC (σ.map t) i (by rw [hl]; exact hi)) δ0 hδ0
            exact ⟨K1 + K2, fun K hK _ m n hmK hnK =>
              ⟨le_sq1 B _ hB (hK1 m (Nat.le_trans (Nat.le_add_right K1 K2) (Nat.le_trans hK hmK))),
               hK2 m n (Nat.le_trans (Nat.le_add_left K2 K1) (Nat.le_trans hK hmK))
                 (Nat.le_trans (Nat.le_add_left K2 K1) (Nat.le_trans hK hnK))⟩⟩)
      have hb : ∀ i, i < Nn + 1 → ∀ m n, n0 + K3 ≤ m → n0 + K3 ≤ n →
          leQ (gnorm2 (nthD (σ.map t) i zeroC m)) (mulQ (A B ratR.one) (A B ratR.one)) ∧
          leQ (gnorm2 (gsub (nthD (σ.map t) i zeroC m) (nthD (σ.map t) i zeroC n))) (mulQ δ0 δ0) :=
        fun i hi m n hmK hnK => hn0 i (GridIdx.mem_rng (Nn + 1) i hi) n0 (Nat.le_refl n0) hi m n
          (Nat.le_trans (Nat.le_add_right n0 K3) hmK) (Nat.le_trans (Nat.le_add_right n0 K3) hnK)
      refine ⟨n0 + K3, fun m n hmK hnK => ?_⟩
      have sm := in_shell σ Nn r B hr hB t m hl (fun i hi => (hb i hi m m hmK hmK).1)
        (hK3 m (Nat.le_trans (Nat.le_add_left K3 n0) hmK))
      have sn := in_shell σ Nn r B hr hB t n hl (fun i hi => (hb i hi n n hnK hnK).1)
        (hK3 n (Nat.le_trans (Nat.le_add_left K3 n0) hnK))
      refine hcoef _ _ ((len_map' m _).trans hl) ((len_map' n _).trans hl) sm.1 sm.2 sn.1 sn.2 (fun i hi => ?_)
      rw [nthD_ev m, nthD_ev n]
      exact (hb i (Nat.lt_succ_of_le hi) m n hmK hnK).2
  · obtain ⟨δ0, hδ0, hcoef⟩ := hτ _ e hRp he
    have hδh : PosQ (M Bisect.c2 δ0) := UpPick.pos_mul2 _ _ c2_pos hδ0
    obtain ⟨δ', hδ', hcl⟩ := hm.2 (M Bisect.c2 δ0) hδh
    refine ⟨δ', hδ', fun t t' ht ht' hc => ⟨rfl, fun i hi => ?_⟩⟩
    rw [lt_one i hi]
    intro η hη
    have vd := hcl t t' ht ht' hc
    have hl : (σ.map t).length = Nn + 1 := (hm.1 t ht).1
    have hl' : (σ.map t').length = Nn + 1 := (hm.1 t' ht').1
    obtain ⟨K3, hK3⟩ := hs t ht
    obtain ⟨K4, hK4⟩ := hs t' ht'
    obtain ⟨n0, hn0⟩ := FinN.fin_N (fun i n => i < Nn + 1 →
        leQ (gnorm2 (nthD (σ.map t) i zeroC n)) (mulQ (A B ratR.one) (A B ratR.one)) ∧
        leQ (gnorm2 (nthD (σ.map t') i zeroC n)) (mulQ (A B ratR.one) (A B ratR.one)) ∧
        leQ (gnorm2 (gsub (nthD (σ.map t) i zeroC n) (nthD (σ.map t') i zeroC n))) (mulQ δ0 δ0))
      (GridIdx.rng (Nn + 1)) (fun i _ => match Nat.decLt i (Nn + 1) with
        | isFalse hi => ⟨0, fun _ _ h => absurd h hi⟩
        | isTrue hi => by
          obtain ⟨K1, hK1⟩ := hall t ht i (by rw [hl]; exact hi)
          obtain ⟨K1', hK1'⟩ := hall t' ht' i (by rw [hl']; exact hi)
          obtain ⟨K2, hK2⟩ := vd.2 i (by rw [hl]; exact hi) (M Bisect.c2 δ0) hδh
          refine ⟨K1 + K1' + K2, fun n hn _ => ⟨le_sq1 B _ hB (hK1 n (Nat.le_trans
              (Nat.le_trans (Nat.le_add_right K1 K1') (Nat.le_add_right (K1 + K1') K2)) hn)),
            le_sq1 B _ hB (hK1' n (Nat.le_trans
              (Nat.le_trans (Nat.le_add_left K1' K1) (Nat.le_add_right (K1 + K1') K2)) hn)), ?_⟩⟩
          have q := hK2 n (Nat.le_trans (Nat.le_add_left K2 (K1 + K1')) hn)
          rw [half_sum δ0] at q
          exact q)
    refine ⟨n0 + K3 + K4, fun n hn => ?_⟩
    have l0 : n0 ≤ n := Nat.le_trans (Nat.le_trans (Nat.le_add_right n0 K3) (Nat.le_add_right (n0 + K3) K4)) hn
    have l3 : K3 ≤ n := Nat.le_trans (Nat.le_trans (Nat.le_add_left K3 n0) (Nat.le_add_right (n0 + K3) K4)) hn
    have l4 : K4 ≤ n := Nat.le_trans (Nat.le_add_left K4 (n0 + K3)) hn
    have hb := fun i (hi : i < Nn + 1) => hn0 i (GridIdx.mem_rng (Nn + 1) i hi) n l0 hi
    have st := in_shell σ Nn r B hr hB t n hl (fun i hi => (hb i hi).1) (hK3 n l3)
    have st' := in_shell σ Nn r B hr hB t' n hl' (fun i hi => (hb i hi).2.1) (hK4 n l4)
    have q := hcoef _ _ ((len_map' n _).trans hl) ((len_map' n _).trans hl') st.1 st.2 st'.1 st'.2 (fun i hi => by
      rw [nthD_ev n, nthD_ev n]
      exact (hb i (Nat.lt_succ_of_le hi)).2.2)
    exact sq_le_add _ e η (CauchyBr.nn_of_posQ e he) (CauchyBr.nn_of_posQ η hη) q

end CoefOKS

#print axioms CoefOKS.cmul
#print axioms CoefOKS.cmul_nn
#print axioms CoefOKS.fold_bd
#print axioms CoefOKS.sum_bd
#print axioms CoefOKS.R_pos
#print axioms CoefOKS.shell_lo
#print axioms CoefOKS.shell_hi
#print axioms CoefOKS.in_shell
#print axioms CoefOKS.coef_oks
