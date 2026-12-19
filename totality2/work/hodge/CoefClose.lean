/-
  hodge/CoefClose.lean — HODGE goal HC-T3c-3g3c1 (the coefficient of a term at close points): if sigma.map is
  uniformly continuous on the simplex and the coefficient f of a term is continuous on bounded sets (the clause of
  ContCoef for one term), then for every e > 0 some delta' > 0 works for all pairs of points: if t, t' are
  delta'-close then from some index on, f at the n-th approximations of sigma(t) and sigma(t') differ by at most e in
  each real coordinate (the hypothesis hcc of hodge/PullCloseR). The radius is B + 1 with B the uniform bound of
  hodge/UnifBd; the closeness of sigma(t), sigma(t') is taken with half of the modulus of f (hodge/Bisect.c2).
    pos_add1      B + 1 > 0 for B >= 0
    c2_pos        1/2 > 0
    len_map', nthD_ev   the n-th approximation of a vector
    le_sq1        |z|^2 <= B^2 gives |z|^2 <= (B + 1)^2
    coef_close_sq the statement with the squared norm
    coef_close    the statement
  Lean 4 core plus hodge/UnifBd, hodge/FinN, hodge/GNormBd, hodge/Bisect, hodge/UpPick. Proofs by hand.
-/
import hodge.UnifBd
import hodge.FinN
import hodge.GNormBd
import hodge.Bisect
import hodge.UpPick

namespace CoefClose
open Open.HodgeF LibRat Open.RQ LibRing GridBd

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **B + 1 > 0 for B >= 0.** -/
theorem pos_add1 (B : Q) (hB : ratPos.nn B) : PosQ (A B ratR.one) :=
  QAbs.pos_of _ (ratPos.nn_add _ _ hB ex_one_nn) (fun h => by
    have e : N ratR.one = B := by
      calc N ratR.one = A (A B ratR.one) (N ratR.one) := by
            rw [h]
            show N ratR.one = A ratR.zero (N ratR.one)
            lib_ring
        _ = B := by lib_ring
    have z : ratR.one = ratR.zero := rat_antisymm ratR.one ex_one_nn (e ▸ hB)
    exact QAbs.ne_of_pos oneQ TriangWLPO.pos1 z)

/-- **1/2 > 0.** -/
theorem c2_pos : PosQ Bisect.c2 := by
  show (0 : Int) < Bisect.c2.num
  have e : Bisect.c2.num = 1 := rfl
  rw [e]
  exact Int.NonNeg.mk 0

theorem len_map' (n : Nat) : ∀ v : CVec, (v.map (fun c => c n)).length = v.length
  | [] => rfl
  | _ :: v => congrArg Nat.succ (len_map' n v)

theorem nthD_ev (n : Nat) : ∀ (v : CVec) (i : Nat), nthD (v.map (fun c => c n)) i gzero = nthD v i zeroC n
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: v, i + 1 => nthD_ev n v i

/-- **|z|^2 <= B^2 gives |z|^2 <= (B + 1)^2.** -/
theorem le_sq1 (B x : Q) (hB : ratPos.nn B) (h : ratPos.nn (A (M B B) (N x))) :
    leQ x (mulQ (A B ratR.one) (A B ratR.one)) :=
  QLe.le_of_nn_sub (GNormBd.nn_eq _ (A (A (M B B) (N x)) (A (M (A B ratR.one) (A B ratR.one)) (N (M B B))))
    (by show A (M (A B ratR.one) (A B ratR.one)) (N x) = _; lib_ring)
    (ratPos.nn_add _ _ h (sq_mono B (A B ratR.one) hB
      (GNormBd.nn_eq _ ratR.one (by lib_ring) ex_one_nn))))

theorem half_sum (δ : Q) : addQ (M Bisect.c2 δ) (M Bisect.c2 δ) = δ := by
  show A (M Bisect.c2 δ) (M Bisect.c2 δ) = δ
  have e : A (M Bisect.c2 δ) (M Bisect.c2 δ) = M (M (A ratR.one ratR.one) Bisect.c2) δ := by lib_ring
  rw [e, Bisect.two_c2]
  lib_ring

/-- **The coefficient of a term at close points, from some index on (squared form).** -/
theorem coef_close_sq (σ : SSimplex) (τ : FTerm) (Nn : Nat) (hm : UnifCont σ.d Nn σ.map)
    (hτ : ∀ R e, PosQ R → PosQ e → ∃ δ, PosQ δ ∧ ∀ z w : List GQ, z.length = Nn + 1 → w.length = Nn + 1 →
      (∀ i, i ≤ Nn → leQ (gnorm2 (nthD z i gzero)) (mulQ R R)) →
      (∀ i, i ≤ Nn → leQ (gnorm2 (gsub (nthD z i gzero) (nthD w i gzero))) (mulQ δ δ)) →
      leQ (gnorm2 (gsub (τ.coef z) (τ.coef w))) (mulQ e e)) :
    ∀ e, PosQ e → ∃ δ', PosQ δ' ∧ ∀ t t', InSimplex σ.d t → InSimplex σ.d t' → CloseL t t' δ' →
      ∃ n0, ∀ n, n0 ≤ n → leQ (gnorm2 (gsub (τ.coef ((σ.map t).map (fun c => c n)))
        (τ.coef ((σ.map t').map (fun c => c n))))) (mulQ e e) := by
  obtain ⟨B, hB, hall⟩ := UnifBd.unif_bd σ.d Nn σ.map hm
  intro e he
  obtain ⟨δ0, hδ0, hcoef⟩ := hτ (A B ratR.one) e (pos_add1 B hB) he
  have hδh : PosQ (M Bisect.c2 δ0) := UpPick.pos_mul2 _ _ c2_pos hδ0
  obtain ⟨δ', hδ', hcl⟩ := hm.2 (M Bisect.c2 δ0) hδh
  refine ⟨δ', hδ', fun t t' ht ht' hc => ?_⟩
  have vd := hcl t t' ht ht' hc
  have hl : (σ.map t).length = Nn + 1 := (hm.1 t ht).1
  have hl' : (σ.map t').length = Nn + 1 := (hm.1 t' ht').1
  obtain ⟨n0, hn0⟩ := FinN.fin_N (fun i n => i < Nn + 1 →
      leQ (gnorm2 (nthD (σ.map t) i zeroC n)) (mulQ (A B ratR.one) (A B ratR.one)) ∧
      leQ (gnorm2 (gsub (nthD (σ.map t) i zeroC n) (nthD (σ.map t') i zeroC n))) (mulQ δ0 δ0))
    (GridIdx.rng (Nn + 1)) (fun i _ => match Nat.decLt i (Nn + 1) with
      | isFalse hi => ⟨0, fun _ _ h => absurd h hi⟩
      | isTrue hi => by
        obtain ⟨K1, hK1⟩ := hall t ht i (by rw [hl]; exact hi)
        obtain ⟨K2, hK2⟩ := vd.2 i (by rw [hl]; exact hi) (M Bisect.c2 δ0) hδh
        refine ⟨K1 + K2, fun n hn _ => ⟨le_sq1 B _ hB (hK1 n (Nat.le_trans (Nat.le_add_right K1 K2) hn)), ?_⟩⟩
        have q := hK2 n (Nat.le_trans (Nat.le_add_left K2 K1) hn)
        rw [half_sum δ0] at q
        exact q)
  refine ⟨n0, fun n hn => hcoef _ _
    ((len_map' n _).trans hl) ((len_map' n _).trans hl') (fun i hi => ?_) (fun i hi => ?_)⟩
  · rw [nthD_ev n]
    exact (hn0 i (GridIdx.mem_rng (Nn + 1) i (Nat.lt_succ_of_le hi)) n hn (Nat.lt_succ_of_le hi)).1
  · rw [nthD_ev n, nthD_ev n]
    exact (hn0 i (GridIdx.mem_rng (Nn + 1) i (Nat.lt_succ_of_le hi)) n hn (Nat.lt_succ_of_le hi)).2

/-- **The coefficient of a term at close points, from some index on.** -/
theorem coef_close (σ : SSimplex) (τ : FTerm) (Nn : Nat) (hm : UnifCont σ.d Nn σ.map)
    (hτ : ∀ R e, PosQ R → PosQ e → ∃ δ, PosQ δ ∧ ∀ z w : List GQ, z.length = Nn + 1 → w.length = Nn + 1 →
      (∀ i, i ≤ Nn → leQ (gnorm2 (nthD z i gzero)) (mulQ R R)) →
      (∀ i, i ≤ Nn → leQ (gnorm2 (gsub (nthD z i gzero) (nthD w i gzero))) (mulQ δ δ)) →
      leQ (gnorm2 (gsub (τ.coef z) (τ.coef w))) (mulQ e e)) :
    ∀ e, PosQ e → ∃ δ', PosQ δ' ∧ ∀ t t', InSimplex σ.d t → InSimplex σ.d t' → CloseL t t' δ' →
      ∃ n0, ∀ n, n0 ≤ n → GBd.GBd (gsub (τ.coef ((σ.map t).map (fun c => c n)))
        (τ.coef ((σ.map t').map (fun c => c n)))) e := fun e he => by
  obtain ⟨δ', hδ', h⟩ := coef_close_sq σ τ Nn hm hτ e he
  exact ⟨δ', hδ', fun t t' ht ht' hc => match h t t' ht ht' hc with
    | ⟨n0, hn0⟩ => ⟨n0, fun n hn => GNormBd.gbd_of_norm _ e (CauchyBr.nn_of_posQ e he) (hn0 n hn)⟩⟩

end CoefClose

#print axioms CoefClose.pos_add1
#print axioms CoefClose.c2_pos
#print axioms CoefClose.len_map'
#print axioms CoefClose.nthD_ev
#print axioms CoefClose.le_sq1
#print axioms CoefClose.half_sum
#print axioms CoefClose.coef_close_sq
#print axioms CoefClose.coef_close
