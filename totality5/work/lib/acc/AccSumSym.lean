/-
  lib/acc/AccSumSym.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, composite m): the top majority of
  AccSumMaj as one SYM gate over AND gates. The sum of the folded seed polynomials is one integer polynomial sumP Ps;
  its nested reading depends only on the value modulo the innermost modulus (AccSymSeed.nest_sym), so negative
  monomials are repeated lastD − 1 times and, at every input x,
      majZ #ss (nest ms (#true ANDs of symS at x)) = output bit      (sym_mixed),
  with one AND list symS (independent of x) and |symS| ≤ lastD · norm (sumP Ps).
    polsS, sumZ_sumP          the seed polynomials and their sum
    lastD_ms                  the innermost modulus is positive
    symS, sym_mixed, len_symS the SYM gate over AND gates and its length
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSumMaj

namespace LibAccSumSym
open LibMod LibInt LibZp LibAccMultilin LibAccBMod LibAccEvalI LibAccGateI LibAccSubstI LibAccLayerC LibAccWirePol
  LibAccGatePolL LibAccDepthSeed LibAccFold2 LibAccFoldI LibAccDepthBd LibAccDepth2 LibAccDegI LibAccNormI
  LibAccFoldStep LibAccFoldA LibAccTopMajC LibAccShortSize LibAccGoodMajor LibAccFqRounds LibAccSumFold LibAccTopMaj
  LibAccTopOne LibAccGateDeg LibAccSumMaj LibAccSymSeed LibAccMajSum LibAccPolAnd LibAccTopSum

/-- the folded seed polynomials. -/
def polsS (Gl : GL) (Bd : List (Nat × Nat)) (w : Nat) (ss : List (List (List (List Nat)))) : List PolI :=
  mapL (fun σ => (foldB2 (layT Gl σ) Bd 1 (lenS ss) (varI w)).1) ss

theorem sumZ_sumP (v : Nat → Int) {α : Type} (P : α → PolI) : ∀ l : List α,
    sumZ (fun x => evalI (P x) v) l = evalI (sumP (mapL P l)) v
  | [] => rfl
  | x :: l => by
    show evalI (P x) v + sumZ _ l = evalI (P x ++ sumP (mapL P l)) v
    rw [evalI_app, sumZ_sumP v P l]

theorem lastD_ms : ∀ (Gl : GL) (M : Nat) (Bd : List (Nat × Nat)) (D' N' : Nat), 0 < M → 0 < lastD M (msOf Gl Bd D' N')
  | [], _, _, _, _, h => h
  | (_, k, _, _) :: Gl, _, Bd, _, _, _ => lastD_ms Gl _ (tlB Bd) _ _ (sqNat_pos (Nat.zero_lt_succ k) _)

/-- the SYM gate's AND list. -/
def symS (gs : List LG) (k n t : Nat) (Gl : GL) (Bd : List (Nat × Nat)) (w : Nat) (ss : List (List (List (List Nat)))) :
    List (List Nat) :=
  symL (sumP (polsS ((gs, k, n, t) :: Gl) Bd w ss))
    (lastD (sqNat (k + 1) (depth2 (lenS ss))) (msOf Gl (tlB Bd) (1 * (3 ^ depth2 (lenS ss) * (hdB Bd).1))
      (lenS ss * aN (depth2 (lenS ss)) (hdB Bd).2 ^ 1)) - 1)

/-- **The top majority as one SYM gate over AND gates, mixed primes.** -/
theorem sym_mixed (n : Nat) (x : Nat → Bool) (gs : List LG) (k nn t : Nat) (Gl : GL) (Bd : List (Nat × Nat))
    (hS : StatOK ((gs, k, nn, t) :: Gl)) (w : Nat) (ss : List (List (List (List Nat))))
    (hB : AllP (fun σ => BdOK (layT ((gs, k, nn, t) :: Gl) σ) Bd) ss)
    (hmaj : lenS ss < 2 * goodC (fun σ => decide (badS (lbs (varL n x) ((gs, k, nn, t) :: Gl)) σ = 0)) ss) :
    majZ (lenS ss) (nest (msOf ((gs, k, nn, t) :: Gl) Bd 1 (lenS ss))
      (Int.ofNat (cntA (nthB (varL n x)) (symS gs k nn t Gl Bd w ss)))) =
      nthB (valsG (varL n x) ((gs, k, nn, t) :: Gl)) w := by
  have hm := sum_maj (varL n x) ((gs, k, nn, t) :: Gl) Bd hS w ss hB hmaj
  rw [sumZ_sumP] at hm
  have hp : 0 < lastD (sqNat (k + 1) (depth2 (lenS ss))) (msOf Gl (tlB Bd) (1 * (3 ^ depth2 (lenS ss) * (hdB Bd).1))
      (lenS ss * aN (depth2 (lenS ss)) (hdB Bd).2 ^ 1)) :=
    lastD_ms Gl _ (tlB Bd) _ _ (sqNat_pos (Nat.zero_lt_succ k) _)
  have e := nest_sym _ _ hp (nthB (varL n x)) (sumP (polsS ((gs, k, nn, t) :: Gl) Bd w ss))
  rw [← evalI_congr (emb_bI n x)] at e
  unfold symS
  show majZ (lenS ss) (nest (sqNat (k + 1) (depth2 (lenS ss)) :: msOf Gl (tlB Bd) (1 * (3 ^ depth2 (lenS ss) * (hdB Bd).1))
      (lenS ss * aN (depth2 (lenS ss)) (hdB Bd).2 ^ 1)) _) = _
  rw [← e]
  exact hm

theorem len_symS (gs : List LG) (k n t : Nat) (Gl : GL) (Bd : List (Nat × Nat)) (w : Nat) (ss : List (List (List (List Nat)))) :
    lenL (symS gs k n t Gl Bd w ss) ≤
      lastD (sqNat (k + 1) (depth2 (lenS ss))) (msOf Gl (tlB Bd) (1 * (3 ^ depth2 (lenS ss) * (hdB Bd).1))
        (lenS ss * aN (depth2 (lenS ss)) (hdB Bd).2 ^ 1)) * norm (sumP (polsS ((gs, k, n, t) :: Gl) Bd w ss)) := by
  have hp : 0 < lastD (sqNat (k + 1) (depth2 (lenS ss))) (msOf Gl (tlB Bd) (1 * (3 ^ depth2 (lenS ss) * (hdB Bd).1))
      (lenS ss * aN (depth2 (lenS ss)) (hdB Bd).2 ^ 1)) :=
    lastD_ms Gl _ (tlB Bd) _ _ (sqNat_pos (Nat.zero_lt_succ k) _)
  unfold symS
  generalize lastD (sqNat (k + 1) (depth2 (lenS ss))) (msOf Gl (tlB Bd) (1 * (3 ^ depth2 (lenS ss) * (hdB Bd).1))
      (lenS ss * aN (depth2 (lenS ss)) (hdB Bd).2 ^ 1)) = Q at hp ⊢
  have h := len_sym (sumP (polsS ((gs, k, n, t) :: Gl) Bd w ss)) (Q - 1)
  match Nat.le.dest hp with
  | ⟨d, hd⟩ =>
    have h1 : Q = d + 1 := by rw [← hd]; lib_nat
    rw [h1, sub_cancel d 1] at h
    rw [h1, sub_cancel d 1]
    exact h

end LibAccSumSym

#print axioms LibAccSumSym.sumZ_sumP
#print axioms LibAccSumSym.lastD_ms
#print axioms LibAccSumSym.sym_mixed
#print axioms LibAccSumSym.len_symS
