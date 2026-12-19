/-
  lib/PolWExactM.lean — T46 shared library: every division step of window 1's Witt product and negation recursions is
  exact, for every n (ninth part of path (a) of the open step L-WITTPOLY; same argument as lib/PolWExact).
    eval_numNeg'              evalW (inter a b) (numNeg m) = −w_m(a)
    supp_numMul, supp_numNeg  support of the numerators
    exact_mul, exact_neg      every division step is exact
    wMul_eq_all, wNeg_eq_all  the polynomial Witt product and negative equal wmul, wneg for every n, with no test
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PolWExact
import lib.PolWNeg

namespace LibPolWExactM
open DetChain LibRing LibSum LibZp LibCastZ LibRingHm LibFrobRing LibGhostInt LibFrobTower LibWittFun LibWittAny
  LibWittExist LibWittVT LibPolWEval LibPolWMul LibPolWGhost LibPolWDiv LibPolWRec LibPolWSupp LibPolWAdd LibPolWProd
  LibPolWLen LibPolWNeg LibPolWNorm LibPolWRead LibNatMod LibMod LibPolWExact

theorem eval_numNeg' {R : Type} (K : CRing R) (k : Nat) (a b : Nat → R) (m : Nat) :
    evalW K (inter a b) (numNeg (k + 2) m) = K.neg (ghost K k a m) := by
  show evalW K (inter a b) (scW _ _) = _
  rw [eval_scW, eval_ghostW, ghost_ext K k _ a m (fun i _ => eval_xW K a b i)]
  show K.mul (K.neg (K.add K.zero K.one)) _ = _
  generalize ghost K k a m = u; lib_ring

theorem supp_numMul (p B m : Nat) (h : 2 * m + 1 < B) : SuppP B (numMul p m) :=
  supp_mulW _ _ _
    (supp_ghostW _ p m _ (fun _ hi => supp_varW _ _ (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.le_of_lt_succ hi)) (Nat.le_succ _)) h)))
    (supp_ghostW _ p m _ (fun _ hi => supp_varW _ _ (Nat.lt_of_le_of_lt (Nat.succ_le_succ (Nat.mul_le_mul_left 2 (Nat.le_of_lt_succ hi))) h)))

theorem supp_numNeg (p B m : Nat) (h : 2 * m + 1 < B) : SuppP B (numNeg p m) :=
  supp_scW _ _ _
    (supp_ghostW _ p m _ (fun _ hi => supp_varW _ _ (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.le_of_lt_succ hi)) (Nat.le_succ _)) h)))

variable {k : Nat} (hp : Prime1 (k + 1))

include hp in
/-- **One exact step, given the earlier ones.** -/
theorem exact_mul_step (j : Nat)
    (hok : ∀ j', j' < j → divOK (Int.ofNat ((k + 2) ^ (j' + 1))) (numRest (k + 2) (numMul (k + 2)) j') = true) :
    divOK (Int.ofNat ((k + 2) ^ (j + 1))) (numRest (k + 2) (numMul (k + 2)) j) = true := by
  let M := 2 * (j + 2)
  let T := tw hp M
  let z : Nat → T.T := fun t => vr hp M t
  let X : Nat → T.T := fun i => z (2 * i)
  let Y : Nat → T.T := fun i => z (2 * i + 1)
  let W : V3 → Nat → T.T := fun v => match v with
    | .x => X
    | .y => Y
    | .z => X
  let E : Ex := .mul (.v .x) (.v .y)
  have hW : ∀ v i, T.F.σ.f (W v i) = pw T.K (W v i) (k + 2) := fun v i => by
    cases v with
    | x => exact sig_vr hp _ _
    | y => exact sig_vr hp _ _
    | z => exact sig_vr hp _ _
  have hA : Adm T.F (Ph T.K k E W) := adm_ph T.F W hW E
  let c := wc T.F (Ph T.K k E W)
  let num := numMul (k + 2)
  let q : Nat → T.T := fun i => evalW T.K (inter X Y) (nthW (wittList (k + 2) num j) i)
  have hΦ : ∀ m, evalW T.K (inter X Y) (num m) = Ph T.K k E W m := fun m => eval_numMul T.K k X Y m
  have hqc : ∀ i, i < j + 1 → q i = c i := wc_uniq T.F hp _ hA q j (fun m hm =>
    ((rec_ghost T.K k num (inter X Y) j hok m (Nat.le_of_lt_succ hm)).symm).trans (hΦ m))
  have hrest := eval_numRest T.K k num (inter X Y) j
  rw [hΦ (j + 1), ← wc_ghost T.F hp _ hA (j + 1)] at hrest
  have hs : sum (toSemi T.K) (fun i => T.K.mul (pw T.K (castN T.K (k + 2)) i)
        (pw T.K (evalW T.K (inter X Y) (nthW (wittList (k + 2) num j) i)) ((k + 2) ^ (j + 1 - i)))) (rng (j + 1)) =
      sum (toSemi T.K) (fun i => T.K.mul (pw T.K (castN T.K (k + 2)) i) (pw T.K (c i) (Nat.pow (k + 2) (j + 1 - i)))) (rng (j + 1)) :=
    sum_rng_ext T.K _ _ (j + 1) (fun i hi => by rw [show evalW T.K (inter X Y) (nthW (wittList (k + 2) num j) i) = q i from rfl, hqc i hi]; rfl)
  rw [hs] at hrest
  have hg : ghost T.K k c (j + 1) = T.K.add
      (sum (toSemi T.K) (fun i => T.K.mul (pw T.K (castN T.K (k + 2)) i) (pw T.K (c i) (Nat.pow (k + 2) (j + 1 - i)))) (rng (j + 1)))
      (T.K.mul (pw T.K (castN T.K (k + 2)) (j + 1)) (c (j + 1))) := by
    show sum (toSemi T.K) _ (rng (j + 1 + 1)) = _
    rw [LibSum.sum_rng_succ]
    show T.K.add _ (T.K.mul _ (pw T.K (c (j + 1)) (Nat.pow (k + 2) (j + 1 - (j + 1))))) = _
    rw [Nat.sub_self]
    show T.K.add _ (T.K.mul _ (T.K.mul T.K.one (c (j + 1)))) = _
    generalize sum (toSemi T.K) _ (rng (j + 1)) = s; generalize pw T.K (castN T.K (k + 2)) (j + 1) = a
    generalize c (j + 1) = u; lib_ring
  rw [hg] at hrest
  have hval : evalW T.K (inter X Y) (numRest (k + 2) num j) = T.K.mul (castN T.K ((k + 2) ^ (j + 1))) (c (j + 1)) := by
    rw [LibZpRing.castN_pow]
    revert hrest
    generalize evalW T.K (inter X Y) (numRest (k + 2) num j) = v
    generalize sum (toSemi T.K) _ (rng (j + 1)) = s
    generalize T.K.mul (pw T.K (castN T.K (k + 2)) (j + 1)) (c (j + 1)) = r
    intro h
    calc v = T.K.add (T.K.add v s) (T.K.neg s) := by lib_ring
      _ = r := by rw [h]; lib_ring
  have hsupp : SuppP M (numRest (k + 2) num j) := supp_numRest (k + 2) M num j (fun m hm => supp_numMul (k + 2) M m (by
    show 2 * m + 1 < 2 * (j + 2)
    exact (Nat.mul_le_mul_left 2 hm : 2 * (m + 1) ≤ 2 * (j + 2))))
  have hval' : evalW T.K z (numRest (k + 2) num j) = T.K.mul (castN T.K ((k + 2) ^ (j + 1))) (c (j + 1)) := by
    rw [← hval]
    exact (eval_suppP T.K _ _ M (fun t _ => (inter_id z t).symm) _ hsupp)
  match pow_succ_pred (k := k) j with
  | ⟨N, hN⟩ =>
    rw [hN] at hval' ⊢
    exact divOK_of N _ (coef_div hp M (N + 1) _ (normP_numRest _ _ j) hsupp _ hval')

include hp in
/-- **Every division step of the Witt product recursion is exact.** -/
theorem exact_mul : ∀ n j, j < n → divOK (Int.ofNat ((k + 2) ^ (j + 1))) (numRest (k + 2) (numMul (k + 2)) j) = true
  | 0, j, h => absurd h (Nat.not_lt_zero j)
  | n + 1, j, h => by
    cases Nat.lt_or_ge j n with
    | inl hl => exact exact_mul n j hl
    | inr hg =>
      have hj : j = n := Nat.le_antisymm (Nat.le_of_lt_succ h) hg
      rw [hj]
      exact exact_mul_step hp n (fun j' hj' => exact_mul n j' hj')

/-- **The polynomial Witt product is wmul, for every n, with no test.** -/
theorem wMul_eq_all {S : Type} (L : CRing S) (a b : Nat → S) (n : Nat) : wMulW L (k + 2) a b n = wmul hp L a b n :=
  wMul_eq2 hp L a b n (exact_mul hp n)

include hp in
/-- **One exact step, given the earlier ones.** -/
theorem exact_neg_step (j : Nat)
    (hok : ∀ j', j' < j → divOK (Int.ofNat ((k + 2) ^ (j' + 1))) (numRest (k + 2) (numNeg (k + 2)) j') = true) :
    divOK (Int.ofNat ((k + 2) ^ (j + 1))) (numRest (k + 2) (numNeg (k + 2)) j) = true := by
  let M := 2 * (j + 2)
  let T := tw hp M
  let z : Nat → T.T := fun t => vr hp M t
  let X : Nat → T.T := fun i => z (2 * i)
  let Y : Nat → T.T := fun i => z (2 * i + 1)
  let W : V3 → Nat → T.T := fun v => match v with
    | .x => X
    | .y => Y
    | .z => X
  let E : Ex := .neg (.v .x)
  have hW : ∀ v i, T.F.σ.f (W v i) = pw T.K (W v i) (k + 2) := fun v i => by
    cases v with
    | x => exact sig_vr hp _ _
    | y => exact sig_vr hp _ _
    | z => exact sig_vr hp _ _
  have hA : Adm T.F (Ph T.K k E W) := adm_ph T.F W hW E
  let c := wc T.F (Ph T.K k E W)
  let num := numNeg (k + 2)
  let q : Nat → T.T := fun i => evalW T.K (inter X Y) (nthW (wittList (k + 2) num j) i)
  have hΦ : ∀ m, evalW T.K (inter X Y) (num m) = Ph T.K k E W m := fun m => eval_numNeg' T.K k X Y m
  have hqc : ∀ i, i < j + 1 → q i = c i := wc_uniq T.F hp _ hA q j (fun m hm =>
    ((rec_ghost T.K k num (inter X Y) j hok m (Nat.le_of_lt_succ hm)).symm).trans (hΦ m))
  have hrest := eval_numRest T.K k num (inter X Y) j
  rw [hΦ (j + 1), ← wc_ghost T.F hp _ hA (j + 1)] at hrest
  have hs : sum (toSemi T.K) (fun i => T.K.mul (pw T.K (castN T.K (k + 2)) i)
        (pw T.K (evalW T.K (inter X Y) (nthW (wittList (k + 2) num j) i)) ((k + 2) ^ (j + 1 - i)))) (rng (j + 1)) =
      sum (toSemi T.K) (fun i => T.K.mul (pw T.K (castN T.K (k + 2)) i) (pw T.K (c i) (Nat.pow (k + 2) (j + 1 - i)))) (rng (j + 1)) :=
    sum_rng_ext T.K _ _ (j + 1) (fun i hi => by rw [show evalW T.K (inter X Y) (nthW (wittList (k + 2) num j) i) = q i from rfl, hqc i hi]; rfl)
  rw [hs] at hrest
  have hg : ghost T.K k c (j + 1) = T.K.add
      (sum (toSemi T.K) (fun i => T.K.mul (pw T.K (castN T.K (k + 2)) i) (pw T.K (c i) (Nat.pow (k + 2) (j + 1 - i)))) (rng (j + 1)))
      (T.K.mul (pw T.K (castN T.K (k + 2)) (j + 1)) (c (j + 1))) := by
    show sum (toSemi T.K) _ (rng (j + 1 + 1)) = _
    rw [LibSum.sum_rng_succ]
    show T.K.add _ (T.K.mul _ (pw T.K (c (j + 1)) (Nat.pow (k + 2) (j + 1 - (j + 1))))) = _
    rw [Nat.sub_self]
    show T.K.add _ (T.K.mul _ (T.K.mul T.K.one (c (j + 1)))) = _
    generalize sum (toSemi T.K) _ (rng (j + 1)) = s; generalize pw T.K (castN T.K (k + 2)) (j + 1) = a
    generalize c (j + 1) = u; lib_ring
  rw [hg] at hrest
  have hval : evalW T.K (inter X Y) (numRest (k + 2) num j) = T.K.mul (castN T.K ((k + 2) ^ (j + 1))) (c (j + 1)) := by
    rw [LibZpRing.castN_pow]
    revert hrest
    generalize evalW T.K (inter X Y) (numRest (k + 2) num j) = v
    generalize sum (toSemi T.K) _ (rng (j + 1)) = s
    generalize T.K.mul (pw T.K (castN T.K (k + 2)) (j + 1)) (c (j + 1)) = r
    intro h
    calc v = T.K.add (T.K.add v s) (T.K.neg s) := by lib_ring
      _ = r := by rw [h]; lib_ring
  have hsupp : SuppP M (numRest (k + 2) num j) := supp_numRest (k + 2) M num j (fun m hm => supp_numNeg (k + 2) M m (by
    show 2 * m + 1 < 2 * (j + 2)
    exact (Nat.mul_le_mul_left 2 hm : 2 * (m + 1) ≤ 2 * (j + 2))))
  have hval' : evalW T.K z (numRest (k + 2) num j) = T.K.mul (castN T.K ((k + 2) ^ (j + 1))) (c (j + 1)) := by
    rw [← hval]
    exact (eval_suppP T.K _ _ M (fun t _ => (inter_id z t).symm) _ hsupp)
  match pow_succ_pred (k := k) j with
  | ⟨N, hN⟩ =>
    rw [hN] at hval' ⊢
    exact divOK_of N _ (coef_div hp M (N + 1) _ (normP_numRest _ _ j) hsupp _ hval')

include hp in
/-- **Every division step of the Witt negative recursion is exact.** -/
theorem exact_neg : ∀ n j, j < n → divOK (Int.ofNat ((k + 2) ^ (j + 1))) (numRest (k + 2) (numNeg (k + 2)) j) = true
  | 0, j, h => absurd h (Nat.not_lt_zero j)
  | n + 1, j, h => by
    cases Nat.lt_or_ge j n with
    | inl hl => exact exact_neg n j hl
    | inr hg =>
      have hj : j = n := Nat.le_antisymm (Nat.le_of_lt_succ h) hg
      rw [hj]
      exact exact_neg_step hp n (fun j' hj' => exact_neg n j' hj')

/-- **The polynomial Witt negative is wneg, for every n, with no test.** -/
theorem wNeg_eq_all {S : Type} (L : CRing S) (a : Nat → S) (n : Nat) : wNegW L (k + 2) a n = wneg hp L a n :=
  wNeg_eq2 hp L a n (exact_neg hp n)

end LibPolWExactM

#print axioms LibPolWExactM.eval_numNeg'
#print axioms LibPolWExactM.supp_numMul
#print axioms LibPolWExactM.supp_numNeg
#print axioms LibPolWExactM.exact_mul_step
#print axioms LibPolWExactM.exact_mul
#print axioms LibPolWExactM.wMul_eq_all
#print axioms LibPolWExactM.exact_neg_step
#print axioms LibPolWExactM.exact_neg
#print axioms LibPolWExactM.wNeg_eq_all
