/-
  lib/PolWExact.lean — T46 shared library: every division step of window 1's Witt sum recursion is exact, for every n
  (eighth part of path (a) of the open step L-WITTPOLY). In the tower Z[X_0, …, X_(2n+3)] the numerator of step n + 1
  is p^(n+1) times the Witt coordinate (ghost equations), so every coefficient is divisible (lib/PolWRead).
    inter_vr                  inter (X_(2i)) (X_(2i+1)) = X
    normP_numRest, supp_numRest
    exact_add                 divOK (p^(j+1)) (numRest p numAdd j) = true for every j
    wAdd_eq_all               the polynomial Witt sum equals wadd for every n, with no test
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PolWRead

namespace LibPolWExact
open DetChain LibRing LibSum LibZp LibCastZ LibRingHm LibFrobRing LibGhostInt LibFrobTower LibWittFun LibWittAny
  LibWittExist LibWittVT LibPolWEval LibPolWMul LibPolWGhost LibPolWDiv LibPolWRec LibPolWSupp LibPolWAdd LibPolWLen
  LibPolWNorm LibPolWRead LibNatMod LibMod

theorem mod2_cases (t : Nat) : t % 2 = 0 ∨ t % 2 = 1 := by
  rw [mod_eq_md two_pos]
  have h := md_lt two_pos t
  match hm : md 2 t, h with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr rfl
  | n + 2, h' => exact absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h')) (Nat.not_lt_zero n)

theorem inter_id {R : Type} (z : Nat → R) (t : Nat) : inter (fun i => z (2 * i)) (fun i => z (2 * i + 1)) t = z t := by
  have e := div_add_mod' two_pos t
  show (if t % 2 == 0 then z (2 * (t / 2)) else z (2 * (t / 2) + 1)) = z t
  cases mod2_cases t with
  | inl h0 => rw [h0] at e ⊢; rw [Nat.add_zero] at e; rw [e]; rfl
  | inr h1 => rw [h1] at e ⊢; rw [e]; rfl

theorem normP_numRest (p : Nat) (num : Nat → PolW) (j : Nat) : NormP (numRest p num j) := by
  show NormP ((List.range (j + 1)).foldl _ _)
  rw [range_rng]
  show NormP ((rng j ++ [j]).foldl _ _)
  rw [foldl_app_one]
  exact normP_addW _ _

theorem supp_numAdd (p B m : Nat) (h : 2 * m + 1 < B) : SuppP B (numAdd p m) :=
  supp_addW _ _ _
    (supp_ghostW _ p m _ (fun _ hi => supp_varW _ _ (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.le_of_lt_succ hi)) (Nat.le_succ _)) h)))
    (supp_ghostW _ p m _ (fun _ hi => supp_varW _ _ (Nat.lt_of_le_of_lt (Nat.succ_le_succ (Nat.mul_le_mul_left 2 (Nat.le_of_lt_succ hi))) h)))

theorem supp_numRest (p B : Nat) (num : Nat → PolW) (j : Nat) (h : ∀ m, m < j + 2 → SuppP B (num m)) :
    SuppP B (numRest p num j) :=
  supp_foldl_add B _ _ (h (j + 1) (Nat.lt_succ_self _)) (j + 1) (fun i _ => supp_scW B _ _
    (supp_powW B _ (supp_wittList B p num j (fun m hm => h m (Nat.lt_succ_of_lt hm)) i) _))

variable {k : Nat} (hp : Prime1 (k + 1))

theorem pow_succ_pred (j : Nat) : ∃ M : Nat, (k + 2) ^ (j + 1) = M + 1 :=
  match h : (k + 2) ^ (j + 1), pow_pos' k (j + 1) with
  | 0, h0 => absurd h0 (by rw [show Nat.pow (k + 2) (j + 1) = (k + 2) ^ (j + 1) from rfl, h]; exact Nat.lt_irrefl 0)
  | M + 1, _ => ⟨M, rfl⟩

include hp in
/-- **One exact step, given the earlier ones.** -/
theorem exact_add_step (j : Nat)
    (hok : ∀ j', j' < j → divOK (Int.ofNat ((k + 2) ^ (j' + 1))) (numRest (k + 2) (numAdd (k + 2)) j') = true) :
    divOK (Int.ofNat ((k + 2) ^ (j + 1))) (numRest (k + 2) (numAdd (k + 2)) j) = true := by
  let M := 2 * (j + 2)
  let T := tw hp M
  let z : Nat → T.T := fun t => vr hp M t
  let X : Nat → T.T := fun i => z (2 * i)
  let Y : Nat → T.T := fun i => z (2 * i + 1)
  let W : V3 → Nat → T.T := fun v => match v with
    | .x => X
    | .y => Y
    | .z => X
  let E : Ex := .add (.v .x) (.v .y)
  have hW : ∀ v i, T.F.σ.f (W v i) = pw T.K (W v i) (k + 2) := fun v i => by
    cases v with
    | x => exact sig_vr hp _ _
    | y => exact sig_vr hp _ _
    | z => exact sig_vr hp _ _
  have hA : Adm T.F (Ph T.K k E W) := adm_ph T.F W hW E
  let c := wc T.F (Ph T.K k E W)
  let num := numAdd (k + 2)
  let q : Nat → T.T := fun i => evalW T.K (inter X Y) (nthW (wittList (k + 2) num j) i)
  have hΦ : ∀ m, evalW T.K (inter X Y) (num m) = Ph T.K k E W m := fun m => eval_numAdd T.K k X Y m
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
  have hsupp : SuppP M (numRest (k + 2) num j) := supp_numRest (k + 2) M num j (fun m hm => supp_numAdd (k + 2) M m (by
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
/-- **Every division step of the Witt sum recursion is exact.** -/
theorem exact_add : ∀ n j, j < n → divOK (Int.ofNat ((k + 2) ^ (j + 1))) (numRest (k + 2) (numAdd (k + 2)) j) = true
  | 0, j, h => absurd h (Nat.not_lt_zero j)
  | n + 1, j, h => by
    cases Nat.lt_or_ge j n with
    | inl hl => exact exact_add n j hl
    | inr hg =>
      have hj : j = n := Nat.le_antisymm (Nat.le_of_lt_succ h) hg
      rw [hj]
      exact exact_add_step hp n (fun j' hj' => exact_add n j' hj')

/-- **The polynomial Witt sum is wadd, for every n, with no test.** -/
theorem wAdd_eq_all {S : Type} (L : CRing S) (a b : Nat → S) (n : Nat) : wAddW L (k + 2) a b n = wadd hp L a b n :=
  wAdd_eq2 hp L a b n (exact_add hp n)

end LibPolWExact

#print axioms LibPolWExact.mod2_cases
#print axioms LibPolWExact.inter_id
#print axioms LibPolWExact.normP_numRest
#print axioms LibPolWExact.supp_numAdd
#print axioms LibPolWExact.supp_numRest
#print axioms LibPolWExact.pow_succ_pred
#print axioms LibPolWExact.exact_add_step
#print axioms LibPolWExact.exact_add
#print axioms LibPolWExact.wAdd_eq_all
