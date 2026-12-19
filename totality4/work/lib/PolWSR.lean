/-
  lib/PolWSR.lean — T46 shared library: window 1's polynomial Witt operations over a commutative ring up to
  equivalence (lib/CReal SRing) agree with the Witt operations of lib/WittSR, for every p and n, with no test.
  The evaluation natO, intO, powO, monO, evalO has the same recursion as natO … evalOps of window 1's lang/ThetaL
  (an operations bundle), so it applies to A_inf = W(O♭) over the setoid O♭.
    hm_evalO                      an SRing homomorphism commutes with evaluation (up to equivalence)
    evalO_suppP                   evaluations at equivalent points agree when the support is below the bound
    wAddO_eq, wMulO_eq, wNegO_eq  evalO (inter a b) (S_n, P_n, N_n) ≈ (a + b)_n, (a · b)_n, (−a)_n of WittSR
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PolWExactM
import lib.WittSR

namespace LibPolWSR
open DetChain LibRing LibZp LibCastZ LibRingHm LibFrobRing LibGhostInt LibFrobTower LibWittFun LibWittAny LibWittExist
  LibCReal LibSRingEv LibWittSR LibPolWEval LibPolWMul LibPolWGhost LibPolWDiv LibPolWRec LibPolWSupp LibPolWAdd
  LibPolWProd LibPolWLen LibPolWNeg LibPolWExact LibPolWExactM

section Ev
variable {T : Type} (S : SRing T)

def natO : Nat → T
  | 0 => S.zero
  | n + 1 => S.add (natO n) S.one

def intO : Int → T
  | Int.ofNat n => natO S n
  | Int.negSucc n => S.neg (natO S (n + 1))

def powO (a : T) : Nat → T
  | 0 => S.one
  | e + 1 => S.mul (powO a e) a

def monO (x : Nat → T) : MonW → Nat → T
  | [], _ => S.one
  | e :: es, k => S.mul (powO S (x k) e) (monO x es (k + 1))

/-- an integer polynomial evaluated at x (as evalOps in lang/ThetaL). -/
def evalO (x : Nat → T) : PolW → T
  | [] => S.zero
  | t :: l => S.add (S.mul (intO S t.2) (monO S x t.1 0)) (evalO x l)

theorem powO_congr {a b : T} (h : S.eqv a b) : ∀ e, S.eqv (powO S a e) (powO S b e)
  | 0 => S.refl _
  | e + 1 => S.mul_congr (powO_congr h e) h

theorem monO_agree (x y : Nat → T) : ∀ (m : MonW) (k : Nat), (∀ j, j < k + m.length → S.eqv (x j) (y j)) →
    S.eqv (monO S x m k) (monO S y m k)
  | [], _, _ => S.refl _
  | e :: es, k, h => S.mul_congr
      (powO_congr S (h k (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (Nat.succ_le_succ (Nat.le_add_right k es.length)))) e)
      (monO_agree x y es (k + 1) (fun j hj => h j (by
        show j < k + (es.length + 1)
        exact Nat.lt_of_lt_of_le hj (Nat.le_of_eq (by lib_nat)))))

/-- **Evaluations at equivalent points agree below the support bound.** -/
theorem evalO_suppP (x y : Nat → T) (B : Nat) (hxy : ∀ j, j < B → S.eqv (x j) (y j)) : ∀ f : PolW, SuppP B f →
    S.eqv (evalO S x f) (evalO S y f)
  | [], _ => S.refl _
  | t :: l, h => S.add_congr (S.mul_congr (S.refl _)
      (monO_agree S x y t.1 0 (fun j hj => hxy j (Nat.lt_of_lt_of_le hj (by rw [Nat.zero_add]; exact h.1)))))
      (evalO_suppP x y B hxy l h.2)

variable {R : Type} {K : CRing R} (φ : SHm K S)

theorem hm_natO : ∀ n, S.eqv (φ.f (natK K n)) (natO S n)
  | 0 => φ.zero
  | n + 1 => S.trans (φ.add _ _) (S.add_congr (hm_natO n) φ.one)

theorem hm_intO : ∀ c, S.eqv (φ.f (intK K c)) (intO S c)
  | Int.ofNat n => hm_natO S φ n
  | Int.negSucc n => S.trans (shm_neg S φ _) (S.neg_congr (hm_natO S φ (n + 1)))

theorem hm_powO (a : R) : ∀ e, S.eqv (φ.f (powK K a e)) (powO S (φ.f a) e)
  | 0 => φ.one
  | e + 1 => S.trans (φ.mul _ _) (S.mul_congr (hm_powO a e) (S.refl _))

theorem hm_monO (x : Nat → R) : ∀ (m : MonW) k, S.eqv (φ.f (monK K x m k)) (monO S (fun j => φ.f (x j)) m k)
  | [], _ => φ.one
  | e :: es, k => S.trans (φ.mul _ _) (S.mul_congr (hm_powO S φ _ e) (hm_monO x es (k + 1)))

/-- **An SRing homomorphism commutes with evaluation.** -/
theorem hm_evalO (x : Nat → R) : ∀ f : PolW, S.eqv (φ.f (evalW K x f)) (evalO S (fun j => φ.f (x j)) f)
  | [] => φ.zero
  | _ :: l => S.trans (φ.add _ _) (S.add_congr (S.trans (φ.mul _ _) (S.mul_congr (hm_intO S φ _) (hm_monO S φ x _ _)))
      (hm_evalO x l))

end Ev

theorem inter_agree_s {R T : Type} (S : SRing T) (g : R → T) (a b : Nat → R) (a' b' : Nat → T) (n : Nat)
    (ha : ∀ i, i < n + 1 → S.eqv (g (a i)) (a' i)) (hb : ∀ i, i < n + 1 → S.eqv (g (b i)) (b' i)) :
    ∀ j, j < 2 * (n + 1) → S.eqv (g (inter a b j)) (inter a' b' j) := fun j hj => by
  show S.eqv (g (if j % 2 == 0 then a (j / 2) else b (j / 2))) (if j % 2 == 0 then a' (j / 2) else b' (j / 2))
  cases (j % 2 == 0) with
  | true => exact ha _ (half_lt j n hj)
  | false => exact hb _ (half_lt j n hj)

variable {k : Nat} (hp : Prime1 (k + 1)) {T : Type} (S : SRing T)

/-- the polynomial Witt sum, product and negative over S. -/
def wAddO (p : Nat) (a b : Nat → T) : Nat → T := fun n => evalO S (inter a b) (wittAddW p n)
def wMulO (p : Nat) (a b : Nat → T) : Nat → T := fun n => evalO S (inter a b) (wittMulW p n)
def wNegO (p : Nat) (a : Nat → T) : Nat → T := fun n => evalO S (inter a a) (wittNegW p n)

/-- **Polynomial Witt sum ≈ wadd_s.** -/
theorem wAddO_eq (a b : Nat → T) (n : Nat) : S.eqv (wAddO S (k + 2) a b n) (wadd_s hp S a b n) := by
  let B := tw hp (3 * (n + 1))
  let V := VV hp n
  let E : Ex := .add (.v .x) (.v .y)
  let φ := evTS S hp (asg (pr a b)) (3 * (n + 1))
  let q : Nat → B.T := fun i => evalW B.K (inter (V .x) (V .y)) (nthW (wittList (k + 2) (numAdd (k + 2)) n) i)
  have hg : ∀ m, m < n + 1 → ghost B.K k q m = Ph B.K k E V m := fun m hm =>
    ((rec_ghost B.K k (numAdd (k + 2)) (inter (V .x) (V .y)) n (exact_add hp n) m (Nat.le_of_lt_succ hm)).symm).trans
      (eval_numAdd B.K k (V .x) (V .y) m)
  have hq : q n = wc B.F (Ph B.K k E V) n := wc_uniq B.F hp _ (adm_vv hp n E) q n hg n (Nat.lt_succ_self n)
  show S.eqv (evalO S (inter a b) (wittAddW (k + 2) n)) (φ.f (wc B.F (Ph B.K k E V) n))
  rw [← hq]
  show S.eqv _ (φ.f (evalW B.K (inter (V .x) (V .y)) (wittAddW (k + 2) n)))
  refine S.symm (S.trans (hm_evalO S φ _ _) (evalO_suppP S _ _ (2 * (n + 1)) ?_ _ (supp_wittAddW _ n)))
  exact inter_agree_s S φ.f (V .x) (V .y) a b n (fun i hi => ev_vv_s hp S (pr a b) n .x i hi)
    (fun i hi => ev_vv_s hp S (pr a b) n .y i hi)

/-- **Polynomial Witt product ≈ wmul_s.** -/
theorem wMulO_eq (a b : Nat → T) (n : Nat) : S.eqv (wMulO S (k + 2) a b n) (wmul_s hp S a b n) := by
  let B := tw hp (3 * (n + 1))
  let V := VV hp n
  let E : Ex := .mul (.v .x) (.v .y)
  let φ := evTS S hp (asg (pr a b)) (3 * (n + 1))
  let q : Nat → B.T := fun i => evalW B.K (inter (V .x) (V .y)) (nthW (wittList (k + 2) (numMul (k + 2)) n) i)
  have hg : ∀ m, m < n + 1 → ghost B.K k q m = Ph B.K k E V m := fun m hm =>
    ((rec_ghost B.K k (numMul (k + 2)) (inter (V .x) (V .y)) n (exact_mul hp n) m (Nat.le_of_lt_succ hm)).symm).trans
      (eval_numMul B.K k (V .x) (V .y) m)
  have hq : q n = wc B.F (Ph B.K k E V) n := wc_uniq B.F hp _ (adm_vv hp n E) q n hg n (Nat.lt_succ_self n)
  show S.eqv (evalO S (inter a b) (wittMulW (k + 2) n)) (φ.f (wc B.F (Ph B.K k E V) n))
  rw [← hq]
  show S.eqv _ (φ.f (evalW B.K (inter (V .x) (V .y)) (wittMulW (k + 2) n)))
  refine S.symm (S.trans (hm_evalO S φ _ _) (evalO_suppP S _ _ (2 * (n + 1)) ?_ _ (supp_wittMulW _ n)))
  exact inter_agree_s S φ.f (V .x) (V .y) a b n (fun i hi => ev_vv_s hp S (pr a b) n .x i hi)
    (fun i hi => ev_vv_s hp S (pr a b) n .y i hi)

/-- **Polynomial Witt negative ≈ wneg_s.** -/
theorem wNegO_eq (a : Nat → T) (n : Nat) : S.eqv (wNegO S (k + 2) a n) (wneg_s hp S a n) := by
  let B := tw hp (3 * (n + 1))
  let V := VV hp n
  let E : Ex := .neg (.v .x)
  let φ := evTS S hp (asg (pr a a)) (3 * (n + 1))
  let q : Nat → B.T := fun i => evalW B.K (inter (V .x) (V .x)) (nthW (wittList (k + 2) (numNeg (k + 2)) n) i)
  have hg : ∀ m, m < n + 1 → ghost B.K k q m = Ph B.K k E V m := fun m hm =>
    ((rec_ghost B.K k (numNeg (k + 2)) (inter (V .x) (V .x)) n (exact_neg hp n) m (Nat.le_of_lt_succ hm)).symm).trans
      (eval_numNeg B.K k (V .x) m)
  have hq : q n = wc B.F (Ph B.K k E V) n := wc_uniq B.F hp _ (adm_vv hp n E) q n hg n (Nat.lt_succ_self n)
  show S.eqv (evalO S (inter a a) (wittNegW (k + 2) n)) (φ.f (wc B.F (Ph B.K k E V) n))
  rw [← hq]
  show S.eqv _ (φ.f (evalW B.K (inter (V .x) (V .x)) (wittNegW (k + 2) n)))
  refine S.symm (S.trans (hm_evalO S φ _ _) (evalO_suppP S _ _ (2 * (n + 1)) ?_ _ (supp_wittNegW _ n)))
  exact inter_agree_s S φ.f (V .x) (V .x) a a n (fun i hi => ev_vv_s hp S (pr a a) n .x i hi)
    (fun i hi => ev_vv_s hp S (pr a a) n .x i hi)

end LibPolWSR

#print axioms LibPolWSR.natO
#print axioms LibPolWSR.intO
#print axioms LibPolWSR.powO
#print axioms LibPolWSR.monO
#print axioms LibPolWSR.evalO
#print axioms LibPolWSR.powO_congr
#print axioms LibPolWSR.monO_agree
#print axioms LibPolWSR.evalO_suppP
#print axioms LibPolWSR.hm_natO
#print axioms LibPolWSR.hm_intO
#print axioms LibPolWSR.hm_powO
#print axioms LibPolWSR.hm_monO
#print axioms LibPolWSR.hm_evalO
#print axioms LibPolWSR.inter_agree_s
#print axioms LibPolWSR.wAddO
#print axioms LibPolWSR.wMulO
#print axioms LibPolWSR.wNegO
#print axioms LibPolWSR.wAddO_eq
#print axioms LibPolWSR.wMulO_eq
#print axioms LibPolWSR.wNegO_eq
