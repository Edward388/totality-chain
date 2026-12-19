/-
  lib/PolWLen.lean — T46 shared library: support bounds for window 1's normalised integer polynomial lists, for all n
  (ninth step of the open step L-WITTPOLY; lib/PolWAdd, lib/PolWProd). The support test of PolWAdd/PolWProd is
  removed: S_n and P_n use only the variables below 2(n + 1), proved for every n, so only the exactness test remains.
    SuppP B f                                     every monomial of f has at most B exponents (a Prop)
    supp_insertT, supp_normW, supp_addW, supp_mulW, supp_scW, supp_powW, supp_divW, supp_varW
    supp_ghostW, supp_wittList                    the ghost polynomial and every entry of the recursion list
    eval_suppP                                    evaluations agree below the bound
    wAdd_eq2, wMul_eq2                            polynomial Witt sum and product = wadd, wmul (only the exactness test)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PolWProd

namespace LibPolWLen
open DetChain LibRing LibSum LibZp LibRingHm LibFrobRing LibGhostInt LibFrobTower LibWittFun LibWittAny LibWittExist
  LibPolWEval LibPolWMul LibPolWGhost LibPolWDiv LibPolWRec LibPolWSupp LibPolWAdd LibPolWProd

/-- every monomial has at most B exponents. -/
def SuppP (B : Nat) : PolW → Prop
  | [] => True
  | t :: l => t.1.length ≤ B ∧ SuppP B l

/-! ## Lengths -/

theorem len_revAux {A : Type} : ∀ (l acc : List A), (List.reverseAux l acc).length = l.length + acc.length
  | [], acc => (Nat.zero_add _).symm
  | a :: l, acc => by
    show (List.reverseAux l (a :: acc)).length = l.length + 1 + acc.length
    rw [len_revAux l (a :: acc)]
    show l.length + (acc.length + 1) = _
    lib_nat

theorem len_drop (P : Nat → Bool) : ∀ l : List Nat, (List.dropWhile P l).length ≤ l.length
  | [] => Nat.le_refl 0
  | a :: l => by
    cases h : P a with
    | true =>
      have e : List.dropWhile P (a :: l) = List.dropWhile P l := by
        show (match P a with | true => List.dropWhile P l | false => a :: l) = _; rw [h]
      rw [e]; exact Nat.le_succ_of_le (len_drop P l)
    | false =>
      have e : List.dropWhile P (a :: l) = a :: l := by
        show (match P a with | true => List.dropWhile P l | false => a :: l) = _; rw [h]
      rw [e]; exact Nat.le_refl _

theorem len_trimM (m : MonW) : (trimM m).length ≤ m.length := by
  show (List.reverseAux (List.dropWhile (fun a => a == 0) (List.reverseAux m [])) []).length ≤ m.length
  rw [len_revAux]
  have h := len_drop (fun a => a == 0) (List.reverseAux m [])
  rw [len_revAux] at h
  exact h

theorem len_addM : ∀ (s t : MonW) (B : Nat), s.length ≤ B → t.length ≤ B → (addM s t).length ≤ B
  | [], _, _, _, ht => ht
  | _ :: _, [], _, hs, _ => hs
  | _ :: _, _ :: _, 0, hs, _ => absurd hs (Nat.not_succ_le_zero _)
  | _ :: s, _ :: t, B + 1, hs, ht =>
    Nat.succ_le_succ (len_addM s t B (Nat.le_of_succ_le_succ hs) (Nat.le_of_succ_le_succ ht))

theorem len_app_one' {A : Type} (a : A) : ∀ l : List A, (l ++ [a]).length = l.length + 1
  | [] => rfl
  | _ :: l => congrArg Nat.succ (len_app_one' a l)

theorem len_rep_one (k : Nat) : (List.replicate k 0 ++ [1]).length = k + 1 := by
  rw [len_app_one']
  exact congrArg Nat.succ (rep_len k)
where
  rep_len : ∀ k, (List.replicate k 0).length = k
    | 0 => rfl
    | k + 1 => congrArg Nat.succ (rep_len k)

/-! ## Support of the operations -/

theorem supp_app (B : Nat) : ∀ p q : PolW, SuppP B p → SuppP B q → SuppP B (p ++ q)
  | [], _, _, hq => hq
  | _ :: p, q, hp, hq => ⟨hp.1, supp_app B p q hp.2 hq⟩

theorem supp_insertT (B : Nat) (t : MonW × Int) (ht : t.1.length ≤ B) : ∀ p : PolW, SuppP B p → SuppP B (insertT t p)
  | [], _ => by
    show SuppP B (if isZeroI t.2 = true then [] else [t])
    cases isZeroI t.2 with
    | true => exact trivial
    | false => exact ⟨ht, trivial⟩
  | s :: rest, hp => by
    show SuppP B (if monEq s.1 t.1 = true then (if isZeroI (s.2 + t.2) = true then rest else (s.1, s.2 + t.2) :: rest)
      else s :: insertT t rest)
    cases monEq s.1 t.1 with
    | true =>
      show SuppP B (if isZeroI (s.2 + t.2) = true then rest else (s.1, s.2 + t.2) :: rest)
      cases isZeroI (s.2 + t.2) with
      | true => exact hp.2
      | false => exact ⟨hp.1, hp.2⟩
    | false => exact ⟨hp.1, supp_insertT B t ht rest hp.2⟩

theorem supp_foldl (B : Nat) : ∀ (p acc : PolW), SuppP B p → SuppP B acc →
    SuppP B (p.foldl (fun acc t => insertT (trimM t.1, t.2) acc) acc)
  | [], _, _, ha => ha
  | t :: p, acc, hp, ha =>
    supp_foldl B p _ hp.2 (supp_insertT B _ (Nat.le_trans (len_trimM t.1) hp.1) acc ha)

theorem supp_normW (B : Nat) (p : PolW) (hp : SuppP B p) : SuppP B (normW p) := supp_foldl B p [] hp trivial

theorem supp_addW (B : Nat) (p q : PolW) (hp : SuppP B p) (hq : SuppP B q) : SuppP B (addW p q) :=
  supp_normW B _ (supp_app B p q hp hq)

theorem supp_map_mul (B : Nat) (s : MonW × Int) (hs : s.1.length ≤ B) : ∀ q : PolW, SuppP B q →
    SuppP B (q.map (fun t => (addM s.1 t.1, s.2 * t.2)))
  | [], _ => trivial
  | t :: q, hq => ⟨len_addM s.1 t.1 B hs hq.1, supp_map_mul B s hs q hq.2⟩

theorem supp_flat (B : Nat) (q : PolW) (hq : SuppP B q) : ∀ p : PolW, SuppP B p →
    SuppP B (p.flatMap (fun s => q.map (fun t => (addM s.1 t.1, s.2 * t.2))))
  | [], _ => trivial
  | s :: p, hp => supp_app B _ _ (supp_map_mul B s hp.1 q hq) (supp_flat B q hq p hp.2)

theorem supp_mulW (B : Nat) (p q : PolW) (hp : SuppP B p) (hq : SuppP B q) : SuppP B (mulW p q) :=
  supp_normW B _ (supp_flat B q hq p hp)

theorem supp_map_sc (B : Nat) (c : Int) : ∀ p : PolW, SuppP B p → SuppP B (p.map (fun t => (t.1, c * t.2)))
  | [], _ => trivial
  | _ :: p, hp => ⟨hp.1, supp_map_sc B c p hp.2⟩

theorem supp_scW (B : Nat) (c : Int) (p : PolW) (hp : SuppP B p) : SuppP B (scW c p) :=
  supp_normW B _ (supp_map_sc B c p hp)

theorem supp_powW (B : Nat) (p : PolW) (hp : SuppP B p) : ∀ e, SuppP B (powW p e)
  | 0 => ⟨Nat.zero_le B, trivial⟩
  | e + 1 => supp_mulW B _ _ (supp_powW B p hp e) hp

theorem supp_divW (B : Nat) (m : Int) : ∀ p : PolW, SuppP B p → SuppP B (divW m p)
  | [], _ => trivial
  | _ :: p, hp => ⟨hp.1, supp_divW B m p hp.2⟩

theorem supp_varW (B k : Nat) (h : k < B) : SuppP B (varW k) := ⟨by rw [len_rep_one]; exact h, trivial⟩

/-! ## Folds over 0, …, m − 1 -/

theorem foldl_app_one {A B : Type} (f : A → B → A) (x : B) : ∀ (l : List B) (a : A), (l ++ [x]).foldl f a = f (l.foldl f a) x
  | [], _ => rfl
  | y :: l, a => foldl_app_one f x l (f a y)

theorem supp_foldl_add (B : Nat) (g : Nat → PolW) (init : PolW) (hi : SuppP B init) :
    ∀ m, (∀ i, i < m → SuppP B (g i)) → SuppP B ((List.range m).foldl (fun acc i => addW acc (g i)) init)
  | 0, _ => hi
  | m + 1, h => by
    rw [range_rng]
    show SuppP B ((rng m ++ [m]).foldl _ init)
    rw [foldl_app_one, ← range_rng]
    exact supp_addW B _ _ (supp_foldl_add B g init hi m (fun i hi' => h i (Nat.lt_succ_of_lt hi'))) (h m (Nat.lt_succ_self m))

theorem supp_ghostW (B p m : Nat) (V : Nat → PolW) (hV : ∀ i, i < m + 1 → SuppP B (V i)) : SuppP B (ghostW p m V) :=
  supp_foldl_add B _ [] trivial (m + 1) (fun i hi => supp_scW B _ _ (supp_powW B _ (hV i hi) _))

theorem supp_nthW_app (B : Nat) (a : PolW) (ha : SuppP B a) : ∀ S : List PolW, (∀ i, SuppP B (nthW S i)) →
    ∀ i, SuppP B (nthW (S ++ [a]) i)
  | [], _, 0 => ha
  | [], _, _ + 1 => trivial
  | _ :: _, hS, 0 => hS 0
  | _ :: S, hS, i + 1 => supp_nthW_app B a ha S (fun j => hS (j + 1)) i

/-- **Every entry of the recursion list has support below B.** -/
theorem supp_wittList (B p : Nat) (num : Nat → PolW) : ∀ n, (∀ m, m < n + 1 → SuppP B (num m)) →
    ∀ i, SuppP B (nthW (wittList p num n) i)
  | 0, h, 0 => h 0 (Nat.succ_pos 0)
  | 0, _, _ + 1 => trivial
  | n + 1, h, i => by
    have hS := supp_wittList B p num n (fun m hm => h m (Nat.lt_succ_of_lt hm))
    exact supp_nthW_app B _ (supp_divW B _ _ (supp_foldl_add B _ _ (h (n + 1) (Nat.lt_succ_self _)) (n + 1)
      (fun i _ => supp_scW B _ _ (supp_powW B _ (hS i) _)))) _ hS i

/-! ## Evaluation -/

theorem eval_suppP {R : Type} (K : CRing R) (x y : Nat → R) (B : Nat) (hxy : ∀ j, j < B → x j = y j) :
    ∀ f : PolW, SuppP B f → evalW K x f = evalW K y f
  | [], _ => rfl
  | t :: l, h => by
    show K.add (K.mul (intK K t.2) (monK K x t.1 0)) (evalW K x l) = K.add (K.mul (intK K t.2) (monK K y t.1 0)) (evalW K y l)
    rw [monK_agree K x y t.1 0 (fun j hj => hxy j (Nat.lt_of_lt_of_le hj (by rw [Nat.zero_add]; exact h.1))),
      eval_suppP K x y B hxy l h.2]

theorem two_lt (i n : Nat) (h : i < n + 1) : 2 * i < 2 * (n + 1) :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (Nat.lt_succ_self (2 * i)) : 2 * i < 2 * (i + 1)) (Nat.mul_le_mul_left 2 h)

theorem two_lt' (i n : Nat) (h : i < n + 1) : 2 * i + 1 < 2 * (n + 1) :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_self (2 * i + 1)) (Nat.mul_le_mul_left 2 h)

theorem supp_wittAddW (p n : Nat) : SuppP (2 * (n + 1)) (wittAddW p n) :=
  supp_wittList _ p _ n (fun m hm => supp_addW _ _ _
    (supp_ghostW _ p m _ (fun i hi => supp_varW _ _ (two_lt i n (Nat.lt_of_lt_of_le hi hm))))
    (supp_ghostW _ p m _ (fun i hi => supp_varW _ _ (two_lt' i n (Nat.lt_of_lt_of_le hi hm))))) n

theorem supp_wittMulW (p n : Nat) : SuppP (2 * (n + 1)) (wittMulW p n) :=
  supp_wittList _ p _ n (fun m hm => supp_mulW _ _ _
    (supp_ghostW _ p m _ (fun i hi => supp_varW _ _ (two_lt i n (Nat.lt_of_lt_of_le hi hm))))
    (supp_ghostW _ p m _ (fun i hi => supp_varW _ _ (two_lt' i n (Nat.lt_of_lt_of_le hi hm))))) n

/-! ## Sum and product with only the exactness test -/

variable {k : Nat} (hp : Prime1 (k + 1))

/-- **Polynomial Witt sum = wadd, assuming only exact division.** -/
theorem wAdd_eq2 {S : Type} (L : CRing S) (a b : Nat → S) (n : Nat)
    (hok : ∀ j, j < n → divOK (Int.ofNat ((k + 2) ^ (j + 1))) (numRest (k + 2) (numAdd (k + 2)) j) = true) :
    wAddW L (k + 2) a b n = wadd hp L a b n := by
  let B := tw hp (3 * (n + 1))
  let V := VV hp n
  let E : Ex := .add (.v .x) (.v .y)
  let φ := evT hp L (asg (pr a b)) (3 * (n + 1))
  let q : Nat → B.T := fun i => evalW B.K (inter (V .x) (V .y)) (nthW (wittList (k + 2) (numAdd (k + 2)) n) i)
  have hg : ∀ m, m < n + 1 → ghost B.K k q m = Ph B.K k E V m := fun m hm =>
    ((rec_ghost B.K k (numAdd (k + 2)) (inter (V .x) (V .y)) n hok m (Nat.le_of_lt_succ hm)).symm).trans
      (eval_numAdd B.K k (V .x) (V .y) m)
  have hq : q n = wc B.F (Ph B.K k E V) n := wc_uniq B.F hp _ (adm_vv hp n E) q n hg n (Nat.lt_succ_self n)
  show evalW L (inter a b) (wittAddW (k + 2) n) = φ.f (wc B.F (Ph B.K k E V) n)
  rw [← hq]
  show _ = φ.f (evalW B.K (inter (V .x) (V .y)) (wittAddW (k + 2) n))
  rw [hm_evalW B.K φ]
  exact (eval_suppP L _ _ (2 * (n + 1))
    (inter_agree φ.f (V .x) (V .y) a b n (fun i hi => ev_vv hp L (pr a b) n .x i hi) (fun i hi => ev_vv hp L (pr a b) n .y i hi))
    _ (supp_wittAddW _ n)).symm

/-- **Polynomial Witt product = wmul, assuming only exact division.** -/
theorem wMul_eq2 {S : Type} (L : CRing S) (a b : Nat → S) (n : Nat)
    (hok : ∀ j, j < n → divOK (Int.ofNat ((k + 2) ^ (j + 1))) (numRest (k + 2) (numMul (k + 2)) j) = true) :
    wMulW L (k + 2) a b n = wmul hp L a b n := by
  let B := tw hp (3 * (n + 1))
  let V := VV hp n
  let E : Ex := .mul (.v .x) (.v .y)
  let φ := evT hp L (asg (pr a b)) (3 * (n + 1))
  let q : Nat → B.T := fun i => evalW B.K (inter (V .x) (V .y)) (nthW (wittList (k + 2) (numMul (k + 2)) n) i)
  have hg : ∀ m, m < n + 1 → ghost B.K k q m = Ph B.K k E V m := fun m hm =>
    ((rec_ghost B.K k (numMul (k + 2)) (inter (V .x) (V .y)) n hok m (Nat.le_of_lt_succ hm)).symm).trans
      (eval_numMul B.K k (V .x) (V .y) m)
  have hq : q n = wc B.F (Ph B.K k E V) n := wc_uniq B.F hp _ (adm_vv hp n E) q n hg n (Nat.lt_succ_self n)
  show evalW L (inter a b) (wittMulW (k + 2) n) = φ.f (wc B.F (Ph B.K k E V) n)
  rw [← hq]
  show _ = φ.f (evalW B.K (inter (V .x) (V .y)) (wittMulW (k + 2) n))
  rw [hm_evalW B.K φ]
  exact (eval_suppP L _ _ (2 * (n + 1))
    (inter_agree φ.f (V .x) (V .y) a b n (fun i hi => ev_vv hp L (pr a b) n .x i hi) (fun i hi => ev_vv hp L (pr a b) n .y i hi))
    _ (supp_wittMulW _ n)).symm

end LibPolWLen

#print axioms LibPolWLen.SuppP
#print axioms LibPolWLen.len_revAux
#print axioms LibPolWLen.len_drop
#print axioms LibPolWLen.len_trimM
#print axioms LibPolWLen.len_addM
#print axioms LibPolWLen.len_app_one'
#print axioms LibPolWLen.len_rep_one
#print axioms LibPolWLen.supp_app
#print axioms LibPolWLen.supp_insertT
#print axioms LibPolWLen.supp_foldl
#print axioms LibPolWLen.supp_normW
#print axioms LibPolWLen.supp_addW
#print axioms LibPolWLen.supp_map_mul
#print axioms LibPolWLen.supp_flat
#print axioms LibPolWLen.supp_mulW
#print axioms LibPolWLen.supp_map_sc
#print axioms LibPolWLen.supp_scW
#print axioms LibPolWLen.supp_powW
#print axioms LibPolWLen.supp_divW
#print axioms LibPolWLen.supp_varW
#print axioms LibPolWLen.foldl_app_one
#print axioms LibPolWLen.supp_foldl_add
#print axioms LibPolWLen.supp_ghostW
#print axioms LibPolWLen.supp_nthW_app
#print axioms LibPolWLen.supp_wittList
#print axioms LibPolWLen.eval_suppP
#print axioms LibPolWLen.two_lt
#print axioms LibPolWLen.two_lt'
#print axioms LibPolWLen.supp_wittAddW
#print axioms LibPolWLen.supp_wittMulW
#print axioms LibPolWLen.wAdd_eq2
#print axioms LibPolWLen.wMul_eq2
