/-
  lib/acc/AccConcatAgr.lean — T46 shared library, P vs NP cell 4 (A3-EW), np_block attack (alpha1): the common
  positions of two sets of the binary concatenated design (AccConcatPos). A common position of setC p' with setC p is
  a pair (x, w) where the two Hadamard bits agree, so
      2·|agrD (setC p) (setC p')| ≤ 2^t·((n+1) + #{x : p(x) = p'(x)})
  (equal outer symbols: all 2^t masks; different: exactly half, AccHadAgree). With the F_p design bound this gives
  |agrD| + 1 ≤ 2^(t−1)·(k m + 1 + kk) for different coefficient lists (concat_agr).
    memB, agr_len_eq, sumS_app', sumS_bindN, sumS_mpN, sum_le, ntN_mem      bookkeeping
    mem_bit, agr_le_had                                                     common position ⇒ equal bits
    eqB, sum_eqB, had_x                                                     one outer point
    concat_agr2, concat_agr                                                 the bound
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccConcatPos

namespace LibAccConcatAgr
open LibMod LibAccSmallBias LibAccEwSplit LibAccEwHit LibAccEwProb LibAccEwParity LibAccPrgLink LibAccNWGen LibAccNWSeed
open LibAccNWPolys LibAccNWDesSeed LibAccHadAgree LibAccConcatPos LibZp LibFFInst

def memB (s : Nat) (S : List Nat) : Bool :=
  match idxOf s S with
  | some _ => true
  | none => false

theorem agr_len_eq (S : List Nat) : ∀ S' : List Nat, (agrD S S').length = sumS (fun s => bv (memB s S)) S'
  | [] => rfl
  | s :: S' => by
    show _ = bv (memB s S) + sumS (fun s => bv (memB s S)) S'
    cases hi : idxOf s S with
    | some x =>
      rw [agr_some S S' s x hi]
      show (agrD S S').length + 1 = bv (match idxOf s S with | some _ => true | none => false) + _
      rw [hi, agr_len_eq S S']
      exact Nat.add_comm _ _
    | none =>
      rw [agr_none S S' s hi]
      show _ = bv (match idxOf s S with | some _ => true | none => false) + _
      rw [hi, agr_len_eq S S']
      exact (Nat.zero_add _).symm

theorem sumS_app' {A : Type} (g : A → Nat) : ∀ (L L' : List A), sumS g (L ++ L') = sumS g L + sumS g L'
  | [], L' => (Nat.zero_add _).symm
  | a :: L, L' => by
    show g a + sumS g (L ++ L') = (g a + sumS g L) + sumS g L'
    rw [sumS_app' g L L', Nat.add_assoc]

theorem sumS_bindN {A B : Type} (g : B → Nat) (h : A → List B) : ∀ L : List A,
    sumS g (bindN h L) = sumS (fun a => sumS g (h a)) L
  | [] => rfl
  | a :: L => by
    show sumS g (h a ++ bindN h L) = sumS g (h a) + sumS (fun a => sumS g (h a)) L
    rw [sumS_app', sumS_bindN g h L]

theorem sumS_mpN {A B : Type} (g : B → Nat) (h : A → B) : ∀ L : List A, sumS g (mpN h L) = sumS (fun a => g (h a)) L
  | [] => rfl
  | a :: L => congrArg (g (h a) + ·) (sumS_mpN g h L)

theorem sum_le {A : Type} (g h : A → Nat) : ∀ L : List A, (∀ a, a ∈ L → g a ≤ h a) → sumS g L ≤ sumS h L
  | [], _ => Nat.le_refl 0
  | a :: L, hh => Nat.add_le_add (hh a (List.Mem.head _)) (sum_le g h L (fun b hb => hh b (List.Mem.tail _ hb)))

theorem ntN_mem : ∀ (S : List Nat) (k : Nat), k < S.length → ntN S k ∈ S
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => List.Mem.head _
  | _ :: S, k + 1, h => List.Mem.tail _ (ntN_mem S k (Nat.lt_of_succ_lt_succ h))

variable (n t : Nat)

/-- a common position has equal bits. -/
theorem mem_bit (p : List Nat) (x : Nat) (w : List Bool) (b : Bool) (hw : w.length = t)
    (h : memB (posC t x w b) (setC n t p) = true) : bitC n t p x w = b := by
  unfold memB at h
  cases hi : idxOf (posC t x w b) (setC n t p) with
  | none => rw [hi] at h; exact Bool.noConfusion h
  | some k =>
    have hs := idx_spec _ _ k hi
    have hm : posC t x w b ∈ setC n t p := hs.2 ▸ ntN_mem _ k hs.1
    match mem_setC n t p _ hm with
    | ⟨x2, w2, _, hw2, e⟩ =>
      have hi2 := posC_inj t x x2 w w2 b _ hw (mem_len_cube t _ (LibAccEwAvg.all_cube t) w2 hw2) e
      rw [hi2.1, hi2.2.1]
      exact hi2.2.2.symm

theorem agr_le_had (p p' : List Nat) :
    (agrD (setC n t p) (setC n t p')).length ≤
      sumS (fun x => cntT (fun w => !xor (bitC n t p x w) (bitC n t p' x w)) (cube t)) (rng (n + 1)) := by
  rw [agr_len_eq]
  unfold setC
  rw [sumS_bindN]
  refine sum_le _ _ _ (fun x _ => ?_)
  rw [sumS_mpN, cnt_bridge]
  refine sum_le _ _ _ (fun w hw => ?_)
  cases hm : memB (posC t x w (bitC n t p' x w)) (bindN (fun x => mpN (fun w => posC t x w (bitC n t p x w)) (cube t)) (rng (n + 1))) with
  | false => exact Nat.zero_le _
  | true =>
    have e := mem_bit n t p x w _ (mem_len_cube t _ (LibAccEwAvg.all_cube t) w hw) hm
    show 1 ≤ bv (!xor (bitC n t p x w) (bitC n t p' x w))
    rw [e]; cases bitC n t p' x w <;> exact Nat.le_refl 1

def eqB (a b : Nat) : Bool :=
  match Nat.decEq a b with
  | isTrue _ => true
  | isFalse _ => false

theorem eqB_t (a b : Nat) (h : a = b) : eqB a b = true := by
  unfold eqB
  cases Nat.decEq a b with
  | isTrue _ => rfl
  | isFalse ne => exact absurd h ne

theorem eqB_f (a b : Nat) (h : ¬ a = b) : eqB a b = false := by
  unfold eqB
  cases Nat.decEq a b with
  | isTrue e => exact absurd e h
  | isFalse _ => rfl

theorem sum_eqB (p p' : List Nat) : ∀ L : List Nat,
    sumS (fun x => bv (eqB (evq (n + 1) p' x) (evq (n + 1) p x))) L = (agrQ n p p' L).length
  | [] => rfl
  | x :: L => by
    have ih := sum_eqB p p' L
    show bv (eqB (evq (n + 1) p' x) (evq (n + 1) p x)) + sumS (fun x => bv (eqB (evq (n + 1) p' x) (evq (n + 1) p x))) L =
      (match Nat.decEq (evq (n + 1) p' x) (evq (n + 1) p x) with
      | isTrue _ => x :: agrQ n p p' L
      | isFalse _ => agrQ n p p' L).length
    cases hd : Nat.decEq (evq (n + 1) p' x) (evq (n + 1) p x) with
    | isTrue e =>
      rw [eqB_t _ _ e, ih]
      exact Nat.add_comm _ _
    | isFalse ne =>
      rw [eqB_f _ _ ne, ih]
      exact Nat.zero_add _

/-- one outer point: 2·#agreeing masks ≤ 2^t·(1 + [p(x) = p'(x)]). -/
theorem had_x (hT : n + 1 ≤ 2 ^ t) (p p' : List Nat) (x : Nat) :
    2 * cntT (fun w => !xor (bitC n t p x w) (bitC n t p' x w)) (cube t) ≤
      2 ^ t * (1 + bv (eqB (evq (n + 1) p' x) (evq (n + 1) p x))) := by
  cases hd : Nat.decEq (evq (n + 1) p' x) (evq (n + 1) p x) with
  | isTrue e =>
    rw [eqB_t _ _ e]
    show 2 * cntT (fun w => !xor (dotB w (binT t (evq (n + 1) p x))) (dotB w (binT t (evq (n + 1) p' x)))) (cube t) ≤ 2 ^ t * (1 + 1)
    rw [e, had_agree_eq]
    exact Nat.le_of_eq (Nat.mul_comm _ _)
  | isFalse ne =>
    rw [eqB_f _ _ ne]
    show 2 * cntT (fun w => !xor (dotB w (binT t (evq (n + 1) p x))) (dotB w (binT t (evq (n + 1) p' x)))) (cube t) ≤ 2 ^ t * (1 + 0)
    have hl : (binT t (evq (n + 1) p x)).length = (binT t (evq (n + 1) p' x)).length := (len_binT t _).trans (len_binT t _).symm
    have hne : binT t (evq (n + 1) p x) ≠ binT t (evq (n + 1) p' x) := fun e =>
      ne (binT_inj t _ _ (Nat.lt_of_lt_of_le (evq_lt n p' x) hT) (Nat.lt_of_lt_of_le (evq_lt n p x) hT) e.symm)
    have h := had_agree_ne _ _ hl hne
    rw [len_binT] at h
    rw [h]
    exact Nat.le_of_eq (Nat.mul_one _).symm

theorem sum_mul_one {A : Type} (c : Nat) (e : A → Nat) : ∀ L : List A,
    sumS (fun x => c * (1 + e x)) L = c * (L.length + sumS e L)
  | [] => rfl
  | a :: L => by
    show c * (1 + e a) + sumS (fun x => c * (1 + e x)) L = c * ((L.length + 1) + (e a + sumS e L))
    rw [sum_mul_one c e L]
    generalize sumS e L = s; generalize L.length = l; generalize e a = u
    rw [← Nat.left_distrib]; exact congrArg (c * ·) (by lib_nat)

/-- **The common-position count of the concatenated design.** -/
theorem concat_agr2 (hT : n + 1 ≤ 2 ^ t) (p p' : List Nat) :
    2 * (agrD (setC n t p) (setC n t p')).length ≤ 2 ^ t * ((n + 1) + (agrQ n p p' (rng (n + 1))).length) := by
  refine Nat.le_trans (Nat.mul_le_mul_left 2 (agr_le_had n t p p')) ?_
  rw [← LibAccNWAdv.sum_mul_l]
  refine Nat.le_trans (sum_le _ _ _ (fun x _ => had_x n t hT p p' x)) ?_
  rw [sum_mul_one, sum_eqB, len_rng]
  exact Nat.le_refl _

theorem half_le (L c X : Nat) (h : 2 * L ≤ 2 * c * X) : L ≤ c * X := by
  cases Nat.decLe L (c * X) with
  | isTrue hl => exact hl
  | isFalse hn =>
    have h1 : c * X + 1 ≤ L := Nat.ge_of_not_lt (fun hlt => hn (Nat.le_of_lt_succ hlt))
    have h2 : 2 * (c * X + 1) ≤ 2 * L := Nat.mul_le_mul_left 2 h1
    have h3 : 2 * c * X < 2 * (c * X + 1) := by
      have e : 2 * (c * X + 1) = 2 * c * X + 2 := by lib_nat
      rw [e]; exact Nat.lt_add_of_pos_right (by decide)
    exact absurd (Nat.le_trans h2 h) (Nat.not_le_of_gt h3)

variable (m : Nat)

/-- **Different coefficient lists: the concatenated sets share at most 2^t·(p + kk) − 1 positions.** -/
theorem concat_agr (hp : Prime1 (LibEulerCrit.k m)) (kk : Nat) (hT : LibEulerCrit.k m + 1 ≤ 2 ^ (t + 1))
    (pi pj : List Nat) (hl : pi.length = kk) (hl' : pj.length = kk)
    (hc : ∀ c, c ∈ pi → c < LibEulerCrit.k m + 1) (hc' : ∀ c, c ∈ pj → c < LibEulerCrit.k m + 1) (hne : pj ≠ pi) :
    (agrD (setC (LibEulerCrit.k m) (t + 1) pi) (setC (LibEulerCrit.k m) (t + 1) pj)).length + 1 ≤
      2 ^ t * (LibEulerCrit.k m + 1 + kk) := by
  have hA := LibAccNWDesignQ.design_ne m hp kk pi pj hl hl' hc hc' hne
  have h2 := concat_agr2 (LibEulerCrit.k m) (t + 1) hT pi pj
  generalize (agrD (setC (LibEulerCrit.k m) (t + 1) pi) (setC (LibEulerCrit.k m) (t + 1) pj)).length = L at h2 ⊢
  generalize (agrQ (LibEulerCrit.k m) pi pj (rng (LibEulerCrit.k m + 1))).length = A at h2 hA
  have hc1 : 1 ≤ 2 ^ t := LibAccEwParam.one_le_pow 2 (by decide) t
  have h3 : L ≤ 2 ^ t * (LibEulerCrit.k m + 1 + A) :=
    half_le L (2 ^ t) _ (Nat.le_trans h2 (Nat.le_of_eq (by rw [Nat.pow_succ, Nat.mul_comm (2 ^ t) 2])))
  have h4 : 2 ^ t * (LibEulerCrit.k m + 1 + A) + 1 ≤ 2 ^ t * (LibEulerCrit.k m + 1 + A) + 2 ^ t := Nat.add_le_add_left hc1 _
  have h5 : 2 ^ t * (LibEulerCrit.k m + 1 + A) + 2 ^ t = 2 ^ t * (LibEulerCrit.k m + 1 + (A + 1)) := by
    generalize 2 ^ t = c; generalize LibEulerCrit.k m = K; lib_nat
  exact Nat.le_trans (Nat.add_le_add_right h3 1) (Nat.le_trans h4 (Nat.le_trans (Nat.le_of_eq h5)
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left hA _))))

end LibAccConcatAgr

#print axioms LibAccConcatAgr.agr_len_eq
#print axioms LibAccConcatAgr.sumS_app'
#print axioms LibAccConcatAgr.sumS_bindN
#print axioms LibAccConcatAgr.sumS_mpN
#print axioms LibAccConcatAgr.sum_le
#print axioms LibAccConcatAgr.ntN_mem
#print axioms LibAccConcatAgr.mem_bit
#print axioms LibAccConcatAgr.agr_le_had
#print axioms LibAccConcatAgr.eqB_t
#print axioms LibAccConcatAgr.eqB_f
#print axioms LibAccConcatAgr.sum_eqB
#print axioms LibAccConcatAgr.had_x
#print axioms LibAccConcatAgr.sum_mul_one
#print axioms LibAccConcatAgr.concat_agr2
#print axioms LibAccConcatAgr.half_le
#print axioms LibAccConcatAgr.concat_agr
