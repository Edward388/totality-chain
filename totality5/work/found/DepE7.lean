/-
  Line dependence logic ↔ ESO, part 7. found/DepE7 — ESO → dependence
  logic over domains with two distinct elements d0 ≠ d1: for a prenex
  matrix M with q occurrences of relation variables, the sentence
  φ₂ = prefix ∀z̄₀…∀z̄_{q−1} ∃a₀∃b₀…∃a_{q−1}∃b_{q−1}
        (⋀ =(z̄_o, a_o) ∧ =(z̄_o, b_o)) ∧ consistency ∧ (some z̄_o ≠ ī_o ∨ M[X ī_o ↦ a_o = b_o])
  holds exactly when some interpretation of the relation variables makes
  the prefix over M true (phi2_intro: a relation gives a_o = d0, b_o = d0
  or d1; phi2_elim: the values a_o = b_o at the blocks z̄_o define a
  relation, well defined by the dependence atoms and the consistency
  clause).

  Lean 4 core only, hand-written proofs, no axioms (classical point K).
-/
import found.DepE6

namespace Found

namespace DE

open CP

variable {D : Type} (d0 : D) (I : Nat → List D → Prop)

def beqN : Nat → Nat → Bool
  | 0, 0 => true
  | 0, _ + 1 => false
  | _ + 1, 0 => false
  | a + 1, b + 1 => beqN a b

theorem beqN_t : (a b : Nat) → beqN a b = true → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => congrArg (· + 1) (beqN_t a b h)

theorem beqN_self : (a : Nat) → beqN a a = true
  | 0 => rfl
  | a + 1 => beqN_self a

def maxN (a b : Nat) : Nat := cond (Nat.ble a b) b a

theorem le_maxN_l (a b : Nat) : a ≤ maxN a b := by
  unfold maxN
  cases e : Nat.ble a b with
  | true => exact Nat.le_of_ble_eq_true e
  | false => exact Nat.le_refl a

theorem le_maxN_r (a b : Nat) : b ≤ maxN a b := by
  unfold maxN
  cases e : Nat.ble a b with
  | true => exact Nat.le_refl b
  | false =>
    cases Nat.lt_or_ge a b with
    | inl hl => exact absurd (Nat.ble_eq_true_of_le (Nat.le_of_lt hl)) (by rw [e]; exact fun h => Bool.noConfusion h)
    | inr hg => exact hg

def amax : List (Nat × List Nat) → Nat
  | [] => 0
  | x :: l => maxN (len x.2) (amax l)

theorem amax_ge : (l : List (Nat × List Nat)) → (j : Nat) → j < len l → len (nthP l j).2 ≤ amax l
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | x :: _, 0, _ => le_maxN_l (len x.2) _
  | _ :: l, j + 1, h => Nat.le_trans (amax_ge l j (Nat.lt_of_succ_lt_succ h)) (le_maxN_r _ _)

/-! ## the sentence -/

section
variable (n : Nat) (M : NF)

def qO : Nat := len (occ M)
def AO : Nat := amax (occ M)
def BO : Nat := n + qO M * AO M
def iO (o : Nat) : Nat := (nthP (occ M) o).1
def isO (o : Nat) : List Nat := (nthP (occ M) o).2
def zb (o : Nat) : List Nat := range' (n + o * AO M) (len (isO M o))
def aL (o : Nat) : Nat := BO n M + 2 * o
def bL (o : Nat) : Nat := BO n M + 2 * o + 1

def depsD : Nat → DF
  | 0 => .eq 0 0
  | o + 1 => .and (depsD o) (.and (.dep (zb n M o) (aL n M o)) (.dep (zb n M o) (bL n M o)))

def cpair (o o' : Nat) : NF :=
  cond (beqN (iO M o) (iO M o') && beqN (len (isO M o)) (len (isO M o')))
    (.or (neqTup (zb n M o) (zb n M o')) (.and (.eq (aL n M o) (aL n M o')) (.eq (bL n M o) (bL n M o'))))
    (.eq 0 0)

def consF : NF := bigAndN (fun o => bigAndN (fun o' => cpair n M o o') (qO M)) (qO M)
def escF : NF := bigOrN (fun o => neqTup (zb n M o) (isO M o)) (qO M)
def flatF : NF := .and (consF n M) (.or (escF n M) (rep (BO n M) M 0).1)
def bodyD : DF := .and (depsD n M (qO M)) (toD (flatF n M))

def phi2 (p : List Bool) : DF := prefixD p (allN (qO M * AO M) (exN (2 * qO M) (bodyD n M)))

end

/-! ## helpers -/

theorem len_range' : (b m : Nat) → len (range' b m) = m
  | _, 0 => rfl
  | b, m + 1 => congrArg (· + 1) (len_range' (b + 1) m)

theorem allLt_range' : (b m N : Nat) → b + m ≤ N → AllLt (range' b m) N
  | _, 0, _, _ => trivial
  | b, m + 1, N, h => ⟨Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos m)) h,
      allLt_range' (b + 1) m N (by rw [Nat.add_assoc, Nat.add_comm 1 m]; exact h)⟩

theorem occ_sc : (M : NF) → (n : Nat) → QF M → ScN M n → ∀ j, j < len (occ M) → AllLt (nthP (occ M) j).2 n
  | .svar _ _, _, _, h, 0, _ => h
  | .svar _ _, _, _, _, _ + 1, hj => absurd (Nat.lt_of_succ_lt_succ hj) (Nat.not_lt_zero _)
  | .nsvar _ _, _, _, h, 0, _ => h
  | .nsvar _ _, _, _, _, _ + 1, hj => absurd (Nat.lt_of_succ_lt_succ hj) (Nat.not_lt_zero _)
  | .and a b, n, ⟨qa, qb⟩, ⟨sa, sb⟩, j, hj => by
    cases Nat.lt_or_ge j (len (occ a)) with
    | inl hl => show AllLt (nthP (occ a ++ occ b) j).2 n; rw [nthP_app_l _ _ j hl]; exact occ_sc a n qa sa j hl
    | inr hg =>
      obtain ⟨k, hk⟩ := le_dest_ hg
      show AllLt (nthP (occ a ++ occ b) j).2 n
      have hj' : j < len (occ a ++ occ b) := hj
      rw [len_app, hk] at hj'
      rw [hk, nthP_app_r]; exact occ_sc b n qb sb k (Nat.lt_of_add_lt_add_left hj')
  | .or a b, n, ⟨qa, qb⟩, ⟨sa, sb⟩, j, hj => by
    cases Nat.lt_or_ge j (len (occ a)) with
    | inl hl => show AllLt (nthP (occ a ++ occ b) j).2 n; rw [nthP_app_l _ _ j hl]; exact occ_sc a n qa sa j hl
    | inr hg =>
      obtain ⟨k, hk⟩ := le_dest_ hg
      show AllLt (nthP (occ a ++ occ b) j).2 n
      have hj' : j < len (occ a ++ occ b) := hj
      rw [len_app, hk] at hj'
      rw [hk, nthP_app_r]; exact occ_sc b n qb sb k (Nat.lt_of_add_lt_add_left hj')
  | .rel _ _, _, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | .nrel _ _, _, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | .eq _ _, _, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | .neq _ _, _, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
where
  le_dest_ {a b : Nat} (h : a ≤ b) : ∃ d, b = a + d := by
    induction h with
    | refl => exact ⟨0, rfl⟩
    | step _ ih => match ih with
      | ⟨d, e⟩ => exact ⟨d + 1, by rw [e]; rfl⟩

theorem zb_lt (n : Nat) (M : NF) (o : Nat) (ho : o < qO M) : AllLt (zb n M o) (BO n M) := by
  apply allLt_range'
  have h1 : len (isO M o) ≤ AO M := amax_ge (occ M) o ho
  have h2 : (o + 1) * AO M ≤ qO M * AO M := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt ho)
  rw [Nat.succ_mul] at h2
  show n + o * AO M + len (isO M o) ≤ n + qO M * AO M
  rw [Nat.add_assoc]
  exact Nat.add_le_add_left (Nat.le_trans (Nat.add_le_add_left h1 _) h2) n

theorem ts_depsD (n : Nat) (M : NF) (T : Team D) : (k : Nat) → (TS d0 I T (depsD n M k) ↔
    ∀ o, o < k → TS d0 I T (.dep (zb n M o) (aL n M o)) ∧ TS d0 I T (.dep (zb n M o) (bL n M o)))
  | 0 => ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ => rfl⟩
  | k + 1 => ⟨fun ⟨a, b⟩ o ho => (le_cases' (Nat.le_of_lt_succ ho)).elim (fun e => e ▸ b) ((ts_depsD n M T k).1 a o),
      fun h => ⟨(ts_depsD n M T k).2 (fun o ho => h o (Nat.lt_trans ho (Nat.lt_succ_self k))), h k (Nat.lt_succ_self k)⟩⟩

theorem nos_cpair (n : Nat) (M : NF) (o o' : Nat) : QF (cpair n M o o') ∧ NoS (cpair n M o o') := by
  unfold cpair
  cases (beqN (iO M o) (iO M o') && beqN (len (isO M o)) (len (isO M o'))) with
  | true => exact ⟨⟨(qf_neqTup _ _).1, trivial, trivial⟩, ⟨(qf_neqTup _ _).2, trivial, trivial⟩⟩
  | false => exact ⟨trivial, trivial⟩

theorem nos_flat (n : Nat) (M : NF) (hq : QF M) : NoS (flatF n M) :=
  ⟨(qfn_bigAndN _ (fun o => qfn_bigAndN _ (fun o' => nos_cpair n M o o') _) _).2,
   (qfn_bigOrN _ (fun _ => qf_neqTup _ _) _).2, rep_noS _ M hq 0⟩

/-! ## the values a, b -/

def gv (f : Nat → D) : Nat → List D
  | 0 => []
  | o + 1 => gv f o ++ [d0, f o]

theorem len_gv (f : Nat → D) : (q : Nat) → len (gv d0 f q) = 2 * q
  | 0 => rfl
  | q + 1 => by show len (gv d0 f q ++ _) = _; rw [len_app, len_gv f q, Nat.mul_succ]; rfl

theorem get_gv (f : Nat → D) : (q o : Nat) → o < q → get d0 (gv d0 f q) (2 * o) = d0 ∧ get d0 (gv d0 f q) (2 * o + 1) = f o
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | q + 1, o, h => by
    show get d0 (gv d0 f q ++ [d0, f q]) _ = d0 ∧ get d0 (gv d0 f q ++ [d0, f q]) _ = f o
    cases le_cases' (Nat.le_of_lt_succ h) with
    | inl e =>
      subst e
      rw [← len_gv d0 f o, show len (gv d0 f o) + 1 = len (gv d0 f o) + 1 from rfl]
      exact ⟨get_app_r d0 _ _ 0, get_app_r d0 _ _ 1⟩
    | inr hl =>
      have l2 : 2 * o + 1 < len (gv d0 f q) := by
        rw [len_gv]
        have := Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt hl)
        rw [Nat.mul_succ] at this
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) this
      rw [get_app_l d0 _ _ _ (Nat.lt_trans (Nat.lt_succ_self _) l2), get_app_l d0 _ _ _ l2]
      exact get_gv f q o hl

theorem andB_t {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a with
  | true => exact ⟨rfl, h⟩
  | false => exact Bool.noConfusion h

/-- the values at a_o and b_o -/
theorem val_ab (n : Nat) (M : NF) (f : Nat → D) (w : List D) (hw : len w = BO n M) (o : Nat) (ho : o < qO M) :
    get d0 (w ++ gv d0 f (qO M)) (aL n M o) = d0 ∧ get d0 (w ++ gv d0 f (qO M)) (bL n M o) = f o := by
  unfold aL bL
  rw [← hw, get_app_r, Nat.add_assoc, get_app_r]
  exact get_gv d0 f (qO M) o ho

/-- ESO → D, first direction: a relation interpretation gives the dependence-logic truth -/
theorem phi2_intro (K : Classical') (d1 : D) (hne : d1 ≠ d0) (p : List Bool) (M : NF) (hq : QF M)
    (hs : ScN M (lenB p)) (J : SVal D) (h : QP p [] (fun v => semN d0 I J v M)) :
    DTrue d0 I (phi2 (lenB p) M p) := by
  let n := lenB p
  let bv : List D → Nat → D := fun w o => cond (dec K (J (iO M o) (args d0 w (zb n M o)))) d0 d1
  refine prefix_intro d0 I K _ (fun v => semN d0 I J v M) p (fun u => u = []) 0 (fun T' hT' => ?_)
    (fun u hu => by rw [hu]; exact ⟨h, rfl⟩)
  have lenT : ∀ u, T' u → len u = n := fun u hu => by rw [(hT' u hu).2, Nat.zero_add]
  have lenW : ∀ w, dupT T' (qO M * AO M) w → len w = BO n M := fun w ⟨u, z, hu, hz, e⟩ => by
    rw [e, len_app, lenT u hu, hz]; rfl
  refine (allN_ok d0 I _ _ T').2 (exN_intro d0 I _ (2 * qO M) _ (BO n M) lenW (fun w => gv d0 (bv w) (qO M))
    (fun w => len_gv d0 _ _) ?_)
  show TS d0 I _ (depsD n M (qO M)) ∧ TS d0 I _ (toD (flatF n M))
  refine ⟨(ts_depsD d0 I n M _ _).2 (fun o ho => ⟨?_, ?_⟩), (flat d0 I K J (flatF n M) (nos_flat n M hq) _).2 (fun x hx => ?_)⟩
  · intro x x' ⟨w, hw, e⟩ ⟨w', hw', e'⟩ _
    rw [e, e', (val_ab d0 n M (bv w) w (lenW w hw) o ho).1, (val_ab d0 n M (bv w') w' (lenW w' hw') o ho).1]
  · intro x x' ⟨w, hw, e⟩ ⟨w', hw', e'⟩ ha
    rw [e, e', (val_ab d0 n M (bv w) w (lenW w hw) o ho).2, (val_ab d0 n M (bv w') w' (lenW w' hw') o ho).2]
    rw [e, e', args_loc d0 w _ _ (by rw [lenW w hw]; exact zb_lt n M o ho),
      args_loc d0 w' _ _ (by rw [lenW w' hw']; exact zb_lt n M o ho)] at ha
    show cond (dec K (J (iO M o) (args d0 w (zb n M o)))) d0 d1 = cond (dec K (J (iO M o) (args d0 w' (zb n M o)))) d0 d1
    rw [ha]
  · match hx with
    | ⟨w, hw, e⟩ =>
      match hw with
      | ⟨u, z, hu, hz, ew⟩ =>
        have lw := lenW w hw
        have argsW : ∀ o, o < qO M → args d0 x (zb n M o) = args d0 w (zb n M o) := fun o ho => by
          rw [e]; exact args_loc d0 w _ _ (by rw [lw]; exact zb_lt n M o ho)
        refine ⟨(sem_bigAndN d0 I J x _ _).2 (fun o ho => (sem_bigAndN d0 I J x _ _).2 (fun o' ho' => ?_)), ?_⟩
        · unfold cpair
          cases hb : (beqN (iO M o) (iO M o') && beqN (len (isO M o)) (len (isO M o'))) with
          | false => rfl
          | true =>
            have hb' := andB_t hb
            have ei := beqN_t _ _ hb'.1
            have el := beqN_t _ _ hb'.2
            refine (K.lem (args d0 x (zb n M o) = args d0 x (zb n M o'))).elim (fun eq => Or.inr ⟨?_, ?_⟩)
              (fun ne => Or.inl ((sem_neqTup d0 I K J x _ _ (by unfold zb; rw [len_range', len_range', el])).2 ne))
            · show get d0 x (aL n M o) = get d0 x (aL n M o')
              rw [e, (val_ab d0 n M (bv w) w lw o ho).1, (val_ab d0 n M (bv w) w lw o' ho').1]
            · show get d0 x (bL n M o) = get d0 x (bL n M o')
              rw [e, (val_ab d0 n M (bv w) w lw o ho).2, (val_ab d0 n M (bv w) w lw o' ho').2]
              show cond (dec K (J (iO M o) (args d0 w (zb n M o)))) d0 d1 = cond (dec K (J (iO M o') (args d0 w (zb n M o')))) d0 d1
              rw [← argsW o ho, ← argsW o' ho', eq, ei]
        · refine (K.lem (∃ o, o < qO M ∧ args d0 x (zb n M o) ≠ args d0 x (isO M o))).elim
            (fun ⟨o, ho, ne⟩ => Or.inl ((sem_bigOrN d0 I J x _ _).2 ⟨o, ho,
              (sem_neqTup d0 I K J x _ _ (by unfold zb; rw [len_range'])).2 ne⟩)) (fun hn => Or.inr ?_)
          have allEq : ∀ o, o < qO M → args d0 x (zb n M o) = args d0 x (isO M o) := fun o ho =>
            dne K _ (fun ne => hn ⟨o, ho, ne⟩)
          refine (rep_ok d0 I J J x (BO n M) M hq 0 (fun j hj => ?_)).2 ?_
          · rw [Nat.zero_add]
            show get d0 x (aL n M j) = get d0 x (bL n M j) ↔ J (iO M j) (args d0 x (isO M j))
            rw [e, (val_ab d0 n M (bv w) w lw j hj).1, (val_ab d0 n M (bv w) w lw j hj).2]
            show d0 = cond (dec K (J (iO M j) (args d0 w (zb n M j)))) d0 d1 ↔ _
            rw [← argsW j hj, ← e, allEq j hj]
            cases hd : dec K (J (iO M j) (args d0 x (isO M j))) with
            | true => exact ⟨fun _ => (dec_spec K _).1 hd, fun _ => rfl⟩
            | false => exact ⟨fun h' => absurd h'.symm hne, fun hj' => by rw [(dec_spec K _).2 hj'] at hd; exact Bool.noConfusion hd⟩
          · rw [e, ew, app_assoc'']
            exact (loc_qf d0 I J u _ M hq (by rw [lenT u hu]; exact hs)).2 (hT' u hu).1

end DE

end Found
#print axioms Found.DE.phi2_intro
#print axioms Found.DE.beqN_t
#print axioms Found.DE.beqN_self
#print axioms Found.DE.le_maxN_l
#print axioms Found.DE.le_maxN_r
#print axioms Found.DE.amax_ge
#print axioms Found.DE.len_range'
#print axioms Found.DE.allLt_range'
#print axioms Found.DE.occ_sc
#print axioms Found.DE.zb_lt
#print axioms Found.DE.ts_depsD
#print axioms Found.DE.nos_cpair
#print axioms Found.DE.nos_flat
#print axioms Found.DE.len_gv
#print axioms Found.DE.get_gv
#print axioms Found.DE.andB_t
#print axioms Found.DE.val_ab
