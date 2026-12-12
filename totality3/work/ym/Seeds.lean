/-
  ym/Seeds — T45, cycle 32 (Lad1, any dimension): connected sets with a general seed predicate, pointwise.

  Plaquettes P (N of them), a seed predicate σ on plaquettes (σ q = "q touches the loop" in Factor). Masks of length N.
    Vs σ P A          A ∪ {i : σ q_i or q_i touches some q_j, j ∈ A};  clS σ = Closure.cl (Vs σ P) N
    nthB, upd         pointwise access, set one coordinate
    nth_andB, nth_vAux, anyT_of, anyT_ex, leB_of, of_leB, ext_nth     pointwise toolkit
    closed            i ∈ A, (σ q_i or q_i touches clS A) ⇒ i ∈ clS A          (cl_fix read pointwise)
    remove_seed       if A ∪ {v} is σ-connected (v ∉ A), then A is σ'-connected, σ' q = σ q ∨ q touches q_v
    no_seed           if no plaquette of A is a seed, clS A = ∅
  These are the two facts behind the counting recursion D(U, σ) ≤ D(U \ v, σ) + x · D(U \ v, σ ∪ N(v)).

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.Factor

namespace Seeds

open Closure Factor

def Vs (σ : List Nat → Bool) (P : List (List Nat)) (A : List Bool) : List Bool :=
  vAux (fun q => σ q || anyT P A q) P A

def nthB : List Bool → Nat → Bool
  | [], _ => false
  | a :: _, 0 => a
  | _ :: x, k + 1 => nthB x k

def nthL : List (List Nat) → Nat → List Nat
  | [], _ => []
  | q :: _, 0 => q
  | _ :: P, k + 1 => nthL P k

def upd : List Bool → Nat → Bool → List Bool
  | [], _, _ => []
  | _ :: x, 0, b => b :: x
  | a :: x, k + 1, b => a :: upd x k b

theorem nth_andB : ∀ (x y : List Bool) (i : Nat), nthB (andB x y) i = (nthB x i && nthB y i)
  | [], _, _ => rfl
  | a :: _, [], 0 => (Bool.and_false a).symm
  | _ :: x, [], k + 1 => by
    show false = (nthB x k && false)
    exact (Bool.and_false _).symm
  | _ :: _, _ :: _, 0 => rfl
  | _ :: x, _ :: y, k + 1 => nth_andB x y k

theorem nth_vAux (r : List Nat → Bool) : ∀ (P : List (List Nat)) (A : List Bool) (i : Nat),
    A.length = P.length → i < P.length → nthB (vAux r P A) i = (nthB A i || r (nthL P i))
  | [], _, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, [], _, h, _ => absurd h Nat.noConfusion
  | _ :: _, _ :: _, 0, _, _ => rfl
  | _ :: P, _ :: A, k + 1, h, hi => nth_vAux r P A k (Nat.succ.inj h) (Nat.lt_of_succ_lt_succ hi)

theorem anyT_of : ∀ (P : List (List Nat)) (A : List Bool) (q : List Nat) (j : Nat),
    nthB A j = true → touch q (nthL P j) = true → j < P.length → anyT P A q = true
  | [], _, _, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, [], _, _, h, _, _ => absurd h Bool.noConfusion
  | p :: _, a :: _, q, 0, h1, h2, _ => by
    show ((a && touch q p) || _) = true
    have h1' : a = true := h1
    have h2' : touch q p = true := h2
    rw [h1', Bool.true_and, h2']; rfl
  | _ :: P, a :: A, q, k + 1, h1, h2, hk => by
    show ((a && touch q _) || anyT P A q) = true
    rw [anyT_of P A q k h1 h2 (Nat.lt_of_succ_lt_succ hk), Bool.or_true]

theorem anyT_ex : ∀ (P : List (List Nat)) (A : List Bool) (q : List Nat), anyT P A q = true →
    ∃ j, j < P.length ∧ nthB A j = true ∧ touch q (nthL P j) = true
  | [], _, _, h => absurd h Bool.noConfusion
  | _ :: _, [], _, h => absurd h Bool.noConfusion
  | p :: P, a :: A, q, h => by
    have h' : ((a && touch q p) || anyT P A q) = true := h
    cases e : (a && touch q p) with
    | true =>
      cases a with
      | false => exact absurd e Bool.noConfusion
      | true => exact ⟨0, Nat.succ_pos _, rfl, e⟩
    | false =>
      rw [e, Bool.false_or] at h'
      obtain ⟨j, hj, h1, h2⟩ := anyT_ex P A q h'
      exact ⟨j + 1, Nat.succ_lt_succ hj, h1, h2⟩

theorem leB_of : ∀ x y : List Bool, x.length = y.length → (∀ i, nthB x i = true → nthB y i = true) → leB x y
  | [], [], _, _ => trivial
  | [], _ :: _, h, _ => absurd h Nat.noConfusion
  | _ :: _, [], h, _ => absurd h Nat.noConfusion
  | _ :: x, _ :: y, h, hp => ⟨hp 0, leB_of x y (Nat.succ.inj h) (fun i hi => hp (i + 1) hi)⟩

theorem of_leB : ∀ x y : List Bool, leB x y → ∀ i, nthB x i = true → nthB y i = true
  | [], _, _, _, h => absurd h Bool.noConfusion
  | _ :: _, [], h, _, _ => h.elim
  | _ :: _, _ :: _, h, 0, hi => h.1 hi
  | _ :: x, _ :: y, h, k + 1, hi => of_leB x y h.2 k hi

theorem leB_antisymm : ∀ x y : List Bool, leB x y → leB y x → x = y
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => h.elim
  | _ :: _, [], h, _ => h.elim
  | a :: x, b :: y, h1, h2 => by
    rw [leB_antisymm x y h1.2 h2.2]
    have k1 : a = true → b = true := h1.1
    have k2 : b = true → a = true := h2.1
    cases a <;> cases b <;> first | rfl | exact absurd (k1 rfl) Bool.noConfusion | exact absurd (k2 rfl) Bool.noConfusion

theorem nthB_ge : ∀ (x : List Bool) (i : Nat), x.length ≤ i → nthB x i = false
  | [], _, _ => rfl
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: x, k + 1, h => nthB_ge x k (Nat.le_of_succ_le_succ h)

theorem nth_upd : ∀ (x : List Bool) (v : Nat) (b : Bool) (i : Nat), v < x.length →
    nthB (upd x v b) i = (if i = v then b else nthB x i)
  | [], _, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _, 0, _ => rfl
  | _ :: _, 0, _, _ + 1, _ => rfl
  | _ :: _, _ + 1, _, 0, _ => rfl
  | _ :: x, v + 1, b, k + 1, h => by
    show nthB (upd x v b) k = _
    rw [nth_upd x v b k (Nat.lt_of_succ_lt_succ h)]
    by_cases e : k = v
    · rw [MaskSum.ip e, MaskSum.ip (by rw [e])]
    · rw [MaskSum.ineg e, MaskSum.ineg (fun h' => e (Nat.succ.inj h'))]; rfl

theorem len_upd : ∀ (x : List Bool) (v : Nat) (b : Bool), (upd x v b).length = x.length
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: x, v + 1, b => congrArg Nat.succ (len_upd x v b)

theorem nth_fz : ∀ (L i : Nat), nthB (fz L) i = false
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | L + 1, i + 1 => nth_fz L i

section
variable (σ : List Nat → Bool) (P : List (List Nat))

theorem Vs_ge (A : List Bool) (hA : A.length = P.length) : leB A (Vs σ P A) := vAux_ge _ P A hA.symm

def clS (A : List Bool) : List Bool := Closure.cl (Vs σ P) P.length A

theorem hV : ∀ A : List Bool, A.length = P.length → leB A (Vs σ P A) := fun A hA => Vs_ge σ P A hA

/-- **Closedness**, pointwise. -/
theorem closed (A : List Bool) (hA : A.length = P.length) (i : Nat) (hi : i < P.length) (hAi : nthB A i = true)
    (hr : (σ (nthL P i) || anyT P (clS σ P A) (nthL P i)) = true) : nthB (clS σ P A) i = true := by
  have hfix := cl_fix (Vs σ P) P.length (hV σ P) A hA
  have e : nthB (andB A (Vs σ P (clS σ P A))) i = nthB (clS σ P A) i := congrArg (fun z => nthB z i) hfix
  have hcl : (clS σ P A).length = P.length := cl_len (Vs σ P) P.length (hV σ P) A hA
  rw [nth_andB, Vs, nth_vAux _ P (clS σ P A) i hcl hi, hAi, hr, Bool.or_true] at e
  exact e.symm

theorem iter_nth (A : List Bool) (hA : A.length = P.length) (k i : Nat) (hi : i < P.length) :
    nthB (iter (Vs σ P) P.length A (k + 1)) i
      = (nthB A i && (nthB (iter (Vs σ P) P.length A k) i || (σ (nthL P i) || anyT P (iter (Vs σ P) P.length A k) (nthL P i)))) := by
  show nthB (andB A (Vs σ P (iter (Vs σ P) P.length A k))) i = _
  rw [nth_andB, Vs, nth_vAux _ P _ i (iter_len (Vs σ P) P.length (hV σ P) A hA k) hi]

end

/-- **Removing a seed.** -/
theorem remove_seed (σ : List Nat → Bool) (P : List (List Nat)) (A : List Bool) (hA : A.length = P.length)
    (v : Nat) (hv : v < P.length) (hAv : nthB A v = false)
    (hconn : clS σ P (upd A v true) = upd A v true) :
    clS (fun q => σ q || touch q (nthL P v)) P A = A := by
  let σ' : List Nat → Bool := fun q => σ q || touch q (nthL P v)
  let A1 := upd A v true
  have hA1 : A1.length = P.length := (len_upd A v true).trans hA
  let C' := clS σ' P A
  have hC'len : C'.length = P.length := cl_len (Vs σ' P) P.length (hV σ' P) A hA
  -- every iterate of the σ-closure of A1 lies in C' ∪ {v}
  have key : ∀ k i, i < P.length → nthB (iter (Vs σ P) P.length A1 k) i = true → i = v ∨ nthB C' i = true := by
    intro k
    induction k with
    | zero =>
      intro i _ h
      have h' : nthB (fz P.length) i = true := h
      rw [nth_fz] at h'
      exact absurd h' Bool.noConfusion
    | succ k ih =>
      intro i hi h
      rw [iter_nth σ P A1 hA1 k i hi] at h
      by_cases hiv : i = v
      · exact Or.inl hiv
      · refine Or.inr ?_
        have hA1i : nthB A1 i = nthB A i := by
          show nthB (upd A v true) i = _
          rw [nth_upd A v true i (by rw [hA]; exact hv), MaskSum.ineg hiv]
        cases eA : nthB A1 i with
        | false => rw [eA] at h; exact absurd h Bool.noConfusion
        | true =>
          rw [eA, Bool.true_and] at h
          have hAi : nthB A i = true := hA1i ▸ eA
          cases e1 : nthB (iter (Vs σ P) P.length A1 k) i with
          | true =>
            cases ih i hi e1 with
            | inl h' => exact absurd h' hiv
            | inr h' => exact h'
          | false =>
            rw [e1, Bool.false_or] at h
            cases e2 : σ (nthL P i) with
            | true =>
              exact closed σ' P A hA i hi hAi (by show ((σ (nthL P i) || _) || _) = true; rw [e2]; rfl)
            | false =>
              rw [e2, Bool.false_or] at h
              obtain ⟨j, hj, hj1, hj2⟩ := anyT_ex P _ _ h
              cases ih j hj hj1 with
              | inl hjv =>
                rw [hjv] at hj2
                exact closed σ' P A hA i hi hAi (by show ((σ (nthL P i) || _) || _) = true; rw [hj2, Bool.or_true]; rfl)
              | inr hjC =>
                exact closed σ' P A hA i hi hAi (by
                  show ((σ (nthL P i) || touch (nthL P i) (nthL P v)) || anyT P C' (nthL P i)) = true
                  rw [anyT_of P C' _ j hjC hj2 hj, Bool.or_true])
  -- A ⊆ C'
  have hsub : leB A C' := leB_of A C' (hA.trans hC'len.symm) (fun i hi => by
    have hiP : i < P.length := by
      cases Nat.lt_or_ge i P.length with
      | inl h => exact h
      | inr h => rw [nthB_ge A i (by rw [hA]; exact h)] at hi; exact absurd hi Bool.noConfusion
    have hiv : i ≠ v := fun e => by rw [e, hAv] at hi; exact Bool.noConfusion hi
    have hA1i : nthB A1 i = true := by
      show nthB (upd A v true) i = true
      rw [nth_upd A v true i (by rw [hA]; exact hv), MaskSum.ineg hiv]; exact hi
    have : nthB (iter (Vs σ P) P.length A1 P.length) i = true := by
      have := hconn
      show nthB (clS σ P A1) i = true
      rw [hconn]; exact hA1i
    cases key P.length i hiP this with
    | inl h => exact absurd h hiv
    | inr h => exact h)
  exact leB_antisymm _ _ (cl_le (Vs σ' P) P.length (hV σ' P) A hA) hsub

/-- **No seed, nothing connected.** -/
theorem no_seed (σ : List Nat → Bool) (P : List (List Nat)) (A : List Bool) (hA : A.length = P.length)
    (hns : ∀ i, i < P.length → nthB A i = true → σ (nthL P i) = false) : clS σ P A = fz P.length := by
  have hz : ∀ i, nthB (fz P.length) i = false := nth_fz P.length
  have hzl : (fz P.length).length = P.length := by
    induction P.length with
    | zero => rfl
    | succ L ih => exact congrArg Nat.succ ih
  have step : ∀ k, iter (Vs σ P) P.length A k = fz P.length := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have hl : (iter (Vs σ P) P.length A (k + 1)).length = P.length := iter_len (Vs σ P) P.length (hV σ P) A hA (k + 1)
      refine leB_antisymm _ _ (leB_of _ _ (hl.trans hzl.symm) (fun i h => ?_)) (fz_le _ _ hl)
      have hiP : i < P.length := by
        cases Nat.lt_or_ge i P.length with
        | inl h' => exact h'
        | inr h' => rw [nthB_ge _ i (by rw [hl]; exact h')] at h; exact absurd h Bool.noConfusion
      rw [iter_nth σ P A hA k i hiP, ih, hz] at h
      cases eA : nthB A i with
      | false => rw [eA] at h; exact absurd h Bool.noConfusion
      | true =>
        rw [eA, hns i hiP eA, Bool.true_and, Bool.false_or, Bool.false_or] at h
        obtain ⟨j, _, hj1, _⟩ := anyT_ex P _ _ h
        rw [hz] at hj1
        exact absurd hj1 Bool.noConfusion
  exact step P.length

end Seeds

#print axioms Seeds.nth_andB
#print axioms Seeds.nth_vAux
#print axioms Seeds.anyT_of
#print axioms Seeds.anyT_ex
#print axioms Seeds.leB_antisymm
#print axioms Seeds.nth_upd
#print axioms Seeds.closed
#print axioms Seeds.iter_nth
#print axioms Seeds.remove_seed
#print axioms Seeds.no_seed
