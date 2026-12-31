/-
  Line dependence logic ↔ ESO, part 2. found/DepE2 — dependence logic →
  ESO (Väänänen), in the classical point: a formula with k free variables
  whose team is the relation variable X_t (restricted to k-tuples) is
  translated into a first-order formula with fresh relation variables (one
  per ∨-branch, ∃ and ∀); the team satisfies the formula iff the translation
  is true for some values of the fresh variables (tau_ok; downward closure
  and a choice of supplementing functions); for sentences,
  DTrue φ ↔ ETrue (toESO φ) (d_to_eso).

  Lean 4 core only, hand-written proofs, no axioms (the classical point K
  is a parameter: excluded middle for the matrix, choice for supplementing
  functions).
-/
import found.DepE1
import found.ClassicalPoint

namespace Found

namespace DE

open CP

variable {D : Type} (d0 : D) (I : Nat → List D → Prop)

/-! ## lists -/

theorem app_assoc'' : (u v w : List D) → (u ++ v) ++ w = u ++ (v ++ w)
  | [], _, _ => rfl
  | a :: u, v, w => congrArg (a :: ·) (app_assoc'' u v w)

theorem app_nil' : (u : List D) → u ++ [] = u
  | [] => rfl
  | a :: u => congrArg (a :: ·) (app_nil' u)

theorem len_app : (u v : List D) → len (u ++ v) = len u + len v
  | [], v => (Nat.zero_add _).symm
  | _ :: u, v => by show len (u ++ v) + 1 = len u + 1 + len v; rw [len_app u v, Nat.add_right_comm]

theorem get_app_l : (u v : List D) → (i : Nat) → i < len u → get d0 (u ++ v) i = get d0 u i
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => rfl
  | _ :: u, v, i + 1, h => get_app_l u v i (Nat.lt_of_succ_lt_succ h)

theorem get_app_r : (u v : List D) → (i : Nat) → get d0 (u ++ v) (len u + i) = get d0 v i
  | [], v, i => by show get d0 v (0 + i) = get d0 v i; rw [Nat.zero_add]
  | a :: u, v, i => by
    show get d0 (a :: (u ++ v)) (len u + 1 + i) = get d0 v i
    rw [Nat.add_right_comm]
    exact get_app_r u v i

/-- reading a segment by its positions -/
theorem args_seg : (seg pre post : List D) →
    args d0 (pre ++ seg ++ post) (range' (len pre) (len seg)) = seg
  | [], _, _ => rfl
  | a :: seg, pre, post => by
    show get d0 (pre ++ (a :: seg) ++ post) (len pre) :: args d0 (pre ++ (a :: seg) ++ post) (range' (len pre + 1) (len seg)) = a :: seg
    have e1 : get d0 (pre ++ (a :: seg) ++ post) (len pre) = a := by
      rw [app_assoc'']
      exact get_app_r d0 pre _ 0
    have e2 : pre ++ (a :: seg) ++ post = (pre ++ [a]) ++ seg ++ post := by
      rw [app_assoc'' pre [a] seg]; rfl
    have e3 : len (pre ++ [a]) = len pre + 1 := len_app pre [a]
    rw [e1, e2, ← e3, args_seg seg (pre ++ [a]) post]

theorem args_all (u : List D) : args d0 u (range' 0 (len u)) = u := by
  have := args_seg d0 u [] []
  rw [app_nil'] at this
  exact this

theorem args_init (u : List D) (x : D) : args d0 (u ++ [x]) (range' 0 (len u)) = u :=
  args_seg d0 u [] [x]

theorem args_second (u v : List D) : args d0 (u ++ v) (range' (len u) (len v)) = v := by
  have := args_seg d0 v u []
  rw [app_nil'] at this
  exact this

theorem snoc_dec : (u' : List D) → (k : Nat) → len u' = k + 1 → ∃ u x, u' = u ++ [x] ∧ len u = k
  | [], _, h => Nat.noConfusion h
  | [x], k, h => ⟨[], x, rfl, Nat.succ.inj h⟩
  | a :: b :: w, k, h => by
    have h' : len (b :: w) + 1 = k + 1 := h
    match k, h' with
    | 0, h' => exact Nat.noConfusion (Nat.succ.inj h')
    | k + 1, h' =>
      match snoc_dec (b :: w) k (Nat.succ.inj h') with
      | ⟨u, x, e, hl⟩ => exact ⟨a :: u, x, by rw [e]; rfl, congrArg (· + 1) hl⟩

theorem app_dec : (e : List D) → (k : Nat) → k ≤ len e → ∃ u v, e = u ++ v ∧ len u = k
  | e, 0, _ => ⟨[], e, rfl, rfl⟩
  | [], _ + 1, h => absurd h (Nat.not_succ_le_zero _)
  | a :: e, k + 1, h => match app_dec e k (Nat.le_of_succ_le_succ h) with
    | ⟨u, v, he, hl⟩ => ⟨a :: u, v, by rw [he]; rfl, congrArg (· + 1) hl⟩

/-! ## the translation -/

def tv (t k : Nat) : EF := .svar t (range' 0 k)
def imp' (a b : EF) : EF := .or (.neg a) b

def allK : Nat → EF → EF
  | 0, φ => φ
  | k + 1, φ => allK k (.all φ)

def eqs (k : Nat) : List Nat → EF
  | [] => .eq 0 0
  | i :: is => .and (.eq i (k + i)) (eqs k is)

def τ : DF → Nat → Nat → Nat → EF × Nat
  | .rel r is, k, t, n => (allK k (imp' (tv t k) (.rel r is)), n)
  | .nrel r is, k, t, n => (allK k (imp' (tv t k) (.neg (.rel r is))), n)
  | .eq i j, k, t, n => (allK k (imp' (tv t k) (.eq i j)), n)
  | .neq i j, k, t, n => (allK k (imp' (tv t k) (.neg (.eq i j))), n)
  | .dep is j, k, t, n =>
      (allK (k + k) (imp' (.and (tv t k) (.and (.svar t (range' k k)) (eqs k is))) (.eq j (k + j))), n)
  | .and φ ψ, k, t, n => (.and (τ φ k t n).1 (τ ψ k t (τ φ k t n).2).1, (τ ψ k t (τ φ k t n).2).2)
  | .or φ ψ, k, t, n =>
      (.and (allK k (imp' (tv t k) (.or (tv n k) (tv (n + 1) k))))
        (.and (allK k (imp' (tv n k) (tv t k)))
          (.and (allK k (imp' (tv (n + 1) k) (tv t k)))
            (.and (τ φ k n (n + 2)).1 (τ ψ k (n + 1) (τ φ k n (n + 2)).2).1))),
       (τ ψ k (n + 1) (τ φ k n (n + 2)).2).2)
  | .ex φ, k, t, n =>
      (.and (allK k (imp' (tv t k) (.ex (tv n (k + 1)))))
        (.and (allK (k + 1) (imp' (tv n (k + 1)) (tv t k))) (τ φ (k + 1) n (n + 1)).1),
       (τ φ (k + 1) n (n + 1)).2)
  | .all φ, k, t, n =>
      (.and (allK (k + 1) (.and (imp' (tv n (k + 1)) (tv t k)) (imp' (tv t k) (tv n (k + 1)))))
        (τ φ (k + 1) n (n + 1)).1,
       (τ φ (k + 1) n (n + 1)).2)

/-- the sentence: the team of the empty tuple is X₀ -/
def toESO (φ : DF) : EF := .and (.svar 0 []) (τ φ 0 0 1).1

/-! ## bookkeeping: fresh variables -/

theorem sb_allK (m : Nat) : (k : Nat) → (φ : EF) → SB φ m → SB (allK k φ) m
  | 0, _, h => h
  | k + 1, φ, h => sb_allK m k (.all φ) h

theorem tau_mono : (φ : DF) → (k t n : Nat) → n ≤ (τ φ k t n).2
  | .rel _ _, _, _, _ => Nat.le_refl _
  | .nrel _ _, _, _, _ => Nat.le_refl _
  | .eq _ _, _, _, _ => Nat.le_refl _
  | .neq _ _, _, _, _ => Nat.le_refl _
  | .dep _ _, _, _, _ => Nat.le_refl _
  | .and φ ψ, k, t, n => Nat.le_trans (tau_mono φ k t n) (tau_mono ψ k t _)
  | .or φ ψ, k, _, n => Nat.le_trans (Nat.le_add_right n 2) (Nat.le_trans (tau_mono φ k n (n + 2)) (tau_mono ψ k (n + 1) _))
  | .ex φ, k, _, n => Nat.le_trans (Nat.le_succ n) (tau_mono φ (k + 1) n (n + 1))
  | .all φ, k, _, n => Nat.le_trans (Nat.le_succ n) (tau_mono φ (k + 1) n (n + 1))

theorem sb_eqs (m k : Nat) : (is : List Nat) → SB (eqs k is) m
  | [] => trivial
  | _ :: is => ⟨trivial, sb_eqs m k is⟩

theorem tau_sb : (φ : DF) → (k t n : Nat) → t < n → SB (τ φ k t n).1 (τ φ k t n).2
  | .rel _ _, k, _, n, ht => sb_allK n k _ ⟨ht, trivial⟩
  | .nrel _ _, k, _, n, ht => sb_allK n k _ ⟨ht, trivial⟩
  | .eq _ _, k, _, n, ht => sb_allK n k _ ⟨ht, trivial⟩
  | .neq _ _, k, _, n, ht => sb_allK n k _ ⟨ht, trivial⟩
  | .dep is _, k, _, n, ht => sb_allK n (k + k) _ ⟨⟨ht, ht, sb_eqs n k is⟩, trivial⟩
  | .and φ ψ, k, t, n, ht =>
    ⟨sb_mono _ (tau_mono ψ k t _) (tau_sb φ k t n ht),
     tau_sb ψ k t _ (Nat.lt_of_lt_of_le ht (tau_mono φ k t n))⟩
  | .or φ ψ, k, t, n, ht =>
    have h1 := tau_mono φ k n (n + 2)
    have h2 := tau_mono ψ k (n + 1) (τ φ k n (n + 2)).2
    have l0 : n < (τ ψ k (n + 1) (τ φ k n (n + 2)).2).2 := Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_succ n)) (Nat.le_trans h1 h2)
    have l1 : n + 1 < (τ ψ k (n + 1) (τ φ k n (n + 2)).2).2 := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans h1 h2)
    have lt : t < (τ ψ k (n + 1) (τ φ k n (n + 2)).2).2 := Nat.lt_trans ht l0
    ⟨sb_allK _ k _ ⟨lt, l0, l1⟩, sb_allK _ k _ ⟨l0, lt⟩, sb_allK _ k _ ⟨l1, lt⟩,
     sb_mono _ h2 (tau_sb φ k n (n + 2) (Nat.lt_succ_of_le (Nat.le_succ n))),
     tau_sb ψ k (n + 1) _ (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h1)⟩
  | .ex φ, k, _, n, ht =>
    have h1 := tau_mono φ (k + 1) n (n + 1)
    have l0 : n < (τ φ (k + 1) n (n + 1)).2 := Nat.lt_of_lt_of_le (Nat.lt_succ_self n) h1
    ⟨sb_allK _ k _ ⟨Nat.lt_trans ht l0, l0⟩, sb_allK _ (k + 1) _ ⟨l0, Nat.lt_trans ht l0⟩,
     tau_sb φ (k + 1) n (n + 1) (Nat.lt_succ_self n)⟩
  | .all φ, k, _, n, ht =>
    have h1 := tau_mono φ (k + 1) n (n + 1)
    have l0 : n < (τ φ (k + 1) n (n + 1)).2 := Nat.lt_of_lt_of_le (Nat.lt_succ_self n) h1
    ⟨sb_allK _ (k + 1) _ ⟨⟨l0, Nat.lt_trans ht l0⟩, ⟨Nat.lt_trans ht l0, l0⟩⟩,
     tau_sb φ (k + 1) n (n + 1) (Nat.lt_succ_self n)⟩

/-! ## semantics of the pieces -/

theorem sat_allK (J : SVal D) (φ : EF) : (k : Nat) → (e : List D) →
    (sat d0 I J e (allK k φ) ↔ ∀ u, len u = k → sat d0 I J (e ++ u) φ)
  | 0, e => ⟨fun h u hu => by
      cases u with
      | nil => rw [app_nil']; exact h
      | cons _ _ => exact Nat.noConfusion hu, fun h => by have := h [] rfl; rw [app_nil'] at this; exact this⟩
  | k + 1, e => by
    show sat d0 I J e (allK k (.all φ)) ↔ _
    refine (sat_allK J (.all φ) k e).trans ⟨fun h u' hu' => ?_, fun h u hu a => ?_⟩
    · match snoc_dec u' k hu' with
      | ⟨u, x, eu, hl⟩ =>
        have := h u hl x
        rw [eu, ← app_assoc'']
        exact this
    · have := h (u ++ [a]) (by rw [len_app, hu]; rfl)
      rw [← app_assoc''] at this
      exact this

theorem sat_imp' (K : Classical') (J : SVal D) (e : List D) (a b : EF) :
    sat d0 I J e (imp' a b) ↔ (sat d0 I J e a → sat d0 I J e b) :=
  ⟨fun h ha => h.elim (fun na => absurd ha na) id,
   fun h => (K.lem (sat d0 I J e a)).elim (fun ha => Or.inr (h ha)) Or.inl⟩

/-- a guarded clause: for every tuple of the team -/
theorem guard (K : Classical') (J : SVal D) (t k : Nat) (P : EF) :
    sat d0 I J [] (allK k (imp' (tv t k) P)) ↔ ∀ u, len u = k → J t u → sat d0 I J u P :=
  (sat_allK d0 I J _ k []).trans ⟨fun h u hu ht => (sat_imp' d0 I K J u _ _).1 (h u hu)
      (show J t (args d0 u (range' 0 k)) from by rw [← hu, args_all]; exact ht),
    fun h u hu => (sat_imp' d0 I K J u _ _).2 (fun ht => h u hu (by
      have e : args d0 u (range' 0 k) = u := by rw [← hu, args_all]
      show J t u
      have ht' : J t (args d0 u (range' 0 k)) := ht
      rw [e] at ht'
      exact ht'))⟩

def Jk (J : SVal D) (t k : Nat) : Team D := fun u => J t u ∧ len u = k

/-- well-formed dependence atoms: their variables are below k -/
def AllLt : List Nat → Nat → Prop
  | [], _ => True
  | i :: is, k => i < k ∧ AllLt is k

def WFd : DF → Nat → Prop
  | .dep is j, k => AllLt is k ∧ j < k
  | .and φ ψ, k => WFd φ k ∧ WFd ψ k
  | .or φ ψ, k => WFd φ k ∧ WFd ψ k
  | .ex φ, k => WFd φ (k + 1)
  | .all φ, k => WFd φ (k + 1)
  | .rel _ _, _ => True
  | .nrel _ _, _ => True
  | .eq _ _, _ => True
  | .neq _ _, _ => True

theorem sat_eqs (J : SVal D) (u v : List D) (k : Nat) (hu : len u = k) :
    (is : List Nat) → AllLt is k → (sat d0 I J (u ++ v) (eqs k is) ↔ args d0 u is = args d0 v is)
  | [], _ => ⟨fun _ => rfl, fun _ => rfl⟩
  | i :: is, ⟨hi, hs⟩ => by
    show (get d0 (u ++ v) i = get d0 (u ++ v) (k + i) ∧ sat d0 I J (u ++ v) (eqs k is)) ↔
      get d0 u i :: args d0 u is = get d0 v i :: args d0 v is
    rw [get_app_l d0 u v i (hu ▸ hi), ← hu, get_app_r]
    rw [hu]
    refine ⟨fun ⟨a, b⟩ => by rw [a, (sat_eqs J u v k hu is hs).1 b], fun h => ⟨?_, (sat_eqs J u v k hu is hs).2 ?_⟩⟩
    · exact (List.cons.inj h).1
    · exact (List.cons.inj h).2

/-- downward closure of dependence logic -/
theorem ts_down : (φ : DF) → (T T' : Team D) → (∀ u, T' u → T u) → TS d0 I T φ → TS d0 I T' φ
  | .rel _ _, _, _, h, s => fun u hu => s u (h u hu)
  | .nrel _ _, _, _, h, s => fun u hu => s u (h u hu)
  | .eq _ _, _, _, h, s => fun u hu => s u (h u hu)
  | .neq _ _, _, _, h, s => fun u hu => s u (h u hu)
  | .dep _ _, _, _, h, s => fun u v hu hv => s u v (h u hu) (h v hv)
  | .and φ ψ, T, T', h, ⟨a, b⟩ => ⟨ts_down φ T T' h a, ts_down ψ T T' h b⟩
  | .or φ ψ, _, T', h, ⟨T1, T2, c, _, _, a, b⟩ =>
    ⟨fun u => T1 u ∧ T' u, fun u => T2 u ∧ T' u,
     fun u hu => (c u (h u hu)).elim (fun h1 => Or.inl ⟨h1, hu⟩) (fun h2 => Or.inr ⟨h2, hu⟩),
     fun _ hu => hu.2, fun _ hu => hu.2,
     ts_down φ T1 _ (fun _ hu => hu.1) a, ts_down ψ T2 _ (fun _ hu => hu.1) b⟩
  | .ex φ, _, _, h, ⟨F, a⟩ => ⟨F, ts_down φ _ _ (fun _ ⟨u, hu, e⟩ => ⟨u, h u hu, e⟩) a⟩
  | .all φ, _, _, h, a => ts_down φ _ _ (fun _ ⟨u, x, hu, e⟩ => ⟨u, x, h u hu, e⟩) a

/-! ## updating one relation variable -/

def updJ (J : SVal D) (i : Nat) (R : List D → Prop) : SVal D := fun j => match Nat.decEq j i with
  | isTrue _ => R
  | isFalse _ => J j

theorem updJ_eq (J : SVal D) (i : Nat) (R : List D → Prop) (u : List D) : updJ J i R i u ↔ R u := by
  unfold updJ
  match Nat.decEq i i with
  | isTrue _ => exact Iff.rfl
  | isFalse h => exact absurd rfl h

theorem updJ_ne (J : SVal D) {i j : Nat} (R : List D → Prop) (h : j ≠ i) (u : List D) : updJ J i R j u ↔ J j u := by
  unfold updJ
  match Nat.decEq j i with
  | isTrue e => exact absurd e h
  | isFalse _ => exact Iff.rfl

theorem snoc_inj : (u v : List D) → (x y : D) → u ++ [x] = v ++ [y] → u = v ∧ x = y
  | [], [], _, _, h => ⟨rfl, List.cons.inj h |>.1⟩
  | [], _ :: v, _, _, h => by
    have := (List.cons.inj h).2
    cases v with
    | nil => exact nomatch this
    | cons _ _ => exact nomatch this
  | _ :: u, [], _, _, h => by
    have := (List.cons.inj h).2
    cases u with
    | nil => exact nomatch this
    | cons _ _ => exact nomatch this
  | a :: u, b :: v, x, y, h =>
    have h' := List.cons.inj h
    match snoc_inj u v x y h'.2 with
    | ⟨e1, e2⟩ => ⟨by rw [h'.1, e1], e2⟩

theorem len_snoc (u : List D) (x : D) : len (u ++ [x]) = len u + 1 := len_app u [x]

theorem addc : (k : Nat) → {a b : Nat} → k + a = k + b → a = b
  | 0, a, b, h => by rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | k + 1, a, b, h => addc k (Nat.succ.inj (by rw [Nat.succ_add, Nat.succ_add] at h; exact h))

/-- an atom guarded by the team -/
theorem guard_case (K : Classical') (J : SVal D) (t k n : Nat) (ht : t < n) (P : EF) (Q : List D → Prop)
    (hP : ∀ (J' : SVal D) u, sat d0 I J' u P ↔ Q u) :
    (∀ u, Jk J t k u → Q u) ↔ ∃ J' : SVal D, (∀ i, i < n → ∀ u, J' i u ↔ J i u) ∧ sat d0 I J' [] (allK k (imp' (tv t k) P)) :=
  ⟨fun h => ⟨J, fun _ _ _ => Iff.rfl, (guard d0 I K J t k P).2 (fun u hu ht' => (hP J u).2 (h u ⟨ht', hu⟩))⟩,
   fun ⟨J', hag, hs⟩ u ⟨htu, hu⟩ => (hP J' u).1 ((guard d0 I K J' t k P).1 hs u hu ((hag t ht u).2 htu))⟩

theorem dep_case (K : Classical') (J : SVal D) (t k n : Nat) (ht : t < n) (is : List Nat) (j : Nat)
    (hw : AllLt is k ∧ j < k) :
    TS d0 I (Jk J t k) (.dep is j) ↔ ∃ J' : SVal D, (∀ i, i < n → ∀ u, J' i u ↔ J i u) ∧
      sat d0 I J' [] (allK (k + k) (imp' (.and (tv t k) (.and (.svar t (range' k k)) (eqs k is))) (.eq j (k + j)))) := by
  have key : ∀ (J' : SVal D), (∀ u, J' t u ↔ J t u) →
      (sat d0 I J' [] (allK (k + k) (imp' (.and (tv t k) (.and (.svar t (range' k k)) (eqs k is))) (.eq j (k + j))))
        ↔ TS d0 I (Jk J t k) (.dep is j)) := by
    intro J' hJ
    refine (sat_allK d0 I J' _ (k + k) []).trans ⟨fun h u v ⟨hu, lu⟩ ⟨hv, lv⟩ ha => ?_, fun h e he => ?_⟩
    · have := (sat_imp' d0 I K J' _ _ _).1 (h (u ++ v) (by rw [len_app, lu, lv]))
      have e1 : args d0 (u ++ v) (range' 0 k) = u := by have := args_seg d0 u [] v; rw [lu] at this; exact this
      have e2 : args d0 (u ++ v) (range' k k) = v := by have := args_second d0 u v; rw [lu, lv] at this; exact this
      have hj := this ⟨show J' t (args d0 (u ++ v) (range' 0 k)) by rw [e1]; exact (hJ u).2 hu,
        show J' t (args d0 (u ++ v) (range' k k)) by rw [e2]; exact (hJ v).2 hv,
        (sat_eqs d0 I J' u v k lu is hw.1).2 ha⟩
      have g := hj
      show get d0 u j = get d0 v j
      have g' : get d0 (u ++ v) j = get d0 (u ++ v) (k + j) := g
      rw [get_app_l d0 u v j (lu ▸ hw.2), ← lu, get_app_r] at g'
      exact g'
    · show sat d0 I J' ([] ++ e) _
      match app_dec e k (by rw [he]; exact Nat.le_add_right k k) with
      | ⟨u, v, eu, lu⟩ =>
        have lv : len v = k := by
          have := len_app u v; rw [← eu, he, lu] at this; exact (addc k this).symm
        refine (sat_imp' d0 I K J' _ _ _).2 (fun ⟨h1, h2, h3⟩ => ?_)
        rw [show ([] : List D) ++ e = u ++ v from eu] at h1 h2 h3 ⊢
        have e1 : args d0 (u ++ v) (range' 0 k) = u := by have := args_seg d0 u [] v; rw [lu] at this; exact this
        have e2 : args d0 (u ++ v) (range' k k) = v := by have := args_second d0 u v; rw [lu, lv] at this; exact this
        have h1' : J' t (args d0 (u ++ v) (range' 0 k)) := h1
        have h2' : J' t (args d0 (u ++ v) (range' k k)) := h2
        rw [e1] at h1'
        rw [e2] at h2'
        have g := h u v ⟨(hJ u).1 h1', lu⟩ ⟨(hJ v).1 h2', lv⟩ ((sat_eqs d0 I J' u v k lu is hw.1).1 h3)
        show get d0 (u ++ v) j = get d0 (u ++ v) (k + j)
        rw [get_app_l d0 u v j (lu ▸ hw.2), ← lu, get_app_r]
        exact g
  exact ⟨fun h => ⟨J, fun _ _ _ => Iff.rfl, (key J (fun _ => Iff.rfl)).2 h⟩,
    fun ⟨J', hag, hs⟩ => (key J' (hag t ht)).1 hs⟩

/-! ## correctness of the translation -/

theorem ag_trans {J1 J2 J3 : SVal D} {n m : Nat} (h1 : ∀ i, i < n → ∀ u, J1 i u ↔ J2 i u)
    (h2 : ∀ i, i < m → ∀ u, J2 i u ↔ J3 i u) (hnm : n ≤ m) : ∀ i, i < n → ∀ u, J1 i u ↔ J3 i u :=
  fun i hi u => (h1 i hi u).trans (h2 i (Nat.lt_of_lt_of_le hi hnm) u)

theorem jk_congr {J J' : SVal D} {t k : Nat} (h : ∀ u, J' t u ↔ J t u) : ∀ u, Jk J' t k u ↔ Jk J t k u :=
  fun u => ⟨fun ⟨a, b⟩ => ⟨(h u).1 a, b⟩, fun ⟨a, b⟩ => ⟨(h u).2 a, b⟩⟩

theorem tau_ok (K : Classical') : (φ : DF) → (k t n : Nat) → WFd φ k → t < n → (J : SVal D) →
    (TS d0 I (Jk J t k) φ ↔ ∃ J' : SVal D, (∀ i, i < n → ∀ u, J' i u ↔ J i u) ∧ sat d0 I J' [] (τ φ k t n).1)
  | .rel r is, k, t, n, _, ht, J => guard_case d0 I K J t k n ht _ _ (fun _ _ => Iff.rfl)
  | .nrel r is, k, t, n, _, ht, J => guard_case d0 I K J t k n ht _ _ (fun _ _ => Iff.rfl)
  | .eq i j, k, t, n, _, ht, J => guard_case d0 I K J t k n ht _ _ (fun _ _ => Iff.rfl)
  | .neq i j, k, t, n, _, ht, J => guard_case d0 I K J t k n ht _ _ (fun _ _ => Iff.rfl)
  | .dep is j, k, t, n, hw, ht, J => dep_case d0 I K J t k n ht is j hw
  | .and φ ψ, k, t, n, ⟨w1, w2⟩, ht, J => by
    have m1 := tau_mono φ k t n
    have sa := tau_sb φ k t n ht
    constructor
    · intro ⟨ha, hb⟩
      match (tau_ok K φ k t n w1 ht J).1 ha with
      | ⟨J1, ag1, s1⟩ =>
        have hb' := (ts_congr d0 I ψ _ _ (jk_congr (ag1 t ht))).2 hb
        match (tau_ok K ψ k t _ w2 (Nat.lt_of_lt_of_le ht m1) J1).1 hb' with
        | ⟨J2, ag2, s2⟩ =>
          exact ⟨J2, fun i hi u => (ag2 i (Nat.lt_of_lt_of_le hi m1) u).trans (ag1 i hi u), (sat_congrJ d0 I _ _ sa J2 J1 ag2 []).2 s1, s2⟩
    · intro ⟨J', ag, s1, s2⟩
      have hJ : ∀ u, Jk J' t k u ↔ Jk J t k u := jk_congr (ag t ht)
      exact ⟨(ts_congr d0 I φ _ _ hJ).1 ((tau_ok K φ k t n w1 ht J').2 ⟨J', fun _ _ _ => Iff.rfl, s1⟩),
        (ts_congr d0 I ψ _ _ hJ).1 ((tau_ok K ψ k t _ w2 (Nat.lt_of_lt_of_le ht m1) J').2 ⟨J', fun _ _ _ => Iff.rfl, s2⟩)⟩
  | .or φ ψ, k, t, n, ⟨w1, w2⟩, ht, J => by
    have m1 := tau_mono φ k n (n + 2)
    have sa := tau_sb φ k n (n + 2) (Nat.lt_succ_of_le (Nat.le_succ n))
    have hA : n < n + 2 := Nat.lt_succ_of_le (Nat.le_succ n)
    have hB : n + 1 < (τ φ k n (n + 2)).2 := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) m1
    have rng : ∀ u, len u = k → args d0 u (range' 0 k) = u := fun u hu => by rw [← hu, args_all]
    constructor
    · intro ⟨T1, T2, c, s1, s2, a, b⟩
      let J0 := updJ (updJ J n T1) (n + 1) T2
      have l1 : ∀ u, T1 u → len u = k := fun u h => (s1 u h).2
      have l2 : ∀ u, T2 u → len u = k := fun u h => (s2 u h).2
      have j0n : ∀ u, J0 n u ↔ T1 u := fun u =>
        (updJ_ne _ _ (fun e => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_of_eq e.symm))) u).trans (updJ_eq _ _ _ u)
      have j0n1 : ∀ u, J0 (n + 1) u ↔ T2 u := fun u => updJ_eq _ _ _ u
      have j0lo : ∀ i, i < n → ∀ u, J0 i u ↔ J i u := fun i hi u =>
        (updJ_ne _ _ (fun (e : i = n + 1) => by rw [e] at hi; exact Nat.lt_irrefl n (Nat.lt_trans (Nat.lt_succ_self n) hi)) u).trans
          (updJ_ne _ _ (fun (e : i = n) => by rw [e] at hi; exact Nat.lt_irrefl n hi) u)
      have a' : TS d0 I (Jk J0 n k) φ := (ts_congr d0 I φ _ _ (fun u => ⟨fun h => ⟨(j0n u).2 h, l1 u h⟩,
        fun ⟨h, _⟩ => (j0n u).1 h⟩)).1 a
      match (tau_ok K φ k n (n + 2) w1 hA J0).1 a' with
      | ⟨J1, ag1, sat1⟩ =>
        have b' : TS d0 I (Jk J1 (n + 1) k) ψ := (ts_congr d0 I ψ _ _ (fun u => ⟨fun h => ⟨(ag1 (n + 1) (Nat.lt_succ_self _) u).2 ((j0n1 u).2 h), l2 u h⟩,
          fun ⟨h, _⟩ => (j0n1 u).1 ((ag1 (n + 1) (Nat.lt_succ_self _) u).1 h)⟩)).1 b
        match (tau_ok K ψ k (n + 1) _ w2 hB J1).1 b' with
        | ⟨J2, ag2, sat2⟩ =>
          have J2n : ∀ u, J2 n u ↔ T1 u := fun u => (ag2 n (Nat.lt_trans (Nat.lt_succ_self n) hB) u).trans
            ((ag1 n hA u).trans (j0n u))
          have J2n1 : ∀ u, J2 (n + 1) u ↔ T2 u := fun u => (ag2 (n + 1) hB u).trans
            ((ag1 (n + 1) (Nat.lt_succ_self _) u).trans (j0n1 u))
          have J2t : ∀ u, J2 t u ↔ J t u := fun u => (ag2 t (Nat.lt_trans ht (Nat.lt_trans (Nat.lt_succ_self n) hB)) u).trans
            ((ag1 t (Nat.lt_trans ht hA) u).trans (j0lo t ht u))
          refine ⟨J2, fun i hi u => (ag2 i (Nat.lt_trans hi (Nat.lt_trans (Nat.lt_succ_self n) hB)) u).trans
              ((ag1 i (Nat.lt_trans hi hA) u).trans (j0lo i hi u)), ?_, ?_, ?_, ?_, sat2⟩
          · refine (guard d0 I K J2 t k _).2 (fun u hu h2 => ?_)
            show J2 n (args d0 u (range' 0 k)) ∨ J2 (n + 1) (args d0 u (range' 0 k))
            rw [rng u hu]
            exact (c u ⟨(J2t u).1 h2, hu⟩).elim (fun h => Or.inl ((J2n u).2 h)) (fun h => Or.inr ((J2n1 u).2 h))
          · refine (guard d0 I K J2 n k _).2 (fun u hu h2 => ?_)
            show J2 t (args d0 u (range' 0 k))
            rw [rng u hu]
            exact (J2t u).2 (s1 u ((J2n u).1 h2)).1
          · refine (guard d0 I K J2 (n + 1) k _).2 (fun u hu h2 => ?_)
            show J2 t (args d0 u (range' 0 k))
            rw [rng u hu]
            exact (J2t u).2 (s2 u ((J2n1 u).1 h2)).1
          · exact (sat_congrJ d0 I _ _ sa J2 J1 ag2 []).2 sat1
    · intro ⟨J', ag, cov, sub1, sub2, sat1, sat2⟩
      have hJt : ∀ u, J' t u ↔ J t u := ag t ht
      refine ⟨Jk J' n k, Jk J' (n + 1) k, fun u ⟨h, hu⟩ => ?_, fun u ⟨h, hu⟩ => ?_, fun u ⟨h, hu⟩ => ?_,
        (tau_ok K φ k n (n + 2) w1 hA J').2 ⟨J', fun _ _ _ => Iff.rfl, sat1⟩,
        (tau_ok K ψ k (n + 1) _ w2 hB J').2 ⟨J', fun _ _ _ => Iff.rfl, sat2⟩⟩
      · have := (guard d0 I K J' t k _).1 cov u hu ((hJt u).2 h)
        have this' : J' n (args d0 u (range' 0 k)) ∨ J' (n + 1) (args d0 u (range' 0 k)) := this
        rw [rng u hu] at this'
        exact this'.elim (fun h => Or.inl ⟨h, hu⟩) (fun h => Or.inr ⟨h, hu⟩)
      · have := (guard d0 I K J' n k _).1 sub1 u hu h
        have this' : J' t (args d0 u (range' 0 k)) := this
        rw [rng u hu] at this'
        exact ⟨(hJt u).1 this', hu⟩
      · have := (guard d0 I K J' (n + 1) k _).1 sub2 u hu h
        have this' : J' t (args d0 u (range' 0 k)) := this
        rw [rng u hu] at this'
        exact ⟨(hJt u).1 this', hu⟩
  | .ex φ, k, t, n, w, ht, J => by
    have hS : n < n + 1 := Nat.lt_succ_self n
    have rng : ∀ u, len u = k → args d0 u (range' 0 k) = u := fun u hu => by rw [← hu, args_all]
    have rng1 : ∀ u x, len u = k → args d0 (u ++ [x]) (range' 0 (k + 1)) = u ++ [x] := fun u x hu => by
      rw [← hu, ← len_snoc, args_all]
    have rngi : ∀ u x, len u = k → args d0 (u ++ [x]) (range' 0 k) = u := fun u x hu => by rw [← hu, args_init]
    constructor
    · intro ⟨F, hF⟩
      let T' : Team D := fun u' => ∃ u, Jk J t k u ∧ u' = u ++ [F u]
      let J0 := updJ J n T'
      have j0n : ∀ u, J0 n u ↔ T' u := fun u => updJ_eq _ _ _ u
      have j0lo : ∀ i, i < n → ∀ u, J0 i u ↔ J i u := fun i hi u => updJ_ne _ _ (fun (e : i = n) => by rw [e] at hi; exact Nat.lt_irrefl n hi) u
      have hF' : TS d0 I (Jk J0 n (k + 1)) φ := (ts_congr d0 I φ _ _ (fun u' => ⟨fun h => ⟨(j0n u').2 h,
          match h with
          | ⟨u, ⟨_, hu⟩, e⟩ => by rw [e, len_snoc, hu]⟩, fun ⟨h, _⟩ => (j0n u').1 h⟩)).1
        ((ts_congr d0 I φ _ _ (fun _ => Iff.rfl)).1 hF)
      match (tau_ok K φ (k + 1) n (n + 1) w hS J0).1 hF' with
      | ⟨J1, ag1, sat1⟩ =>
        have J1n : ∀ u, J1 n u ↔ T' u := fun u => (ag1 n hS u).trans (j0n u)
        have J1t : ∀ u, J1 t u ↔ J t u := fun u => (ag1 t (Nat.lt_trans ht hS) u).trans (j0lo t ht u)
        refine ⟨J1, fun i hi u => (ag1 i (Nat.lt_trans hi hS) u).trans (j0lo i hi u), ?_, ?_, sat1⟩
        · refine (guard d0 I K J1 t k _).2 (fun u hu h1 => ⟨F u, ?_⟩)
          show J1 n (args d0 (u ++ [F u]) (range' 0 (k + 1)))
          rw [rng1 u (F u) hu]
          exact (J1n _).2 ⟨u, ⟨(J1t u).1 h1, hu⟩, rfl⟩
        · refine (guard d0 I K J1 n (k + 1) _).2 (fun u' hu' h1 => ?_)
          match (J1n u').1 h1 with
          | ⟨u, ⟨hj, hu⟩, e⟩ =>
            show J1 t (args d0 u' (range' 0 k))
            rw [e, rngi u (F u) hu]
            exact (J1t u).2 hj
    · intro ⟨J', ag, tot, sub, sat1⟩
      have hJt : ∀ u, J' t u ↔ J t u := ag t ht
      let F : List D → D := fun u => K.ch (fun x => (∃ y, J' n (u ++ [y])) → J' n (u ++ [x]))
        ((K.lem (∃ y, J' n (u ++ [y]))).elim (fun ⟨y, hy⟩ => ⟨y, fun _ => hy⟩) (fun hn => ⟨d0, fun h => absurd h hn⟩))
      have hFs : ∀ u, (∃ y, J' n (u ++ [y])) → J' n (u ++ [F u]) := fun u =>
        K.ch_spec (fun x => (∃ y, J' n (u ++ [y])) → J' n (u ++ [x])) _
      refine ⟨F, ts_down d0 I φ (Jk J' n (k + 1)) _ (fun u' ⟨u, ⟨hj, hu⟩, e⟩ => ?_)
        ((tau_ok K φ (k + 1) n (n + 1) w hS J').2 ⟨J', fun _ _ _ => Iff.rfl, sat1⟩)⟩
      have := (guard d0 I K J' t k _).1 tot u hu ((hJt u).2 hj)
      match this with
      | ⟨y, hy⟩ =>
        have hy' : J' n (args d0 (u ++ [y]) (range' 0 (k + 1))) := hy
        rw [rng1 u y hu] at hy'
        rw [e]
        exact ⟨hFs u ⟨y, hy'⟩, by rw [len_snoc, hu]⟩
  | .all φ, k, t, n, w, ht, J => by
    have hS : n < n + 1 := Nat.lt_succ_self n
    have rng1 : ∀ u x, len u = k → args d0 (u ++ [x]) (range' 0 (k + 1)) = u ++ [x] := fun u x hu => by
      rw [← hu, ← len_snoc, args_all]
    have rngi : ∀ u x, len u = k → args d0 (u ++ [x]) (range' 0 k) = u := fun u x hu => by rw [← hu, args_init]
    let T' : Team D := fun u' => ∃ u x, Jk J t k u ∧ u' = u ++ [x]
    -- the clause, read on tuples
    have eqv_iff : ∀ J' : SVal D, (∀ u, J' t u ↔ J t u) →
        (sat d0 I J' [] (allK (k + 1) (.and (imp' (tv n (k + 1)) (tv t k)) (imp' (tv t k) (tv n (k + 1)))))
          ↔ ∀ u x, len u = k → (J' n (u ++ [x]) ↔ J t u)) := by
      intro J' hJt
      refine (sat_allK d0 I J' _ (k + 1) []).trans ⟨fun h u x hu => ?_, fun h u' hu' => ?_⟩
      · have := h (u ++ [x]) (by rw [len_snoc, hu])
        have a := (sat_imp' d0 I K J' _ _ _).1 this.1
        have b := (sat_imp' d0 I K J' _ _ _).1 this.2
        constructor
        · intro hn
          have := a (show J' n (args d0 ([] ++ (u ++ [x])) (range' 0 (k + 1))) by
            show J' n (args d0 (u ++ [x]) (range' 0 (k + 1))); rw [rng1 u x hu]; exact hn)
          have this' : J' t (args d0 (u ++ [x]) (range' 0 k)) := this
          rw [rngi u x hu] at this'
          exact (hJt u).1 this'
        · intro hj
          have := b (show J' t (args d0 ([] ++ (u ++ [x])) (range' 0 k)) by
            show J' t (args d0 (u ++ [x]) (range' 0 k)); rw [rngi u x hu]; exact (hJt u).2 hj)
          have this' : J' n (args d0 (u ++ [x]) (range' 0 (k + 1))) := this
          rw [rng1 u x hu] at this'
          exact this'
      · match snoc_dec u' k hu' with
        | ⟨u, x, e, hu⟩ =>
          show sat d0 I J' ([] ++ u') _
          rw [show ([] : List D) ++ u' = u ++ [x] from e]
          refine ⟨(sat_imp' d0 I K J' _ _ _).2 (fun hn => ?_), (sat_imp' d0 I K J' _ _ _).2 (fun hj => ?_)⟩
          · have hn' : J' n (args d0 (u ++ [x]) (range' 0 (k + 1))) := hn
            rw [rng1 u x hu] at hn'
            show J' t (args d0 (u ++ [x]) (range' 0 k))
            rw [rngi u x hu]
            exact (hJt u).2 ((h u x hu).1 hn')
          · have hj' : J' t (args d0 (u ++ [x]) (range' 0 k)) := hj
            rw [rngi u x hu] at hj'
            show J' n (args d0 (u ++ [x]) (range' 0 (k + 1)))
            rw [rng1 u x hu]
            exact (h u x hu).2 ((hJt u).1 hj')
    constructor
    · intro hT
      let J0 := updJ J n T'
      have j0n : ∀ u, J0 n u ↔ T' u := fun u => updJ_eq _ _ _ u
      have j0lo : ∀ i, i < n → ∀ u, J0 i u ↔ J i u := fun i hi u => updJ_ne _ _ (fun (e : i = n) => by rw [e] at hi; exact Nat.lt_irrefl n hi) u
      have hT' : TS d0 I (Jk J0 n (k + 1)) φ := (ts_congr d0 I φ _ _ (fun u' => ⟨fun h => ⟨(j0n u').2 h,
          match h with
          | ⟨u, _, ⟨_, hu⟩, e⟩ => by rw [e, len_snoc, hu]⟩, fun ⟨h, _⟩ => (j0n u').1 h⟩)).1
        ((ts_congr d0 I φ _ _ (fun _ => Iff.rfl)).1 hT)
      match (tau_ok K φ (k + 1) n (n + 1) w hS J0).1 hT' with
      | ⟨J1, ag1, sat1⟩ =>
        have J1n : ∀ u, J1 n u ↔ T' u := fun u => (ag1 n hS u).trans (j0n u)
        have J1t : ∀ u, J1 t u ↔ J t u := fun u => (ag1 t (Nat.lt_trans ht hS) u).trans (j0lo t ht u)
        refine ⟨J1, fun i hi u => (ag1 i (Nat.lt_trans hi hS) u).trans (j0lo i hi u), (eqv_iff J1 J1t).2
          (fun u x hu => ⟨fun h => ?_, fun h => (J1n _).2 ⟨u, x, ⟨h, hu⟩, rfl⟩⟩), sat1⟩
        match (J1n _).1 h with
        | ⟨u2, x2, ⟨hj, _⟩, e⟩ =>
          have := snoc_inj u u2 x x2 e
          rw [this.1]; exact hj
    · intro ⟨J', ag, heqv, sat1⟩
      have hJt : ∀ u, J' t u ↔ J t u := ag t ht
      have h := (eqv_iff J' hJt).1 heqv
      have hφ := (tau_ok K φ (k + 1) n (n + 1) w hS J').2 ⟨J', fun _ _ _ => Iff.rfl, sat1⟩
      refine (ts_congr d0 I φ _ _ (fun u' => ⟨fun ⟨hn, hl⟩ => ?_, fun ⟨u, x, ⟨hj, hu⟩, e⟩ => ?_⟩)).1 hφ
      · match snoc_dec u' k hl with
        | ⟨u, x, e, hu⟩ => exact ⟨u, x, ⟨(h u x hu).1 (e ▸ hn), hu⟩, e⟩
      · rw [e]; exact ⟨(h u x hu).2 hj, by rw [len_snoc, hu]⟩

/-- dependence logic → ESO, for sentences -/
theorem d_to_eso (K : Classical') (φ : DF) (hw : WFd φ 0) : DTrue d0 I φ ↔ ETrue d0 I (toESO φ) := by
  constructor
  · intro h
    let J0 : SVal D := fun _ u => u = []
    have hT : TS d0 I (Jk J0 0 0) φ := (ts_congr d0 I φ _ _ (fun u => ⟨fun e => ⟨e, by rw [e]; rfl⟩,
      fun ⟨e, _⟩ => e⟩)).1 h
    match (tau_ok d0 I K φ 0 0 1 hw (Nat.succ_pos 0) J0).1 hT with
    | ⟨J', ag, s⟩ => exact ⟨J', (ag 0 (Nat.succ_pos 0) []).2 rfl, s⟩
  · intro ⟨J, h0, s⟩
    have := (tau_ok d0 I K φ 0 0 1 hw (Nat.succ_pos 0) J).2 ⟨J, fun _ _ _ => Iff.rfl, s⟩
    refine (ts_congr d0 I φ _ _ (fun u => ⟨fun ⟨_, hl⟩ => ?_, fun e => ⟨by rw [e]; exact h0, by rw [e]; rfl⟩⟩)).1 this
    cases u with
    | nil => rfl
    | cons _ _ => exact Nat.noConfusion hl

end DE

end Found

#print axioms Found.DE.args_seg
#print axioms Found.DE.snoc_dec
#print axioms Found.DE.tau_mono
#print axioms Found.DE.tau_sb
#print axioms Found.DE.sat_allK
#print axioms Found.DE.guard
#print axioms Found.DE.sat_eqs
#print axioms Found.DE.ts_down
#print axioms Found.DE.guard_case
#print axioms Found.DE.dep_case
#print axioms Found.DE.tau_ok
#print axioms Found.DE.d_to_eso
#print axioms Found.DE.snoc_inj
#print axioms Found.DE.updJ_eq
#print axioms Found.DE.updJ_ne
#print axioms Found.DE.app_dec
#print axioms Found.DE.addc
#print axioms Found.DE.len_snoc
#print axioms Found.DE.ts_congr
#print axioms Found.DE.app_assoc''
#print axioms Found.DE.app_nil'
#print axioms Found.DE.len_app
#print axioms Found.DE.get_app_l
#print axioms Found.DE.get_app_r
#print axioms Found.DE.args_all
#print axioms Found.DE.args_init
#print axioms Found.DE.args_second
#print axioms Found.DE.sb_allK
#print axioms Found.DE.sb_eqs
#print axioms Found.DE.sat_imp'
#print axioms Found.DE.ag_trans
#print axioms Found.DE.jk_congr
