/-
  Line dependence logic ↔ ESO, part 9. found/DepE9 — one-element domains
  and the theorem.  On a one-element domain a relation variable is one truth
  value per arity, so ESO is a finite disjunction over consistent truth
  vectors of first-order sentences, which dependence logic expresses
  flatly (phi1).  The uniform translation
      eso2d θ = (∀x∀y x = y ∧ φ₁) ∨ (∃x∃y x ≠ y ∧ φ₂)
  satisfies ETrue θ ↔ DTrue (eso2d θ) on every structure (eso_to_d); with
  found/DepE2 (d_to_eso) this is Väänänen's theorem: dependence logic and
  existential second-order logic define the same classes of structures.

  Lean 4 core only, hand-written proofs, no axioms (classical point K).
-/
import found.DepE8

namespace Found

namespace DE

open CP

variable {D : Type} (d0 : D) (I : Nat → List D → Prop)

/-! ## truth values for the occurrences -/

def substB (β : Nat → Bool) : NF → Nat → NF × Nat
  | .svar _ _, c => (cond (β c) (.eq 0 0) (.neq 0 0), c + 1)
  | .nsvar _ _, c => (cond (β c) (.neq 0 0) (.eq 0 0), c + 1)
  | .and a b, c => (.and (substB β a c).1 (substB β b (substB β a c).2).1, (substB β b (substB β a c).2).2)
  | .or a b, c => (.or (substB β a c).1 (substB β b (substB β a c).2).1, (substB β b (substB β a c).2).2)
  | .rel r is, c => (.rel r is, c)
  | .nrel r is, c => (.nrel r is, c)
  | .eq i j, c => (.eq i j, c)
  | .neq i j, c => (.neq i j, c)
  | .ex φ, c => (.ex φ, c)
  | .all φ, c => (.all φ, c)

theorem substB_cnt (β : Nat → Bool) : (M : NF) → (c : Nat) → (substB β M c).2 = c + len (occ M)
  | .svar _ _, _ => rfl
  | .nsvar _ _, _ => rfl
  | .and a b, c => by
    show (substB β b (substB β a c).2).2 = c + len (occ a ++ occ b)
    rw [substB_cnt β b, substB_cnt β a, len_app, Nat.add_assoc]
  | .or a b, c => by
    show (substB β b (substB β a c).2).2 = c + len (occ a ++ occ b)
    rw [substB_cnt β b, substB_cnt β a, len_app, Nat.add_assoc]
  | .rel _ _, _ => rfl
  | .nrel _ _, _ => rfl
  | .eq _ _, _ => rfl
  | .neq _ _, _ => rfl
  | .ex _, _ => rfl
  | .all _, _ => rfl

theorem substB_ok (J J' : SVal D) (x : List D) (β : Nat → Bool) : (M : NF) → QF M → (c : Nat) →
    (∀ j, j < len (occ M) → (β (c + j) = true ↔ J (nthP (occ M) j).1 (args d0 x (nthP (occ M) j).2))) →
    (semN d0 I J' x (substB β M c).1 ↔ semN d0 I J x M)
  | .svar _ _, _, c, h => by
    have := h 0 (Nat.succ_pos 0)
    rw [Nat.add_zero] at this
    show semN d0 I J' x (cond (β c) (.eq 0 0) (.neq 0 0)) ↔ _
    cases hb : β c with
    | true => exact ⟨fun _ => this.1 hb, fun _ => rfl⟩
    | false => exact ⟨fun hn => absurd rfl hn, fun hj => by rw [this.2 hj] at hb; exact Bool.noConfusion hb⟩
  | .nsvar _ _, _, c, h => by
    have := h 0 (Nat.succ_pos 0)
    rw [Nat.add_zero] at this
    show semN d0 I J' x (cond (β c) (.neq 0 0) (.eq 0 0)) ↔ _
    cases hb : β c with
    | true => exact ⟨fun hn => absurd rfl hn, fun hn => absurd (this.1 hb) hn⟩
    | false => exact ⟨fun _ hj => by rw [this.2 hj] at hb; exact Bool.noConfusion hb, fun _ => rfl⟩
  | .and a b, ⟨qa, qb⟩, c, h => by
    have ha : ∀ j, j < len (occ a) → (β (c + j) = true ↔ J (nthP (occ a) j).1 (args d0 x (nthP (occ a) j).2)) := fun j hj => by
      have := h j (by show j < len (occ a ++ occ b); rw [len_app]; exact Nat.lt_of_lt_of_le hj (Nat.le_add_right _ _))
      have e' : nthP (occ (.and a b)) j = nthP (occ a) j := nthP_app_l (occ a) (occ b) j hj
      rw [e'] at this; exact this
    have hb : ∀ j, j < len (occ b) → (β ((substB β a c).2 + j) = true ↔ J (nthP (occ b) j).1 (args d0 x (nthP (occ b) j).2)) := fun j hj => by
      have := h (len (occ a) + j) (by show _ < len (occ a ++ occ b); rw [len_app]; exact Nat.add_lt_add_left hj _)
      have e' : nthP (occ (.and a b)) (len (occ a) + j) = nthP (occ b) j := nthP_app_r (occ a) (occ b) j
      rw [e', ← Nat.add_assoc] at this
      rw [substB_cnt]; exact this
    exact ⟨fun ⟨x1, x2⟩ => ⟨(substB_ok J J' x β a qa c ha).1 x1, (substB_ok J J' x β b qb _ hb).1 x2⟩,
      fun ⟨x1, x2⟩ => ⟨(substB_ok J J' x β a qa c ha).2 x1, (substB_ok J J' x β b qb _ hb).2 x2⟩⟩
  | .or a b, ⟨qa, qb⟩, c, h => by
    have ha : ∀ j, j < len (occ a) → (β (c + j) = true ↔ J (nthP (occ a) j).1 (args d0 x (nthP (occ a) j).2)) := fun j hj => by
      have := h j (by show j < len (occ a ++ occ b); rw [len_app]; exact Nat.lt_of_lt_of_le hj (Nat.le_add_right _ _))
      have e' : nthP (occ (.or a b)) j = nthP (occ a) j := nthP_app_l (occ a) (occ b) j hj
      rw [e'] at this; exact this
    have hb : ∀ j, j < len (occ b) → (β ((substB β a c).2 + j) = true ↔ J (nthP (occ b) j).1 (args d0 x (nthP (occ b) j).2)) := fun j hj => by
      have := h (len (occ a) + j) (by show _ < len (occ a ++ occ b); rw [len_app]; exact Nat.add_lt_add_left hj _)
      have e' : nthP (occ (.or a b)) (len (occ a) + j) = nthP (occ b) j := nthP_app_r (occ a) (occ b) j
      rw [e', ← Nat.add_assoc] at this
      rw [substB_cnt]; exact this
    exact ⟨fun hh => hh.elim (fun x1 => Or.inl ((substB_ok J J' x β a qa c ha).1 x1)) (fun x2 => Or.inr ((substB_ok J J' x β b qb _ hb).1 x2)),
      fun hh => hh.elim (fun x1 => Or.inl ((substB_ok J J' x β a qa c ha).2 x1)) (fun x2 => Or.inr ((substB_ok J J' x β b qb _ hb).2 x2))⟩
  | .rel _ _, _, _, _ => Iff.rfl
  | .nrel _ _, _, _, _ => Iff.rfl
  | .eq _ _, _, _, _ => Iff.rfl
  | .neq _ _, _, _, _ => Iff.rfl

theorem substB_noS (β : Nat → Bool) : (M : NF) → QF M → (c : Nat) → NoS (substB β M c).1
  | .svar _ _, _, c => by show NoS (cond (β c) _ _); cases β c <;> exact trivial
  | .nsvar _ _, _, c => by show NoS (cond (β c) _ _); cases β c <;> exact trivial
  | .and a b, ⟨qa, qb⟩, c => ⟨substB_noS β a qa c, substB_noS β b qb _⟩
  | .or a b, ⟨qa, qb⟩, c => ⟨substB_noS β a qa c, substB_noS β b qb _⟩
  | .rel _ _, _, _ => trivial
  | .nrel _ _, _, _ => trivial
  | .eq _ _, _, _ => trivial
  | .neq _ _, _, _ => trivial

/-! ## prefixes of NF formulas -/

def pfxN : List Bool → NF → NF
  | [], M => M
  | true :: p, M => .all (pfxN p M)
  | false :: p, M => .ex (pfxN p M)

theorem toD_pfx : (p : List Bool) → (M : NF) → toD (pfxN p M) = prefixD p (toD M)
  | [], _ => rfl
  | true :: p, M => congrArg DF.all (toD_pfx p M)
  | false :: p, M => congrArg DF.ex (toD_pfx p M)

theorem sem_pfx (J : SVal D) (M : NF) : (p : List Bool) → (e : List D) →
    (semN d0 I J e (pfxN p M) ↔ QP p e (fun e' => semN d0 I J e' M))
  | [], _ => Iff.rfl
  | true :: p, _ => ⟨fun h a => (sem_pfx J M p _).1 (h a), fun h a => (sem_pfx J M p _).2 (h a)⟩
  | false :: p, _ => ⟨fun ⟨a, h⟩ => ⟨a, (sem_pfx J M p _).1 h⟩, fun ⟨a, h⟩ => ⟨a, (sem_pfx J M p _).2 h⟩⟩

theorem nos_pfx : (p : List Bool) → (M : NF) → NoS M → NoS (pfxN p M)
  | [], _, h => h
  | true :: p, M, h => nos_pfx p M h
  | false :: p, M, h => nos_pfx p M h

theorem qp_iff (P P' : List D → Prop) (h : ∀ e, P e ↔ P' e) : (p : List Bool) → (e : List D) → (QP p e P ↔ QP p e P')
  | [], e => h e
  | true :: p, _ => ⟨fun s a => (qp_iff P P' h p _).1 (s a), fun s a => (qp_iff P P' h p _).2 (s a)⟩
  | false :: p, _ => ⟨fun ⟨a, s⟩ => ⟨a, (qp_iff P P' h p _).1 s⟩, fun ⟨a, s⟩ => ⟨a, (qp_iff P P' h p _).2 s⟩⟩

/-! ## Boolean vectors -/

def nthBo : List Bool → Nat → Bool
  | [], _ => false
  | b :: _, 0 => b
  | _ :: l, i + 1 => nthBo l i

def vecB (f : Nat → Bool) (i : Nat) : Nat → List Bool
  | 0 => []
  | q + 1 => f i :: vecB f (i + 1) q

theorem nth_vecB (f : Nat → Bool) : (q i j : Nat) → j < q → nthBo (vecB f i q) j = f (i + j)
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, _, 0, _ => rfl
  | q + 1, i, j + 1, h => by
    show nthBo (vecB f (i + 1) q) j = f (i + (j + 1))
    rw [nth_vecB f q (i + 1) j (Nat.lt_of_succ_lt_succ h), Nat.add_right_comm, Nat.add_assoc]

def allBV : Nat → List (List Bool)
  | 0 => [[]]
  | q + 1 => (allBV q).map (false :: ·) ++ (allBV q).map (true :: ·)

inductive MemB (x : List Bool) : List (List Bool) → Prop where
  | head (l : List (List Bool)) : MemB x (x :: l)
  | tail (y : List Bool) {l : List (List Bool)} : MemB x l → MemB x (y :: l)

theorem memB_map (b : Bool) {x : List Bool} : {l : List (List Bool)} → MemB x l → MemB (b :: x) (l.map (b :: ·))
  | _, .head _ => .head _
  | _, .tail _ m => .tail _ (memB_map b m)

theorem memB_app_l {x : List Bool} : {a : List (List Bool)} → (b : List (List Bool)) → MemB x a → MemB x (a ++ b)
  | _, _, .head _ => .head _
  | _, b, .tail _ m => .tail _ (memB_app_l b m)

theorem memB_app_r {x : List Bool} : (a : List (List Bool)) → {b : List (List Bool)} → MemB x b → MemB x (a ++ b)
  | [], _, m => m
  | _ :: a, _, m => .tail _ (memB_app_r a m)

theorem memB_all : (q : Nat) → (x : List Bool) → len x = q → MemB x (allBV q)
  | 0, [], _ => .head _
  | 0, _ :: _, h => Nat.noConfusion h
  | _ + 1, [], h => Nat.noConfusion h
  | q + 1, false :: x, h => memB_app_l _ (memB_map false (memB_all q x (Nat.succ.inj h)))
  | q + 1, true :: x, h => memB_app_r _ (memB_map true (memB_all q x (Nat.succ.inj h)))

theorem len_vecB (f : Nat → Bool) : (q i : Nat) → len (vecB f i q) = q
  | 0, _ => rfl
  | q + 1, i => congrArg (· + 1) (len_vecB f q (i + 1))

/-! ## consistency of a truth vector -/

def allI (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => allI f n && f n

theorem allI_t (f : Nat → Bool) : (n : Nat) → allI f n = true → ∀ i, i < n → f i = true
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h, i, hi => (le_cases' (Nat.le_of_lt_succ hi)).elim (fun e => e ▸ (andB_t h).2)
      (fun hl => allI_t f n (andB_t h).1 i hl)

theorem t_allI (f : Nat → Bool) : (n : Nat) → (∀ i, i < n → f i = true) → allI f n = true
  | 0, _ => rfl
  | n + 1, h => by
    show (allI f n && f n) = true
    rw [t_allI f n (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self n))), h n (Nat.lt_succ_self n)]; rfl

def beqB : Bool → Bool → Bool
  | true, true => true
  | false, false => true
  | true, false => false
  | false, true => false

theorem beqB_t : (a b : Bool) → beqB a b = true → a = b
  | true, true, _ => rfl
  | false, false, _ => rfl
  | true, false, h => Bool.noConfusion h
  | false, true, h => Bool.noConfusion h

theorem beqB_self : (a : Bool) → beqB a a = true
  | true => rfl
  | false => rfl

def consB (M : NF) (β : List Bool) : Bool :=
  allI (fun o => allI (fun o' =>
    !(beqN (iO M o) (iO M o') && beqN (len (isO M o)) (len (isO M o'))) || beqB (nthBo β o) (nthBo β o')) (qO M)) (qO M)

theorem consB_t (M : NF) (β : List Bool) (h : consB M β = true) (o o' : Nat) (ho : o < qO M) (ho' : o' < qO M)
    (ei : iO M o = iO M o') (el : len (isO M o) = len (isO M o')) : nthBo β o = nthBo β o' := by
  have := allI_t _ _ (allI_t _ _ h o ho) o' ho'
  rw [ei, el, beqN_self, beqN_self] at this
  exact beqB_t _ _ this

theorem t_consB (M : NF) (β : List Bool)
    (h : ∀ o o', o < qO M → o' < qO M → iO M o = iO M o' → len (isO M o) = len (isO M o') → nthBo β o = nthBo β o') :
    consB M β = true :=
  t_allI _ _ (fun o ho => t_allI _ _ (fun o' ho' => by
    cases e1 : beqN (iO M o) (iO M o') with
    | false => rfl
    | true =>
      cases e2 : beqN (len (isO M o)) (len (isO M o')) with
      | false => rfl
      | true =>
        show (!(true && true) || beqB (nthBo β o) (nthBo β o')) = true
        rw [h o o' ho ho' (beqN_t _ _ e1) (beqN_t _ _ e2), beqB_self]; rfl))

/-! ## one-element domains -/

theorem lists_eq (hD : ∀ a b : D, a = b) : (u v : List D) → len u = len v → u = v
  | [], [], _ => rfl
  | [], _ :: _, h => Nat.noConfusion h
  | _ :: _, [], h => Nat.noConfusion h
  | a :: u, b :: v, h => by rw [hD a b, lists_eq hD u v (Nat.succ.inj h)]

theorem one_elem (K : Classical') (hD : ∀ a b : D, a = b) (p : List Bool) (M : NF) (hq : QF M) :
    (∃ J : SVal D, QP p [] (fun v => semN d0 I J v M)) ↔
      ∃ β, MemB β (allBV (qO M)) ∧ consB M β = true ∧
        QP p [] (fun v => semN d0 I (fun _ _ => True) v (substB (nthBo β) M 0).1) := by
  constructor
  · intro ⟨J, h⟩
    let f : Nat → Bool := fun o => dec K (J (iO M o) (args d0 [] (isO M o)))
    let β := vecB f 0 (qO M)
    have hβ : ∀ o, o < qO M → nthBo β o = f o := fun o ho => by rw [nth_vecB f _ 0 o ho, Nat.zero_add]
    have argsE : ∀ x o, args d0 x (isO M o) = args d0 [] (isO M o) := fun x o =>
      lists_eq hD _ _ (by rw [len_args', len_args'])
    refine ⟨β, memB_all _ β (len_vecB _ _ _), t_consB M β (fun o o' ho ho' ei el => by
      rw [hβ o ho, hβ o' ho']
      show dec K (J (iO M o) (args d0 [] (isO M o))) = dec K (J (iO M o') (args d0 [] (isO M o')))
      rw [ei, lists_eq hD (args d0 [] (isO M o)) (args d0 [] (isO M o')) (by rw [len_args', len_args', el])]), ?_⟩
    refine (qp_iff _ _ (fun x => substB_ok d0 I J _ x (nthBo β) M hq 0 (fun j hj => ?_)) p []).2 h
    rw [Nat.zero_add, hβ j hj]
    show dec K (J (iO M j) (args d0 [] (isO M j))) = true ↔ J (iO M j) (args d0 x (isO M j))
    rw [argsE x j]
    exact dec_spec K _
  · intro ⟨β, _, hc, h⟩
    let J : SVal D := fun i u => ∃ o, o < qO M ∧ iO M o = i ∧ len (isO M o) = len u ∧ nthBo β o = true
    refine ⟨J, (qp_iff _ _ (fun x => substB_ok d0 I J _ x (nthBo β) M hq 0 (fun j hj => ?_)) p []).1 h⟩
    rw [Nat.zero_add]
    exact ⟨fun hb => ⟨j, hj, rfl, (len_args' d0 x _).symm, hb⟩,
      fun ⟨o', ho', ei, el, hb⟩ => by
        rw [← consB_t M β hc o' j ho' hj ei (by rw [el, len_args']; rfl)]; exact hb⟩

/-! ## the sentences -/

def orL : List DF → DF
  | [] => .neq 0 0
  | φ :: l => .or φ (orL l)

def phi1 (p : List Bool) (M : NF) : DF :=
  orL ((allBV (qO M)).map (fun β => cond (consB M β) (toD (pfxN p (substB (nthBo β) M 0).1)) (.neq 0 0)))

theorem ts_empty : (φ : DF) → TS d0 I (fun _ => False) φ
  | .rel _ _ => fun _ h => h.elim
  | .nrel _ _ => fun _ h => h.elim
  | .eq _ _ => fun _ h => h.elim
  | .neq _ _ => fun _ h => h.elim
  | .dep _ _ => fun _ _ h => h.elim
  | .and φ ψ => ⟨ts_empty φ, ts_empty ψ⟩
  | .or φ ψ => ⟨fun _ => False, fun _ => False, fun _ h => h.elim, fun _ h => h, fun _ h => h, ts_empty φ, ts_empty ψ⟩
  | .ex φ => ⟨fun _ => d0, (ts_congr d0 I φ _ _ (fun _ => ⟨fun ⟨_, h, _⟩ => h.elim, fun h => h.elim⟩)).2 (ts_empty φ)⟩
  | .all φ => (ts_congr d0 I φ _ _ (fun _ => ⟨fun ⟨_, _, h, _⟩ => h.elim, fun h => h.elim⟩)).2 (ts_empty φ)

theorem dtrue_or (φ ψ : DF) : DTrue d0 I (.or φ ψ) ↔ DTrue d0 I φ ∨ DTrue d0 I ψ := by
  constructor
  · intro ⟨T1, T2, c, s1, s2, a, b⟩
    exact (c [] rfl).elim
      (fun h1 => Or.inl ((ts_congr d0 I φ _ _ (fun u => ⟨fun h => s1 u h, fun e => by rw [e]; exact h1⟩)).1 a))
      (fun h2 => Or.inr ((ts_congr d0 I ψ _ _ (fun u => ⟨fun h => s2 u h, fun e => by rw [e]; exact h2⟩)).1 b))
  · intro h
    exact h.elim (fun a => ⟨fun u => u = [], fun _ => False, fun _ e => Or.inl e, fun _ e => e, fun _ h => h.elim, a, ts_empty d0 I ψ⟩)
      (fun b => ⟨fun _ => False, fun u => u = [], fun _ e => Or.inr e, fun _ h => h.elim, fun _ e => e, ts_empty d0 I φ, b⟩)

theorem dtrue_orL : (l : List DF) → DTrue d0 I (orL l) → ∃ φ, (∃ l1 l2, l = l1 ++ φ :: l2) ∧ DTrue d0 I φ
  | [], h => absurd (h [] rfl) (fun ne => ne rfl)
  | φ :: l, h => ((dtrue_or d0 I φ (orL l)).1 h).elim (fun a => ⟨φ, ⟨[], l, rfl⟩, a⟩)
      (fun b => match dtrue_orL l b with
        | ⟨ψ, ⟨l1, l2, e⟩, hψ⟩ => ⟨ψ, ⟨φ :: l1, l2, by rw [e]; rfl⟩, hψ⟩)

theorem orL_true (φ : DF) (h : DTrue d0 I φ) : (l1 l2 : List DF) → DTrue d0 I (orL (l1 ++ φ :: l2))
  | [], l2 => (dtrue_or d0 I φ (orL l2)).2 (Or.inl h)
  | ψ :: l1, l2 => (dtrue_or d0 I ψ _).2 (Or.inr (orL_true φ h l1 l2))

theorem map_mem {f : List Bool → DF} {β : List Bool} : {L : List (List Bool)} → MemB β L →
    ∃ l1 l2, L.map f = l1 ++ f β :: l2
  | _, .head l => ⟨[], l.map f, rfl⟩
  | _, .tail y m => match map_mem (f := f) m with
    | ⟨l1, l2, e⟩ => ⟨f y :: l1, l2, by show f y :: _ = _; rw [e]; rfl⟩

theorem map_split {f : List Bool → DF} {φ : DF} : (L : List (List Bool)) → (l1 l2 : List DF) → L.map f = l1 ++ φ :: l2 →
    ∃ β, MemB β L ∧ f β = φ
  | [], [], _, h => nomatch h
  | [], _ :: _, _, h => nomatch h
  | β :: L, [], _, h => ⟨β, .head L, (List.cons.inj h).1⟩
  | β :: L, _ :: l1, l2, h => match map_split L l1 l2 (List.cons.inj h).2 with
    | ⟨γ, m, e⟩ => ⟨γ, .tail β m, e⟩

theorem dtrue_flat (K : Classical') (N : NF) (hN : NoS N) : DTrue d0 I (toD N) ↔ semN d0 I (fun _ _ => True) [] N :=
  (flat d0 I K (fun _ _ => True) N hN _).trans ⟨fun h => h [] rfl, fun h u e => by rw [e]; exact h⟩

theorem phi1_ok (K : Classical') (p : List Bool) (M : NF) (hq : QF M) :
    DTrue d0 I (phi1 p M) ↔ ∃ β, MemB β (allBV (qO M)) ∧ consB M β = true ∧
      QP p [] (fun v => semN d0 I (fun _ _ => True) v (substB (nthBo β) M 0).1) := by
  have one : ∀ β, DTrue d0 I (toD (pfxN p (substB (nthBo β) M 0).1)) ↔
      QP p [] (fun v => semN d0 I (fun _ _ => True) v (substB (nthBo β) M 0).1) := fun β =>
    (dtrue_flat d0 I K _ (nos_pfx p _ (substB_noS _ M hq 0))).trans (sem_pfx d0 I _ _ p [])
  constructor
  · intro h
    match dtrue_orL d0 I _ h with
    | ⟨φ, ⟨l1, l2, e⟩, hφ⟩ =>
      match map_split _ l1 l2 e with
      | ⟨β, m, ef⟩ =>
        rw [← ef] at hφ
        cases hc : consB M β with
        | false => rw [hc] at hφ; exact absurd (hφ [] rfl) (fun ne => ne rfl)
        | true => rw [hc] at hφ; exact ⟨β, m, hc, (one β).1 hφ⟩
  · intro ⟨β, m, hc, hq'⟩
    match map_mem (f := fun β => cond (consB M β) (toD (pfxN p (substB (nthBo β) M 0).1)) (.neq 0 0)) m with
    | ⟨l1, l2, e⟩ =>
      show DTrue d0 I (orL _)
      rw [e]
      refine orL_true d0 I _ ?_ l1 l2
      show DTrue d0 I (cond (consB M β) _ _)
      rw [hc]
      exact (one β).2 hq'

/-! ## closed ESO sentences -/

def ScE : EF → Nat → Prop
  | .rel _ is, n => AllLt is n
  | .svar _ is, n => AllLt is n
  | .eq i j, n => i < n ∧ j < n
  | .neg φ, n => ScE φ n
  | .and φ ψ, n => ScE φ n ∧ ScE ψ n
  | .or φ ψ, n => ScE φ n ∧ ScE ψ n
  | .ex φ, n => ScE φ (n + 1)
  | .all φ, n => ScE φ (n + 1)

theorem sc_nnf : (θ : EF) → (n : Nat) → ScE θ n → (b : Bool) → ScN (nnf θ b) n
  | .rel _ _, _, h, true => h
  | .rel _ _, _, h, false => h
  | .svar _ _, _, h, true => h
  | .svar _ _, _, h, false => h
  | .eq _ _, _, h, true => h
  | .eq _ _, _, h, false => h
  | .neg φ, n, h, true => sc_nnf φ n h false
  | .neg φ, n, h, false => sc_nnf φ n h true
  | .and φ ψ, n, ⟨a, b⟩, true => ⟨sc_nnf φ n a true, sc_nnf ψ n b true⟩
  | .and φ ψ, n, ⟨a, b⟩, false => ⟨sc_nnf φ n a false, sc_nnf ψ n b false⟩
  | .or φ ψ, n, ⟨a, b⟩, true => ⟨sc_nnf φ n a true, sc_nnf ψ n b true⟩
  | .or φ ψ, n, ⟨a, b⟩, false => ⟨sc_nnf φ n a false, sc_nnf ψ n b false⟩
  | .ex φ, n, h, true => sc_nnf φ (n + 1) h true
  | .ex φ, n, h, false => sc_nnf φ (n + 1) h false
  | .all φ, n, h, true => sc_nnf φ (n + 1) h true
  | .all φ, n, h, false => sc_nnf φ (n + 1) h false

/-! ## the translation and the theorem -/

def allEqD : DF := .all (.all (.eq 0 1))
def someNeqD : DF := .ex (.ex (.neq 0 1))

def eso2d (θ : EF) : DF :=
  .or (.and allEqD (phi1 (pre (nnf θ true) 0).1 (pre (nnf θ true) 0).2))
      (.and someNeqD (phi2 (lenB (pre (nnf θ true) 0).1) (pre (nnf θ true) 0).2 (pre (nnf θ true) 0).1))

theorem dtrue_allEq : DTrue d0 I (allEqD : DF) ↔ ∀ a b : D, a = b :=
  ⟨fun h a b => h [a, b] ⟨[a], b, ⟨[], a, rfl, rfl⟩, rfl⟩,
   fun h _ ⟨_, b, ⟨_, a, e1, e2⟩, e⟩ => by rw [e, e2, e1]; exact h a b⟩

theorem dtrue_someNeq : DTrue d0 I (someNeqD : DF) ↔ ∃ a b : D, a ≠ b :=
  ⟨fun ⟨F1, F2, h⟩ => ⟨F1 [], F2 ([] ++ [F1 []]), h _ ⟨[] ++ [F1 []], ⟨[], rfl, rfl⟩, rfl⟩⟩,
   fun ⟨a, b, hne⟩ => ⟨fun _ => a, fun _ => b, fun _ ⟨_, ⟨_, e1, e2⟩, e⟩ => by rw [e, e2, e1]; exact hne⟩⟩

/-- ESO → dependence logic, uniformly in the structure -/
theorem eso_to_d (K : Classical') (θ : EF) (hc : ScE θ 0) : ETrue d0 I θ ↔ DTrue d0 I (eso2d θ) := by
  let N := nnf θ true
  let p := (pre N 0).1
  let M := (pre N 0).2
  have hN : ScN N 0 := sc_nnf θ 0 hc true
  have hq : QF M := pre_qf N 0
  have hsM : ScN M (lenB p) := by have := pre_sc N 0 hN; rw [Nat.zero_add] at this; exact this
  have E1 : ETrue d0 I θ ↔ ∃ J : SVal D, QP p [] (fun v => semN d0 I J v M) :=
    ⟨fun ⟨J, h⟩ => ⟨J, (pre_ok d0 I K J N [] hN).2 ((nnf_ok d0 I K J θ []).1.2 h)⟩,
     fun ⟨J, h⟩ => ⟨J, (nnf_ok d0 I K J θ []).1.1 ((pre_ok d0 I K J N [] hN).1 h)⟩⟩
  refine E1.trans (Iff.trans ?_ (dtrue_or d0 I _ _).symm)
  refine (K.lem (∀ a b : D, a = b)).elim (fun hD => ?_) (fun hD => ?_)
  · refine (one_elem d0 I K hD p M hq).trans ⟨fun h => Or.inl ⟨(dtrue_allEq d0 I).2 hD, (phi1_ok d0 I K p M hq).2 h⟩,
      fun h => h.elim (fun ⟨_, h1⟩ => (phi1_ok d0 I K p M hq).1 h1)
        (fun ⟨hn, _⟩ => match (dtrue_someNeq d0 I).1 hn with
          | ⟨a, b, ne⟩ => absurd (hD a b) ne)⟩
  · have ex2 : ∃ a b : D, a ≠ b := dne K _ (fun hn => hD (fun a b => dne K _ (fun ne => hn ⟨a, b, ne⟩)))
    match ex2 with
    | ⟨a, b, hab⟩ =>
      have hd1 : ∃ d1 : D, d1 ≠ d0 := (K.lem (a = d0)).elim
        (fun e => ⟨b, fun eb => hab (e.trans eb.symm)⟩) (fun ne => ⟨a, ne⟩)
      match hd1 with
      | ⟨d1, hne⟩ =>
        exact ⟨fun ⟨J, h⟩ => Or.inr ⟨(dtrue_someNeq d0 I).2 ex2, phi2_intro d0 I K d1 hne p M hq hsM J h⟩,
          fun h => h.elim (fun ⟨ha, _⟩ => absurd ((dtrue_allEq d0 I).1 ha) hD)
            (fun ⟨_, h2⟩ => phi2_elim d0 I K p M hq hsM h2)⟩

/-- Väänänen: dependence logic and existential second-order logic define the same classes of
  structures — every dependence sentence has an ESO sentence with the same models and conversely,
  uniformly in the structure (D, d0, I) -/
theorem vaananen (K : Classical') :
    (∀ φ : DF, WFd φ 0 → ∀ (D : Type) (d0 : D) (I : Nat → List D → Prop), DTrue d0 I φ ↔ ETrue d0 I (toESO φ)) ∧
    (∀ θ : EF, ScE θ 0 → ∀ (D : Type) (d0 : D) (I : Nat → List D → Prop), ETrue d0 I θ ↔ DTrue d0 I (eso2d θ)) :=
  ⟨fun φ hw _ d0 I => d_to_eso d0 I K φ hw, fun θ hc _ d0 I => eso_to_d d0 I K θ hc⟩

end DE

end Found

#print axioms Found.DE.substB_ok
#print axioms Found.DE.substB_noS
#print axioms Found.DE.sem_pfx
#print axioms Found.DE.one_elem
#print axioms Found.DE.dtrue_or
#print axioms Found.DE.dtrue_orL
#print axioms Found.DE.phi1_ok
#print axioms Found.DE.dtrue_allEq
#print axioms Found.DE.dtrue_someNeq
#print axioms Found.DE.eso_to_d
#print axioms Found.DE.vaananen
#print axioms Found.DE.substB_cnt
#print axioms Found.DE.toD_pfx
#print axioms Found.DE.nos_pfx
#print axioms Found.DE.qp_iff
#print axioms Found.DE.nth_vecB
#print axioms Found.DE.memB_map
#print axioms Found.DE.memB_app_l
#print axioms Found.DE.memB_app_r
#print axioms Found.DE.memB_all
#print axioms Found.DE.len_vecB
#print axioms Found.DE.allI_t
#print axioms Found.DE.t_allI
#print axioms Found.DE.beqB_t
#print axioms Found.DE.beqB_self
#print axioms Found.DE.consB_t
#print axioms Found.DE.t_consB
#print axioms Found.DE.lists_eq
#print axioms Found.DE.ts_empty
#print axioms Found.DE.orL_true
#print axioms Found.DE.map_mem
#print axioms Found.DE.map_split
#print axioms Found.DE.dtrue_flat
#print axioms Found.DE.sc_nnf
