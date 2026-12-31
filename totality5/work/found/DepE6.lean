/-
  Line dependence logic ↔ ESO, part 6. found/DepE6 — bookkeeping for ESO →
  D: the occurrences of relation variables in a quantifier-free matrix;
  replacing occurrence number c by the equation a_c = b_c (resp. a_c ≠ b_c)
  between two fresh positions preserves truth when each equation holds
  exactly when the relation holds at the occurrence's arguments (rep_ok);
  formulas for equal and different tuples; reading blocks of an extended
  tuple u ++ z₀ ++ … ++ z_{q−1} ++ g (get_zcat).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.DepE5

namespace Found

namespace DE

open CP

variable {D : Type} (d0 : D) (I : Nat → List D → Prop)

/-! ## occurrences and their replacement -/

def occ : NF → List (Nat × List Nat)
  | .svar i is => [(i, is)]
  | .nsvar i is => [(i, is)]
  | .and a b => occ a ++ occ b
  | .or a b => occ a ++ occ b
  | .rel _ _ => []
  | .nrel _ _ => []
  | .eq _ _ => []
  | .neq _ _ => []
  | .ex _ => []
  | .all _ => []

def nthP : List (Nat × List Nat) → Nat → Nat × List Nat
  | [], _ => (0, [])
  | x :: _, 0 => x
  | _ :: l, j + 1 => nthP l j

theorem nthP_app_l : (a b : List (Nat × List Nat)) → (j : Nat) → j < len a → nthP (a ++ b) j = nthP a j
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => rfl
  | _ :: a, b, j + 1, h => nthP_app_l a b j (Nat.lt_of_succ_lt_succ h)

theorem nthP_app_r : (a b : List (Nat × List Nat)) → (j : Nat) → nthP (a ++ b) (len a + j) = nthP b j
  | [], _, j => by show nthP _ (0 + j) = _; rw [Nat.zero_add]; rfl
  | x :: a, b, j => by
    show nthP (x :: (a ++ b)) (len a + 1 + j) = nthP b j
    rw [Nat.add_right_comm]
    exact nthP_app_r a b j

def rep (B : Nat) : NF → Nat → NF × Nat
  | .svar _ _, c => (.eq (B + 2 * c) (B + 2 * c + 1), c + 1)
  | .nsvar _ _, c => (.neq (B + 2 * c) (B + 2 * c + 1), c + 1)
  | .and a b, c => (.and (rep B a c).1 (rep B b (rep B a c).2).1, (rep B b (rep B a c).2).2)
  | .or a b, c => (.or (rep B a c).1 (rep B b (rep B a c).2).1, (rep B b (rep B a c).2).2)
  | .rel r is, c => (.rel r is, c)
  | .nrel r is, c => (.nrel r is, c)
  | .eq i j, c => (.eq i j, c)
  | .neq i j, c => (.neq i j, c)
  | .ex φ, c => (.ex φ, c)
  | .all φ, c => (.all φ, c)

theorem rep_cnt (B : Nat) : (M : NF) → (c : Nat) → (rep B M c).2 = c + len (occ M)
  | .svar _ _, _ => rfl
  | .nsvar _ _, _ => rfl
  | .and a b, c => by
    show (rep B b (rep B a c).2).2 = c + len (occ a ++ occ b)
    rw [rep_cnt B b, rep_cnt B a, len_app, Nat.add_assoc]
  | .or a b, c => by
    show (rep B b (rep B a c).2).2 = c + len (occ a ++ occ b)
    rw [rep_cnt B b, rep_cnt B a, len_app, Nat.add_assoc]
  | .rel _ _, _ => rfl
  | .nrel _ _, _ => rfl
  | .eq _ _, _ => rfl
  | .neq _ _, _ => rfl
  | .ex _, _ => rfl
  | .all _, _ => rfl

theorem rep_noS (B : Nat) : (M : NF) → QF M → (c : Nat) → NoS (rep B M c).1
  | .svar _ _, _, _ => trivial
  | .nsvar _ _, _, _ => trivial
  | .and a b, ⟨qa, qb⟩, c => ⟨rep_noS B a qa c, rep_noS B b qb _⟩
  | .or a b, ⟨qa, qb⟩, c => ⟨rep_noS B a qa c, rep_noS B b qb _⟩
  | .rel _ _, _, _ => trivial
  | .nrel _ _, _, _ => trivial
  | .eq _ _, _, _ => trivial
  | .neq _ _, _, _ => trivial

/-- the replacement is faithful when every equation tracks its relation -/
theorem rep_ok (J J' : SVal D) (x : List D) (B : Nat) : (M : NF) → QF M → (c : Nat) →
    (∀ j, j < len (occ M) → (get d0 x (B + 2 * (c + j)) = get d0 x (B + 2 * (c + j) + 1) ↔
      J (nthP (occ M) j).1 (args d0 x (nthP (occ M) j).2))) →
    (semN d0 I J' x (rep B M c).1 ↔ semN d0 I J x M)
  | .svar _ _, _, c, h => by
    have := h 0 (Nat.succ_pos 0)
    rw [Nat.add_zero] at this
    exact this
  | .nsvar _ _, _, c, h => by
    have := h 0 (Nat.succ_pos 0)
    rw [Nat.add_zero] at this
    exact ⟨fun ne e => ne (this.2 e), fun ne e => ne (this.1 e)⟩
  | .and a b, ⟨qa, qb⟩, c, h => by
    have ha : ∀ j, j < len (occ a) → (get d0 x (B + 2 * (c + j)) = get d0 x (B + 2 * (c + j) + 1) ↔
        J (nthP (occ a) j).1 (args d0 x (nthP (occ a) j).2)) := fun j hj => by
      have := h j (by show j < len (occ a ++ occ b); rw [len_app]; exact Nat.lt_of_lt_of_le hj (Nat.le_add_right _ _))
      have e := nthP_app_l (occ a) (occ b) j hj
      have e' : nthP (occ (.and a b)) j = nthP (occ a) j := e
      rw [e'] at this; exact this
    have hb : ∀ j, j < len (occ b) → (get d0 x (B + 2 * ((rep B a c).2 + j)) = get d0 x (B + 2 * ((rep B a c).2 + j) + 1) ↔
        J (nthP (occ b) j).1 (args d0 x (nthP (occ b) j).2)) := fun j hj => by
      have := h (len (occ a) + j) (by show _ < len (occ a ++ occ b); rw [len_app]; exact Nat.add_lt_add_left hj _)
      have e := nthP_app_r (occ a) (occ b) j
      have e' : nthP (occ (.and a b)) (len (occ a) + j) = nthP (occ b) j := e
      rw [e', ← Nat.add_assoc] at this
      rw [rep_cnt]; exact this
    exact ⟨fun ⟨x1, x2⟩ => ⟨(rep_ok J J' x B a qa c ha).1 x1, (rep_ok J J' x B b qb _ hb).1 x2⟩,
      fun ⟨x1, x2⟩ => ⟨(rep_ok J J' x B a qa c ha).2 x1, (rep_ok J J' x B b qb _ hb).2 x2⟩⟩
  | .or a b, ⟨qa, qb⟩, c, h => by
    have ha : ∀ j, j < len (occ a) → (get d0 x (B + 2 * (c + j)) = get d0 x (B + 2 * (c + j) + 1) ↔
        J (nthP (occ a) j).1 (args d0 x (nthP (occ a) j).2)) := fun j hj => by
      have := h j (by show j < len (occ a ++ occ b); rw [len_app]; exact Nat.lt_of_lt_of_le hj (Nat.le_add_right _ _))
      have e := nthP_app_l (occ a) (occ b) j hj
      have e' : nthP (occ (.or a b)) j = nthP (occ a) j := e
      rw [e'] at this; exact this
    have hb : ∀ j, j < len (occ b) → (get d0 x (B + 2 * ((rep B a c).2 + j)) = get d0 x (B + 2 * ((rep B a c).2 + j) + 1) ↔
        J (nthP (occ b) j).1 (args d0 x (nthP (occ b) j).2)) := fun j hj => by
      have := h (len (occ a) + j) (by show _ < len (occ a ++ occ b); rw [len_app]; exact Nat.add_lt_add_left hj _)
      have e := nthP_app_r (occ a) (occ b) j
      have e' : nthP (occ (.or a b)) (len (occ a) + j) = nthP (occ b) j := e
      rw [e', ← Nat.add_assoc] at this
      rw [rep_cnt]; exact this
    exact ⟨fun hh => hh.elim (fun x1 => Or.inl ((rep_ok J J' x B a qa c ha).1 x1)) (fun x2 => Or.inr ((rep_ok J J' x B b qb _ hb).1 x2)),
      fun hh => hh.elim (fun x1 => Or.inl ((rep_ok J J' x B a qa c ha).2 x1)) (fun x2 => Or.inr ((rep_ok J J' x B b qb _ hb).2 x2))⟩
  | .rel _ _, _, _, _ => Iff.rfl
  | .nrel _ _, _, _, _ => Iff.rfl
  | .eq _ _, _, _, _ => Iff.rfl
  | .neq _ _, _, _, _ => Iff.rfl

/-! ## tuple formulas -/

def eqTup : List Nat → List Nat → NF
  | [], [] => .eq 0 0
  | [], _ :: _ => .eq 0 0
  | _ :: _, [] => .eq 0 0
  | x :: xs, y :: ys => .and (.eq x y) (eqTup xs ys)

def neqTup : List Nat → List Nat → NF
  | [], [] => .neq 0 0
  | [], _ :: _ => .neq 0 0
  | _ :: _, [] => .neq 0 0
  | x :: xs, y :: ys => .or (.neq x y) (neqTup xs ys)

theorem sem_eqTup (J : SVal D) (x : List D) : (xs ys : List Nat) → len xs = len ys →
    (semN d0 I J x (eqTup xs ys) ↔ args d0 x xs = args d0 x ys)
  | [], [], _ => ⟨fun _ => rfl, fun _ => rfl⟩
  | [], _ :: _, h => Nat.noConfusion h
  | _ :: _, [], h => Nat.noConfusion h
  | a :: xs, b :: ys, h => ⟨fun ⟨e, r⟩ => by
        show get d0 x a :: args d0 x xs = get d0 x b :: args d0 x ys
        rw [e, (sem_eqTup J x xs ys (Nat.succ.inj h)).1 r],
      fun e => ⟨(List.cons.inj e).1, (sem_eqTup J x xs ys (Nat.succ.inj h)).2 (List.cons.inj e).2⟩⟩

theorem sem_neqTup (K : Classical') (J : SVal D) (x : List D) : (xs ys : List Nat) → len xs = len ys →
    (semN d0 I J x (neqTup xs ys) ↔ args d0 x xs ≠ args d0 x ys)
  | [], [], _ => ⟨fun h => absurd rfl h, fun h => absurd rfl h⟩
  | [], _ :: _, h => Nat.noConfusion h
  | _ :: _, [], h => Nat.noConfusion h
  | a :: xs, b :: ys, h => ⟨fun hh e => hh.elim (fun ne => ne (List.cons.inj e).1)
        (fun r => (sem_neqTup K J x xs ys (Nat.succ.inj h)).1 r (List.cons.inj e).2),
      fun ne => (K.lem (get d0 x a = get d0 x b)).elim
        (fun e => Or.inr ((sem_neqTup K J x xs ys (Nat.succ.inj h)).2 (fun e' => ne (by
          show get d0 x a :: args d0 x xs = get d0 x b :: args d0 x ys
          rw [e, e']))))
        (fun ne' => Or.inl ne')⟩

theorem qf_eqTup : (xs ys : List Nat) → QF (eqTup xs ys) ∧ NoS (eqTup xs ys)
  | [], [] => ⟨trivial, trivial⟩
  | [], _ :: _ => ⟨trivial, trivial⟩
  | _ :: _, [] => ⟨trivial, trivial⟩
  | _ :: xs, _ :: ys => ⟨⟨trivial, (qf_eqTup xs ys).1⟩, ⟨trivial, (qf_eqTup xs ys).2⟩⟩

theorem qf_neqTup : (xs ys : List Nat) → QF (neqTup xs ys) ∧ NoS (neqTup xs ys)
  | [], [] => ⟨trivial, trivial⟩
  | [], _ :: _ => ⟨trivial, trivial⟩
  | _ :: _, [] => ⟨trivial, trivial⟩
  | _ :: xs, _ :: ys => ⟨⟨trivial, (qf_neqTup xs ys).1⟩, ⟨trivial, (qf_neqTup xs ys).2⟩⟩

def bigAndN (f : Nat → NF) : Nat → NF
  | 0 => .eq 0 0
  | n + 1 => .and (bigAndN f n) (f n)

def bigOrN (f : Nat → NF) : Nat → NF
  | 0 => .neq 0 0
  | n + 1 => .or (bigOrN f n) (f n)

theorem sem_bigAndN (J : SVal D) (x : List D) (f : Nat → NF) : (n : Nat) →
    (semN d0 I J x (bigAndN f n) ↔ ∀ j, j < n → semN d0 I J x (f j))
  | 0 => ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ => rfl⟩
  | n + 1 => ⟨fun ⟨a, b⟩ j hj => (Mk'.le_cases (Nat.le_of_lt_succ hj)).elim (fun e => e ▸ b) ((sem_bigAndN J x f n).1 a j),
      fun h => ⟨(sem_bigAndN J x f n).2 (fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self n))), h n (Nat.lt_succ_self n)⟩⟩
where
  Mk'.le_cases {a b : Nat} (h : a ≤ b) : a = b ∨ a < b := by
    induction h with
    | refl => exact Or.inl rfl
    | step h _ => exact Or.inr (Nat.lt_succ_of_le h)

theorem le_cases' {a b : Nat} (h : a ≤ b) : a = b ∨ a < b := sem_bigAndN.Mk'.le_cases h

theorem sem_bigOrN (J : SVal D) (x : List D) (f : Nat → NF) : (n : Nat) →
    (semN d0 I J x (bigOrN f n) ↔ ∃ j, j < n ∧ semN d0 I J x (f j))
  | 0 => ⟨fun h => absurd rfl h, fun ⟨_, h, _⟩ => absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => ⟨fun h => h.elim (fun a => match (sem_bigOrN J x f n).1 a with
        | ⟨j, hj, s⟩ => ⟨j, Nat.lt_trans hj (Nat.lt_succ_self n), s⟩) (fun b => ⟨n, Nat.lt_succ_self n, b⟩),
      fun ⟨j, hj, s⟩ => (le_cases' (Nat.le_of_lt_succ hj)).elim (fun e => Or.inr (e ▸ s))
        (fun hl => Or.inl ((sem_bigOrN J x f n).2 ⟨j, hl, s⟩))⟩

theorem qfn_bigAndN (f : Nat → NF) (hf : ∀ j, QF (f j) ∧ NoS (f j)) : (n : Nat) → QF (bigAndN f n) ∧ NoS (bigAndN f n)
  | 0 => ⟨trivial, trivial⟩
  | n + 1 => ⟨⟨(qfn_bigAndN f hf n).1, (hf n).1⟩, ⟨(qfn_bigAndN f hf n).2, (hf n).2⟩⟩

theorem qfn_bigOrN (f : Nat → NF) (hf : ∀ j, QF (f j) ∧ NoS (f j)) : (n : Nat) → QF (bigOrN f n) ∧ NoS (bigOrN f n)
  | 0 => ⟨trivial, trivial⟩
  | n + 1 => ⟨⟨(qfn_bigOrN f hf n).1, (hf n).1⟩, ⟨(qfn_bigOrN f hf n).2, (hf n).2⟩⟩

/-! ## blocks of an extended tuple -/

def padC : List D → Nat → List D
  | _, 0 => []
  | [], A + 1 => d0 :: padC [] A
  | a :: l, A + 1 => a :: padC l A

theorem len_padC : (l : List D) → (A : Nat) → len (padC d0 l A) = A
  | _, 0 => rfl
  | [], A + 1 => congrArg (· + 1) (len_padC [] A)
  | _ :: l, A + 1 => congrArg (· + 1) (len_padC l A)

theorem get_padC : (l : List D) → (A j : Nat) → j < len l → j < A → get d0 (padC d0 l A) j = get d0 l j
  | [], _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _ + 1, 0, _, _ => rfl
  | _ :: l, A + 1, j + 1, h1, h2 => get_padC l A j (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)

def zcat (bl : Nat → List D) : Nat → List D
  | 0 => []
  | q + 1 => zcat bl q ++ bl q

theorem len_zcat (bl : Nat → List D) (A : Nat) (hb : ∀ o, len (bl o) = A) : (q : Nat) → len (zcat bl q) = q * A
  | 0 => by rw [Nat.zero_mul]; rfl
  | q + 1 => by show len (zcat bl q ++ bl q) = (q + 1) * A; rw [len_app, len_zcat bl A hb q, hb q, Nat.succ_mul]

theorem get_zcat (bl : Nat → List D) (A : Nat) (hb : ∀ o, len (bl o) = A) : (q : Nat) → (rest : List D) →
    (o j : Nat) → o < q → j < A → get d0 (zcat bl q ++ rest) (o * A + j) = get d0 (bl o) j
  | 0, _, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | q + 1, rest, o, j, ho, hj => by
    show get d0 ((zcat bl q ++ bl q) ++ rest) _ = _
    rw [app_assoc'']
    cases le_cases' (Nat.le_of_lt_succ ho) with
    | inl e =>
      rw [e, ← len_zcat bl A hb q, get_app_r, get_app_l d0 _ _ j (by rw [hb q]; exact hj)]
    | inr hl => exact get_zcat bl A hb q _ o j hl hj

/-- reading consecutive positions -/
theorem args_range_eq (x : List D) : (m b : Nat) → (l : List D) → len l = m →
    (∀ j, j < m → get d0 x (b + j) = get d0 l j) → args d0 x (range' b m) = l
  | 0, _, [], _, _ => rfl
  | 0, _, _ :: _, h, _ => Nat.noConfusion h
  | _ + 1, _, [], h, _ => Nat.noConfusion h
  | m + 1, b, a :: l, h, hg => by
    show get d0 x b :: args d0 x (range' (b + 1) m) = a :: l
    rw [show get d0 x b = a from hg 0 (Nat.succ_pos m),
      args_range_eq x m (b + 1) l (Nat.succ.inj h) (fun j hj => by
        rw [Nat.add_assoc, Nat.add_comm 1 j]; exact hg (j + 1) (Nat.succ_lt_succ hj))]

end DE

end Found

#print axioms Found.DE.rep_cnt
#print axioms Found.DE.rep_noS
#print axioms Found.DE.rep_ok
#print axioms Found.DE.sem_eqTup
#print axioms Found.DE.sem_neqTup
#print axioms Found.DE.sem_bigOrN
#print axioms Found.DE.get_zcat
#print axioms Found.DE.args_range_eq
#print axioms Found.DE.get_padC
#print axioms Found.DE.nthP_app_l
#print axioms Found.DE.nthP_app_r
#print axioms Found.DE.qf_eqTup
#print axioms Found.DE.qf_neqTup
#print axioms Found.DE.sem_bigAndN
#print axioms Found.DE.le_cases'
#print axioms Found.DE.qfn_bigAndN
#print axioms Found.DE.qfn_bigOrN
#print axioms Found.DE.len_padC
#print axioms Found.DE.len_zcat
