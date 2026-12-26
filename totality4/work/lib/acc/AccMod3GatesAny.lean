/-
  lib/acc/AccMod3GatesAny.lean — T46 shared library, P vs NP cell 5' (round 553). Gates on the same support are
  merged: each class of gates with the same support on [0, n) is replaced by one gate (its least member) whose table
  is the XOR of the class's tables, and the other members get the zero table (merge_eq: the circuit is unchanged).
  In the merged circuit two non-constant gates have different supports, so the gate bound of AccMod3GatesAll holds
  for every XOR-of-MOD_3 circuit (0/1 weights) computing the second count bit or its negation, with no hypothesis on
  the gates: n * n <= n + r * (r + 3)^2 (gates_lower_any).
    ev_tx, ev_tz, nc_tz, beqB, eqU_t, eqU_of, eqU_f, sm_refl, sm_symm, sm_trans, fnd_least, xsF_change,
    merge_eq, gates_lower_any
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFacetLemmaMulti
namespace LibAccMod3GatesAny
set_option autoImplicit false
open LibAccDelta3 (T3 nc)
open LibAccSubXor (ev rot cntB)
open LibAccSubXorTop (xsF b2f)
open LibAccFacetCount (cntS xsF_congr)
open LibAccFacetList (cntS_eqOn)
open LibAccOneFacet (exB exB_t exB_f)
open LibAccFacetLin (tx tz xT xT_none)
open LibAccFacetLemma (fnd fnd_spec)

theorem ev_tx : ∀ (w : Nat) (s t : T3), ev (tx s t) w = xor (ev s w) (ev t w)
  | 0, _, _ => rfl
  | w + 1, s, t => ev_tx w (rot s) (rot t)

theorem ev_tz : ∀ w, ev tz w = false
  | 0 => rfl
  | w + 1 => ev_tz w

theorem nc_tz : nc tz = false := rfl

theorem beqB : ∀ a b : Bool, (a == b) = true → a = b
  | true, true, _ => rfl
  | false, false, _ => rfl
  | true, false, h => Bool.noConfusion h
  | false, true, h => Bool.noConfusion h

/-- Agreement of two predicates on [0, n). -/
def eqU (P Q : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => eqU P Q n && (P n == Q n)

theorem eqU_t (P Q : Nat → Bool) : ∀ n, eqU P Q n = true → ∀ j, j < n → P j = Q j
  | 0, _, j, hj => absurd hj (Nat.not_lt_zero j)
  | n + 1, h, j, hj => by
    have h' : (eqU P Q n && (P n == Q n)) = true := h
    cases a : eqU P Q n
    · rw [a, Bool.false_and] at h'; exact Bool.noConfusion h'
    · rw [a, Bool.true_and] at h'
      match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with
      | .inl e => rw [e]; exact beqB _ _ h'
      | .inr l => exact eqU_t P Q n a j l

theorem eqU_of (P Q : Nat → Bool) : ∀ n, (∀ j, j < n → P j = Q j) → eqU P Q n = true
  | 0, _ => rfl
  | n + 1, h => by
    show (eqU P Q n && (P n == Q n)) = true
    rw [eqU_of P Q n (fun j hj => h j (Nat.lt_succ_of_lt hj)), h n (Nat.lt_succ_self n)]
    cases Q n <;> rfl

theorem eqU_f (P Q : Nat → Bool) : ∀ n, eqU P Q n = false → ∃ j, j < n ∧ P j ≠ Q j
  | 0, h => Bool.noConfusion h
  | n + 1, h => by
    have h' : (eqU P Q n && (P n == Q n)) = false := h
    cases a : eqU P Q n
    · obtain ⟨j, hj, hne⟩ := eqU_f P Q n a
      exact ⟨j, Nat.lt_succ_of_lt hj, hne⟩
    · rw [a, Bool.true_and] at h'
      refine ⟨n, Nat.lt_succ_self n, fun e => ?_⟩
      rw [e] at h'
      cases b : Q n
      · rw [b] at h'; exact Bool.noConfusion h'
      · rw [b] at h'; exact Bool.noConfusion h'

/-- Same support on [0, n). -/
def sm (S : Nat → Nat → Bool) (n g h : Nat) : Bool := eqU (S g) (S h) n

theorem sm_refl (S : Nat → Nat → Bool) (n g : Nat) : sm S n g g = true := eqU_of _ _ n (fun _ _ => rfl)

theorem sm_symm (S : Nat → Nat → Bool) (n g h : Nat) (e : sm S n g h = true) : sm S n h g = true :=
  eqU_of _ _ n (fun j hj => (eqU_t _ _ n e j hj).symm)

theorem sm_trans (S : Nat → Nat → Bool) (n g h k : Nat) (e1 : sm S n g h = true) (e2 : sm S n h k = true) :
    sm S n g k = true :=
  eqU_of _ _ n (fun j hj => Eq.trans (eqU_t _ _ n e1 j hj) (eqU_t _ _ n e2 j hj))

theorem sm_symm_f (S : Nat → Nat → Bool) (n g h : Nat) (e : sm S n g h = false) : sm S n h g = false := by
  cases a : sm S n h g
  · rfl
  · rw [sm_symm S n h g a] at e; exact Bool.noConfusion e

theorem fnd_least (p : Nat → Bool) : ∀ r, exB p r = true → ∀ h, h < fnd p r → p h = false
  | 0, e, _, _ => Bool.noConfusion e
  | r + 1, e, h, hh => by
    have e' : (exB p r || p r) = true := e
    have hh' : h < cond (exB p r) (fnd p r) r := hh
    cases a : exB p r
    · rw [a] at hh'; exact exB_f p r a h hh'
    · rw [a] at hh'; exact fnd_least p r a h hh'

/-- Changing one summand of an XOR by d changes the XOR by d. -/
theorem xsF_change (A B : Nat → (Nat → Bool) → Bool) (x : Nat → Bool) (g0 : Nat) (d : Bool) : ∀ r, g0 < r →
    (∀ g, g < r → g ≠ g0 → B g x = A g x) → B g0 x = xor (A g0 x) d → xsF B r x = xor (xsF A r x) d
  | 0, h, _, _ => absurd h (Nat.not_lt_zero g0)
  | r + 1, h, hB, h0 => by
    show xor (xsF B r x) (B r x) = xor (xor (xsF A r x) (A r x)) d
    match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with
    | .inl e =>
      subst e
      rw [xsF_congr B A x g0 (fun g hg => hB g (Nat.lt_succ_of_lt hg) (Nat.ne_of_lt hg)), h0]
      generalize xsF A g0 x = X
      generalize A g0 x = a
      cases X <;> cases a <;> cases d <;> rfl
    | .inr l =>
      rw [xsF_change A B x g0 d r l (fun g hg hne => hB g (Nat.lt_succ_of_lt hg) hne) h0,
        hB r (Nat.lt_succ_self r) (Nat.ne_of_gt l)]
      generalize xsF A r x = X
      generalize A r x = a
      cases X <;> cases a <;> cases d <;> rfl

/-- The least gate of its support class. -/
def rep (S : Nat → Nat → Bool) (n g : Nat) : Bool := !exB (fun h => sm S n h g) g

/-- Merged tables (with r gates). -/
def MT (S : Nat → Nat → Bool) (n : Nat) (t : Nat → T3) (r g : Nat) : T3 :=
  cond (rep S n g) (xT (fun h => sm S n g h) t r) tz

theorem rep_f (S : Nat → Nat → Bool) (n g : Nat) (e : rep S n g = true) : ∀ h, h < g → sm S n h g = false := by
  have e' : exB (fun h => sm S n h g) g = false := by
    cases a : exB (fun h => sm S n h g) g
    · rfl
    · have q : (!exB (fun h => sm S n h g) g) = true := e
      rw [a] at q; exact Bool.noConfusion q
  exact exB_f _ g e'

/-- Two different representatives have different supports. -/
theorem rep_ne (S : Nat → Nat → Bool) (n g h : Nat) (eg : rep S n g = true) (eh : rep S n h = true) (ne : g ≠ h) :
    sm S n g h = false := by
  cases Nat.lt_or_ge g h with
  | inl l => exact rep_f S n h eh g l
  | inr l =>
    match Nat.eq_or_lt_of_le l with
    | .inl e => exact absurd e.symm ne
    | .inr l' => exact sm_symm_f S n h g (rep_f S n g eg h l')

/-- **Merging same-support gates does not change the circuit.** -/
theorem merge_eq (S : Nat → Nat → Bool) (n : Nat) (t : Nat → T3) : ∀ r (y : Nat → Bool),
    xsF (fun g y => ev (MT S n t r g) (cntS (S g) y n)) r y = xsF (fun g y => ev (t g) (cntS (S g) y n)) r y
  | 0, _ => rfl
  | r + 1, y => by
    show xor (xsF (fun g y => ev (MT S n t (r + 1) g) (cntS (S g) y n)) r y) (ev (MT S n t (r + 1) r) (cntS (S r) y n))
      = xor (xsF (fun g y => ev (t g) (cntS (S g) y n)) r y) (ev (t r) (cntS (S r) y n))
    cases e : rep S n r
    · -- r joins the class of its least same-support gate gs
      have ex : exB (fun h => sm S n h r) r = true := by
        cases a : exB (fun h => sm S n h r) r
        · have q : (!exB (fun h => sm S n h r) r) = false := e
          rw [a] at q; exact Bool.noConfusion q
        · rfl
      have sp := fnd_spec (fun h => sm S n h r) r ex
      have lst := fnd_least (fun h => sm S n h r) r ex
      generalize hgs : fnd (fun h => sm S n h r) r = gs at sp lst
      have gsr : sm S n gs r = true := sp.2
      have repgs : rep S n gs = true := by
        cases a : exB (fun h => sm S n h gs) gs
        · show (!exB (fun h => sm S n h gs) gs) = true
          rw [a]; rfl
        · exfalso
          obtain ⟨h, hh, hs⟩ := exB_t _ gs a
          have q := lst h hh
          have q2 : sm S n h r = true := sm_trans S n h gs r hs gsr
          rw [q] at q2; exact Bool.noConfusion q2
      have top : ev (MT S n t (r + 1) r) (cntS (S r) y n) = false := by
        show ev (cond (rep S n r) _ tz) _ = false
        rw [e]; exact ev_tz _
      have cnteq : cntS (S gs) y n = cntS (S r) y n := cntS_eqOn _ _ y n (eqU_t _ _ n gsr)
      have chg := xsF_change (fun g y => ev (MT S n t r g) (cntS (S g) y n))
        (fun g y => ev (MT S n t (r + 1) g) (cntS (S g) y n)) y gs (ev (t r) (cntS (S r) y n)) r sp.1
        (fun g hg hne => by
          show ev (cond (rep S n g) (cond (sm S n g r) (tx (xT (fun h => sm S n g h) t r) (t r))
              (xT (fun h => sm S n g h) t r)) tz) _ = ev (cond (rep S n g) (xT (fun h => sm S n g h) t r) tz) _
          cases rg : rep S n g
          · rfl
          · have ngr : sm S n g r = false := by
              cases a : sm S n g r
              · rfl
              · exfalso
                have q := rep_ne S n g gs rg repgs hne
                rw [sm_trans S n g r gs a (sm_symm S n gs r gsr)] at q
                exact Bool.noConfusion q
            rw [ngr]
            all_goals rfl)
        (by
          show ev (cond (rep S n gs) (cond (sm S n gs r) (tx (xT (fun h => sm S n gs h) t r) (t r))
              (xT (fun h => sm S n gs h) t r)) tz) (cntS (S gs) y n)
            = xor (ev (cond (rep S n gs) (xT (fun h => sm S n gs h) t r) tz) (cntS (S gs) y n)) (ev (t r) (cntS (S r) y n))
          rw [repgs, gsr]
          show ev (tx (xT (fun h => sm S n gs h) t r) (t r)) (cntS (S gs) y n)
            = xor (ev (xT (fun h => sm S n gs h) t r) (cntS (S gs) y n)) (ev (t r) (cntS (S r) y n))
          rw [ev_tx, cnteq])
      rw [chg, top, merge_eq S n t r y]
      generalize xsF (fun g y => ev (t g) (cntS (S g) y n)) r y = X
      generalize ev (t r) (cntS (S r) y n) = d
      cases X <;> cases d <;> rfl
    · -- r is a new class
      have hr := rep_f S n r e
      have low : xsF (fun g y => ev (MT S n t (r + 1) g) (cntS (S g) y n)) r y
          = xsF (fun g y => ev (MT S n t r g) (cntS (S g) y n)) r y :=
        xsF_congr _ _ y r (fun g hg => by
          show ev (cond (rep S n g) (cond (sm S n g r) (tx (xT (fun h => sm S n g h) t r) (t r))
              (xT (fun h => sm S n g h) t r)) tz) _ = ev (cond (rep S n g) (xT (fun h => sm S n g h) t r) tz) _
          rw [hr g hg]
          all_goals rfl)
      have none : xT (fun h => sm S n r h) t r = tz :=
        xT_none _ t r (fun h hh => sm_symm_f S n h r (hr h hh))
      have top : ev (MT S n t (r + 1) r) (cntS (S r) y n) = ev (t r) (cntS (S r) y n) := by
        show ev (cond (rep S n r) (cond (sm S n r r) (tx (xT (fun h => sm S n r h) t r) (t r))
            (xT (fun h => sm S n r h) t r)) tz) _ = _
        rw [e, sm_refl, none]
        show ev (tx tz (t r)) (cntS (S r) y n) = _
        rw [ev_tx, ev_tz]
        generalize ev (t r) (cntS (S r) y n) = d
        cases d <;> rfl
      rw [low, top, merge_eq S n t r y]

/-- **Gate bound for every XOR-of-MOD_3 circuit (0/1 weights) computing b2 or its negation.** -/
theorem gates_lower_any (n R : Nat) (S : Nat → Nat → Bool) (t : Nat → T3) (c : Bool)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => ev (t g) (cntS (S g) y n)) (R + 1) y = xor c (b2f (cntB y n))) :
    n * n ≤ n + (R + 1) * ((R + 1 + 3) * (R + 1 + 3)) := by
  refine LibAccMod3GatesAll.gates_lower_all n R S (MT S n t (R + 1)) c
    (fun y => by rw [merge_eq S n t (R + 1) y]; exact hC y) ?_
  intro g g' _ _ hne hg hg' _ _
  have rg : rep S n g = true := by
    cases a : rep S n g
    · have q : nc (cond (rep S n g) (xT (fun h => sm S n g h) t (R + 1)) tz) = true := hg
      rw [a] at q; exact Bool.noConfusion q
    · rfl
  have rg' : rep S n g' = true := by
    cases a : rep S n g'
    · have q : nc (cond (rep S n g') (xT (fun h => sm S n g' h) t (R + 1)) tz) = true := hg'
      rw [a] at q; exact Bool.noConfusion q
    · rfl
  exact eqU_f _ _ n (rep_ne S n g g' rg rg' hne)

end LibAccMod3GatesAny

#print axioms LibAccMod3GatesAny.ev_tx
#print axioms LibAccMod3GatesAny.ev_tz
#print axioms LibAccMod3GatesAny.nc_tz
#print axioms LibAccMod3GatesAny.beqB
#print axioms LibAccMod3GatesAny.eqU_t
#print axioms LibAccMod3GatesAny.eqU_of
#print axioms LibAccMod3GatesAny.eqU_f
#print axioms LibAccMod3GatesAny.sm_refl
#print axioms LibAccMod3GatesAny.sm_symm
#print axioms LibAccMod3GatesAny.sm_trans
#print axioms LibAccMod3GatesAny.sm_symm_f
#print axioms LibAccMod3GatesAny.fnd_least
#print axioms LibAccMod3GatesAny.xsF_change
#print axioms LibAccMod3GatesAny.rep_f
#print axioms LibAccMod3GatesAny.rep_ne
#print axioms LibAccMod3GatesAny.merge_eq
#print axioms LibAccMod3GatesAny.gates_lower_any
