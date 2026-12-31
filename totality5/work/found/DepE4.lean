/-
  Line dependence logic ↔ ESO, part 4. found/DepE4 — prenex normal form of
  the negation normal form, with variables as levels: shifting the levels
  ≥ d by k is inserting k values into the environment at position d
  (sh_ok); formulas only read their scope (locality); quantifier prefixes
  compose and commute with constant conjuncts and disjuncts (classically,
  over a nonempty domain); every scoped NF formula is equivalent to a
  quantifier prefix over a quantifier-free matrix (pre_ok).

  Lean 4 core only, hand-written proofs, no axioms (classical point K as a
  parameter).
-/
import found.DepE3

namespace Found

namespace DE

open CP

variable {D : Type} (d0 : D) (I : Nat → List D → Prop)

/-! ## shifting levels -/

def shi (d k i : Nat) : Nat := cond (Nat.blt i d) i (i + k)

def shL (d k : Nat) : List Nat → List Nat
  | [] => []
  | i :: is => shi d k i :: shL d k is

def shN (d k : Nat) : NF → NF
  | .rel r is => .rel r (shL d k is)
  | .nrel r is => .nrel r (shL d k is)
  | .svar i is => .svar i (shL d k is)
  | .nsvar i is => .nsvar i (shL d k is)
  | .eq i j => .eq (shi d k i) (shi d k j)
  | .neq i j => .neq (shi d k i) (shi d k j)
  | .and φ ψ => .and (shN d k φ) (shN d k ψ)
  | .or φ ψ => .or (shN d k φ) (shN d k ψ)
  | .ex φ => .ex (shN d k φ)
  | .all φ => .all (shN d k φ)

theorem blt_t' {i k : Nat} (h : i < k) : Nat.blt i k = true := Nat.ble_eq_true_of_le h
theorem blt_f' {i k : Nat} (h : k ≤ i) : Nat.blt i k = false := by
  cases e : Nat.blt i k with
  | false => rfl
  | true => exact absurd (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true e) h) (Nat.lt_irrefl _)

theorem get_sh (e u v : List D) (i : Nat) :
    get d0 (e ++ (u ++ v)) (shi (len e) (len u) i) = get d0 (e ++ v) i := by
  cases Nat.lt_or_ge i (len e) with
  | inl hl =>
    unfold shi; rw [blt_t' hl]
    show get d0 (e ++ (u ++ v)) i = _
    rw [get_app_l d0 e _ i hl, get_app_l d0 e _ i hl]
  | inr hg =>
    unfold shi; rw [blt_f' hg]
    obtain ⟨j, hj⟩ := le_dest'' hg
    show get d0 (e ++ (u ++ v)) (i + len u) = _
    rw [hj, Nat.add_assoc, get_app_r, Nat.add_comm, get_app_r, get_app_r]
where
  le_dest'' {a b : Nat} (h : a ≤ b) : ∃ d, b = a + d := by
    induction h with
    | refl => exact ⟨0, rfl⟩
    | step _ ih => match ih with
      | ⟨d, e⟩ => exact ⟨d + 1, by rw [e]; rfl⟩

theorem args_sh (e u v : List D) : (is : List Nat) →
    args d0 (e ++ (u ++ v)) (shL (len e) (len u) is) = args d0 (e ++ v) is
  | [] => rfl
  | i :: is => by
    show get d0 _ (shi _ _ i) :: args d0 _ (shL _ _ is) = get d0 _ i :: args d0 _ is
    rw [get_sh d0 e u v i, args_sh e u v is]

/-- shifting = inserting values -/
theorem sh_ok (J : SVal D) : (m : NF) → (e u v : List D) →
    (semN d0 I J (e ++ (u ++ v)) (shN (len e) (len u) m) ↔ semN d0 I J (e ++ v) m)
  | .rel r is, e, u, v => by show I r _ ↔ I r _; rw [args_sh]
  | .nrel r is, e, u, v => by show ¬ I r _ ↔ ¬ I r _; rw [args_sh]
  | .svar i is, e, u, v => by show J i _ ↔ J i _; rw [args_sh]
  | .nsvar i is, e, u, v => by show ¬ J i _ ↔ ¬ J i _; rw [args_sh]
  | .eq i j, e, u, v => by show get d0 _ _ = get d0 _ _ ↔ _; rw [get_sh, get_sh]; exact Iff.rfl
  | .neq i j, e, u, v => by show get d0 _ _ ≠ get d0 _ _ ↔ _; rw [get_sh, get_sh]; exact Iff.rfl
  | .and φ ψ, e, u, v => ⟨fun ⟨a, b⟩ => ⟨(sh_ok J φ e u v).1 a, (sh_ok J ψ e u v).1 b⟩,
      fun ⟨a, b⟩ => ⟨(sh_ok J φ e u v).2 a, (sh_ok J ψ e u v).2 b⟩⟩
  | .or φ ψ, e, u, v => ⟨fun h => h.elim (fun a => Or.inl ((sh_ok J φ e u v).1 a)) (fun b => Or.inr ((sh_ok J ψ e u v).1 b)),
      fun h => h.elim (fun a => Or.inl ((sh_ok J φ e u v).2 a)) (fun b => Or.inr ((sh_ok J ψ e u v).2 b))⟩
  | .ex φ, e, u, v => by
    show (∃ a, semN d0 I J (e ++ (u ++ v) ++ [a]) _) ↔ ∃ a, semN d0 I J (e ++ v ++ [a]) φ
    constructor
    · intro ⟨a, h⟩
      rw [app_assoc'', app_assoc''] at h
      exact ⟨a, by rw [app_assoc'']; exact (sh_ok J φ e u (v ++ [a])).1 h⟩
    · intro ⟨a, h⟩
      rw [app_assoc''] at h
      exact ⟨a, by rw [app_assoc'', app_assoc'']; exact (sh_ok J φ e u (v ++ [a])).2 h⟩
  | .all φ, e, u, v => by
    show (∀ a, semN d0 I J (e ++ (u ++ v) ++ [a]) _) ↔ ∀ a, semN d0 I J (e ++ v ++ [a]) φ
    constructor
    · intro h a
      have := h a
      rw [app_assoc'', app_assoc''] at this
      rw [app_assoc'']; exact (sh_ok J φ e u (v ++ [a])).1 this
    · intro h a
      have := h a
      rw [app_assoc''] at this
      rw [app_assoc'', app_assoc'']; exact (sh_ok J φ e u (v ++ [a])).2 this

/-! ## scope and locality -/

def ScN : NF → Nat → Prop
  | .rel _ is, n => AllLt is n
  | .nrel _ is, n => AllLt is n
  | .svar _ is, n => AllLt is n
  | .nsvar _ is, n => AllLt is n
  | .eq i j, n => i < n ∧ j < n
  | .neq i j, n => i < n ∧ j < n
  | .and φ ψ, n => ScN φ n ∧ ScN ψ n
  | .or φ ψ, n => ScN φ n ∧ ScN ψ n
  | .ex φ, n => ScN φ (n + 1)
  | .all φ, n => ScN φ (n + 1)

theorem shi_lt {d k i : Nat} (h : i < d) : shi d k i = i := by unfold shi; rw [blt_t' h]; rfl

theorem allLt_mono {a b : Nat} (h : a ≤ b) : (is : List Nat) → AllLt is a → AllLt is b
  | [], _ => trivial
  | _ :: is, ⟨hi, hs⟩ => ⟨Nat.lt_of_lt_of_le hi h, allLt_mono h is hs⟩

/-- quantifier-free -/
def QF : NF → Prop
  | .and φ ψ => QF φ ∧ QF ψ
  | .or φ ψ => QF φ ∧ QF ψ
  | .ex _ => False
  | .all _ => False
  | .rel _ _ => True
  | .nrel _ _ => True
  | .svar _ _ => True
  | .nsvar _ _ => True
  | .eq _ _ => True
  | .neq _ _ => True

theorem args_loc (e w : List D) : (is : List Nat) → AllLt is (len e) → args d0 (e ++ w) is = args d0 e is
  | [], _ => rfl
  | i :: is, ⟨hi, hs⟩ => by
    show get d0 (e ++ w) i :: args d0 (e ++ w) is = get d0 e i :: args d0 e is
    rw [get_app_l d0 e w i hi, args_loc e w is hs]

/-- a quantifier-free formula only reads its scope -/
theorem loc_qf (J : SVal D) (e w : List D) : (m : NF) → QF m → ScN m (len e) →
    (semN d0 I J (e ++ w) m ↔ semN d0 I J e m)
  | .rel r is, _, h => by show I r _ ↔ I r _; rw [args_loc d0 e w is h]
  | .nrel r is, _, h => by show ¬ I r _ ↔ ¬ I r _; rw [args_loc d0 e w is h]
  | .svar i is, _, h => by show J i _ ↔ J i _; rw [args_loc d0 e w is h]
  | .nsvar i is, _, h => by show ¬ J i _ ↔ ¬ J i _; rw [args_loc d0 e w is h]
  | .eq i j, _, ⟨hi, hj⟩ => by show get d0 _ i = get d0 _ j ↔ _; rw [get_app_l d0 e w i hi, get_app_l d0 e w j hj]; exact Iff.rfl
  | .neq i j, _, ⟨hi, hj⟩ => by show get d0 _ i ≠ get d0 _ j ↔ _; rw [get_app_l d0 e w i hi, get_app_l d0 e w j hj]; exact Iff.rfl
  | .and φ ψ, ⟨q1, q2⟩, ⟨h1, h2⟩ => ⟨fun ⟨a, b⟩ => ⟨(loc_qf J e w φ q1 h1).1 a, (loc_qf J e w ψ q2 h2).1 b⟩,
      fun ⟨a, b⟩ => ⟨(loc_qf J e w φ q1 h1).2 a, (loc_qf J e w ψ q2 h2).2 b⟩⟩
  | .or φ ψ, ⟨q1, q2⟩, ⟨h1, h2⟩ => ⟨fun h => h.elim (fun a => Or.inl ((loc_qf J e w φ q1 h1).1 a))
        (fun b => Or.inr ((loc_qf J e w ψ q2 h2).1 b)),
      fun h => h.elim (fun a => Or.inl ((loc_qf J e w φ q1 h1).2 a)) (fun b => Or.inr ((loc_qf J e w ψ q2 h2).2 b))⟩

theorem shi_bnd {d k n i : Nat} (_ : d ≤ n) (h : i < n) : shi d k i < n + k := by
  unfold shi
  cases Nat.lt_or_ge i d with
  | inl hl => rw [blt_t' hl]; exact Nat.lt_of_lt_of_le h (Nat.le_add_right n k)
  | inr hg => rw [blt_f' hg]; exact Nat.add_lt_add_right h k

theorem shL_bnd {d k n : Nat} (hd : d ≤ n) : (is : List Nat) → AllLt is n → AllLt (shL d k is) (n + k)
  | [], _ => trivial
  | _ :: is, ⟨hi, hs⟩ => ⟨shi_bnd hd hi, shL_bnd hd is hs⟩

theorem sc_sh {d k : Nat} : (m : NF) → (n : Nat) → d ≤ n → ScN m n → ScN (shN d k m) (n + k)
  | .rel _ is, n, hd, h => shL_bnd hd is h
  | .nrel _ is, n, hd, h => shL_bnd hd is h
  | .svar _ is, n, hd, h => shL_bnd hd is h
  | .nsvar _ is, n, hd, h => shL_bnd hd is h
  | .eq _ _, n, hd, ⟨hi, hj⟩ => ⟨shi_bnd hd hi, shi_bnd hd hj⟩
  | .neq _ _, n, hd, ⟨hi, hj⟩ => ⟨shi_bnd hd hi, shi_bnd hd hj⟩
  | .and φ ψ, n, hd, ⟨a, b⟩ => ⟨sc_sh φ n hd a, sc_sh ψ n hd b⟩
  | .or φ ψ, n, hd, ⟨a, b⟩ => ⟨sc_sh φ n hd a, sc_sh ψ n hd b⟩
  | .ex φ, n, hd, h => by
    have := sc_sh (k := k) φ (n + 1) (Nat.le_succ_of_le hd) h
    show ScN (shN d k φ) (n + k + 1)
    rw [Nat.add_right_comm]; exact this
  | .all φ, n, hd, h => by
    have := sc_sh (k := k) φ (n + 1) (Nat.le_succ_of_le hd) h
    show ScN (shN d k φ) (n + k + 1)
    rw [Nat.add_right_comm]; exact this

theorem qf_sh {d k : Nat} : (m : NF) → QF m → QF (shN d k m)
  | .rel _ _, _ => trivial
  | .nrel _ _, _ => trivial
  | .svar _ _, _ => trivial
  | .nsvar _ _, _ => trivial
  | .eq _ _, _ => trivial
  | .neq _ _, _ => trivial
  | .and φ ψ, ⟨a, b⟩ => ⟨qf_sh φ a, qf_sh ψ b⟩
  | .or φ ψ, ⟨a, b⟩ => ⟨qf_sh φ a, qf_sh ψ b⟩

theorem scN_mono {a b : Nat} (h : a ≤ b) : (m : NF) → ScN m a → ScN m b
  | .rel _ is, hs => allLt_mono h is hs
  | .nrel _ is, hs => allLt_mono h is hs
  | .svar _ is, hs => allLt_mono h is hs
  | .nsvar _ is, hs => allLt_mono h is hs
  | .eq _ _, ⟨hi, hj⟩ => ⟨Nat.lt_of_lt_of_le hi h, Nat.lt_of_lt_of_le hj h⟩
  | .neq _ _, ⟨hi, hj⟩ => ⟨Nat.lt_of_lt_of_le hi h, Nat.lt_of_lt_of_le hj h⟩
  | .and φ ψ, ⟨x, y⟩ => ⟨scN_mono h φ x, scN_mono h ψ y⟩
  | .or φ ψ, ⟨x, y⟩ => ⟨scN_mono h φ x, scN_mono h ψ y⟩
  | .ex φ, x => scN_mono (Nat.succ_le_succ h) φ x
  | .all φ, x => scN_mono (Nat.succ_le_succ h) φ x

/-! ## quantifier prefixes -/

def lenB : List Bool → Nat
  | [] => 0
  | _ :: p => lenB p + 1

/-- true = ∀, false = ∃ -/
def QP : List Bool → List D → (List D → Prop) → Prop
  | [], e, P => P e
  | true :: p, e, P => ∀ a, QP p (e ++ [a]) P
  | false :: p, e, P => ∃ a, QP p (e ++ [a]) P

theorem lenB_app : (p q : List Bool) → lenB (p ++ q) = lenB p + lenB q
  | [], q => (Nat.zero_add _).symm
  | _ :: p, q => by show lenB (p ++ q) + 1 = lenB p + 1 + lenB q; rw [lenB_app p q, Nat.add_right_comm]

theorem qp_app : (p q : List Bool) → (e : List D) → (P : List D → Prop) →
    (QP (p ++ q) e P ↔ QP p e (fun e1 => QP q e1 P))
  | [], _, _, _ => Iff.rfl
  | true :: p, q, _, P => ⟨fun h a => (qp_app p q _ P).1 (h a), fun h a => (qp_app p q _ P).2 (h a)⟩
  | false :: p, q, _, P => ⟨fun ⟨a, h⟩ => ⟨a, (qp_app p q _ P).1 h⟩, fun ⟨a, h⟩ => ⟨a, (qp_app p q _ P).2 h⟩⟩

theorem qp_congr : (p : List Bool) → (e : List D) → (P P' : List D → Prop) →
    (∀ u, len u = lenB p → (P (e ++ u) ↔ P' (e ++ u))) → (QP p e P ↔ QP p e P')
  | [], e, P, P', h => by have := h [] rfl; rw [app_nil'] at this; exact this
  | true :: p, e, P, P', h => ⟨fun s a => (qp_congr p _ P P' (fun u hu => by
        rw [app_assoc'']; exact h _ (by show len u + 1 = lenB p + 1; rw [hu]))).1 (s a),
      fun s a => (qp_congr p _ P P' (fun u hu => by
        rw [app_assoc'']; exact h _ (by show len u + 1 = lenB p + 1; rw [hu]))).2 (s a)⟩
  | false :: p, e, P, P', h => ⟨fun ⟨a, s⟩ => ⟨a, (qp_congr p _ P P' (fun u hu => by
        rw [app_assoc'']; exact h _ (by show len u + 1 = lenB p + 1; rw [hu]))).1 s⟩,
      fun ⟨a, s⟩ => ⟨a, (qp_congr p _ P P' (fun u hu => by
        rw [app_assoc'']; exact h _ (by show len u + 1 = lenB p + 1; rw [hu]))).2 s⟩⟩

include d0 in
theorem qp_const_and (A : Prop) : (p : List Bool) → (e : List D) → (P : List D → Prop) →
    (QP p e (fun e' => A ∧ P e') ↔ A ∧ QP p e P)
  | [], _, _ => Iff.rfl
  | true :: p, _, P => ⟨fun h => ⟨((qp_const_and A p _ P).1 (h d0)).1, fun a => ((qp_const_and A p _ P).1 (h a)).2⟩,
      fun ⟨ha, h⟩ a => (qp_const_and A p _ P).2 ⟨ha, h a⟩⟩
  | false :: p, _, P => ⟨fun ⟨a, h⟩ => ⟨((qp_const_and A p _ P).1 h).1, a, ((qp_const_and A p _ P).1 h).2⟩,
      fun ⟨ha, a, h⟩ => ⟨a, (qp_const_and A p _ P).2 ⟨ha, h⟩⟩⟩

include d0 in
theorem qp_const_or (K : Classical') (A : Prop) : (p : List Bool) → (e : List D) → (P : List D → Prop) →
    (QP p e (fun e' => A ∨ P e') ↔ A ∨ QP p e P)
  | [], _, _ => Iff.rfl
  | true :: p, _, P => ⟨fun h => (K.lem A).elim Or.inl (fun na => Or.inr (fun a =>
        ((qp_const_or K A p _ P).1 (h a)).elim (fun x => absurd x na) id)),
      fun h a => (qp_const_or K A p _ P).2 (h.elim Or.inl (fun x => Or.inr (x a)))⟩
  | false :: p, _, P => ⟨fun ⟨a, h⟩ => ((qp_const_or K A p _ P).1 h).elim Or.inl (fun x => Or.inr ⟨a, x⟩),
      fun h => h.elim (fun x => ⟨d0, (qp_const_or K A p _ P).2 (Or.inl x)⟩)
        (fun ⟨a, x⟩ => ⟨a, (qp_const_or K A p _ P).2 (Or.inr x)⟩)⟩

theorem qp_sh (J : SVal D) (m : NF) (e u : List D) : (p : List Bool) → (v : List D) →
    (QP p (e ++ (u ++ v)) (fun e' => semN d0 I J e' (shN (len e) (len u) m)) ↔
      QP p (e ++ v) (fun e' => semN d0 I J e' m))
  | [], v => sh_ok d0 I J m e u v
  | true :: p, v => ⟨fun h a => by
        have := h a; rw [app_assoc'', app_assoc''] at this
        have := (qp_sh J m e u p (v ++ [a])).1 this
        rw [app_assoc'']; exact this,
      fun h a => by
        have := h a; rw [app_assoc''] at this
        have := (qp_sh J m e u p (v ++ [a])).2 this
        rw [app_assoc'', app_assoc'']; exact this⟩
  | false :: p, v => ⟨fun ⟨a, h⟩ => by
        rw [app_assoc'', app_assoc''] at h
        exact ⟨a, by rw [app_assoc'']; exact (qp_sh J m e u p (v ++ [a])).1 h⟩,
      fun ⟨a, h⟩ => by
        rw [app_assoc''] at h
        exact ⟨a, by rw [app_assoc'', app_assoc'']; exact (qp_sh J m e u p (v ++ [a])).2 h⟩⟩

/-! ## the prenex form -/

def pre : NF → Nat → List Bool × NF
  | .rel r is, _ => ([], .rel r is)
  | .nrel r is, _ => ([], .nrel r is)
  | .svar i is, _ => ([], .svar i is)
  | .nsvar i is, _ => ([], .nsvar i is)
  | .eq i j, _ => ([], .eq i j)
  | .neq i j, _ => ([], .neq i j)
  | .and φ ψ, d => ((pre φ d).1 ++ (pre ψ d).1, .and (pre φ d).2 (shN d (lenB (pre φ d).1) (pre ψ d).2))
  | .or φ ψ, d => ((pre φ d).1 ++ (pre ψ d).1, .or (pre φ d).2 (shN d (lenB (pre φ d).1) (pre ψ d).2))
  | .ex φ, d => (false :: (pre φ (d + 1)).1, (pre φ (d + 1)).2)
  | .all φ, d => (true :: (pre φ (d + 1)).1, (pre φ (d + 1)).2)

theorem pre_qf : (φ : NF) → (d : Nat) → QF (pre φ d).2
  | .rel _ _, _ => trivial
  | .nrel _ _, _ => trivial
  | .svar _ _, _ => trivial
  | .nsvar _ _, _ => trivial
  | .eq _ _, _ => trivial
  | .neq _ _, _ => trivial
  | .and φ ψ, d => ⟨pre_qf φ d, qf_sh _ (pre_qf ψ d)⟩
  | .or φ ψ, d => ⟨pre_qf φ d, qf_sh _ (pre_qf ψ d)⟩
  | .ex φ, d => pre_qf φ (d + 1)
  | .all φ, d => pre_qf φ (d + 1)

theorem pre_sc : (φ : NF) → (d : Nat) → ScN φ d → ScN (pre φ d).2 (d + lenB (pre φ d).1)
  | .rel _ _, _, h => h
  | .nrel _ _, _, h => h
  | .svar _ _, _, h => h
  | .nsvar _ _, _, h => h
  | .eq _ _, _, h => h
  | .neq _ _, _, h => h
  | .and φ ψ, d, ⟨h1, h2⟩ => by
    show ScN (pre φ d).2 (d + lenB ((pre φ d).1 ++ (pre ψ d).1)) ∧ ScN (shN d (lenB (pre φ d).1) (pre ψ d).2) (d + lenB ((pre φ d).1 ++ (pre ψ d).1))
    rw [lenB_app]
    refine ⟨scN_mono (by rw [← Nat.add_assoc]; exact Nat.le_add_right _ _) _ (pre_sc φ d h1), ?_⟩
    have := sc_sh (k := lenB (pre φ d).1) _ _ (Nat.le_add_right d _) (pre_sc ψ d h2)
    rw [Nat.add_assoc, Nat.add_comm (lenB (pre ψ d).1)] at this
    exact this
  | .or φ ψ, d, ⟨h1, h2⟩ => by
    show ScN (pre φ d).2 (d + lenB ((pre φ d).1 ++ (pre ψ d).1)) ∧ ScN (shN d (lenB (pre φ d).1) (pre ψ d).2) (d + lenB ((pre φ d).1 ++ (pre ψ d).1))
    rw [lenB_app]
    refine ⟨scN_mono (by rw [← Nat.add_assoc]; exact Nat.le_add_right _ _) _ (pre_sc φ d h1), ?_⟩
    have := sc_sh (k := lenB (pre φ d).1) _ _ (Nat.le_add_right d _) (pre_sc ψ d h2)
    rw [Nat.add_assoc, Nat.add_comm (lenB (pre ψ d).1)] at this
    exact this
  | .ex φ, d, h => by
    have := pre_sc φ (d + 1) h
    show ScN (pre φ (d + 1)).2 (d + (lenB (pre φ (d + 1)).1 + 1))
    rw [← Nat.add_assoc, Nat.add_right_comm]; exact this
  | .all φ, d, h => by
    have := pre_sc φ (d + 1) h
    show ScN (pre φ (d + 1)).2 (d + (lenB (pre φ (d + 1)).1 + 1))
    rw [← Nat.add_assoc, Nat.add_right_comm]; exact this

theorem len_snoc' (u : List D) (x : D) : len (u ++ [x]) = len u + 1 := len_app u [x]

/-- a scoped NF formula is equivalent to its prenex form -/
theorem pre_ok (K : Classical') (J : SVal D) : (φ : NF) → (e : List D) → ScN φ (len e) →
    (QP (pre φ (len e)).1 e (fun e' => semN d0 I J e' (pre φ (len e)).2) ↔ semN d0 I J e φ)
  | .rel _ _, _, _ => Iff.rfl
  | .nrel _ _, _, _ => Iff.rfl
  | .svar _ _, _, _ => Iff.rfl
  | .nsvar _ _, _, _ => Iff.rfl
  | .eq _ _, _, _ => Iff.rfl
  | .neq _ _, _, _ => Iff.rfl
  | .and φ ψ, e, ⟨h1, h2⟩ => by
    show QP ((pre φ (len e)).1 ++ (pre ψ (len e)).1) e
      (fun e' => semN d0 I J e' (pre φ (len e)).2 ∧ semN d0 I J e' (shN (len e) (lenB (pre φ (len e)).1) (pre ψ (len e)).2)) ↔ _
    have sc1 := pre_sc φ (len e) h1
    refine (qp_app _ _ e _).trans ?_
    refine Iff.trans (qp_congr _ e _ (fun e1 => semN d0 I J e1 (pre φ (len e)).2 ∧ semN d0 I J e ψ) (fun u hu => ?_)) ?_
    · refine (qp_congr _ (e ++ u) _ (fun e2 => semN d0 I J (e ++ u) (pre φ (len e)).2 ∧
          semN d0 I J e2 (shN (len e) (len u) (pre ψ (len e)).2)) (fun v _ => ?_)).trans ?_
      · rw [hu]
        refine ⟨fun ⟨a, b⟩ => ⟨(loc_qf d0 I J (e ++ u) v _ (pre_qf φ _) (by rw [len_app, hu]; exact sc1)).1 a, b⟩,
          fun ⟨a, b⟩ => ⟨(loc_qf d0 I J (e ++ u) v _ (pre_qf φ _) (by rw [len_app, hu]; exact sc1)).2 a, b⟩⟩
      · refine (qp_const_and d0 _ _ _ _).trans ⟨fun ⟨a, b⟩ => ⟨a, ?_⟩, fun ⟨a, b⟩ => ⟨a, ?_⟩⟩
        · have b' := (qp_sh d0 I J (pre ψ (len e)).2 e u _ []).1 (by rw [app_nil']; exact b)
          rw [app_nil'] at b'
          exact (pre_ok K J ψ e h2).1 b'
        · have := (pre_ok K J ψ e h2).2 b
          have := (qp_sh d0 I J (pre ψ (len e)).2 e u _ []).2 (by rw [app_nil']; exact this)
          rw [app_nil'] at this
          exact this
    · refine Iff.trans (qp_congr _ e _ (fun e1 => semN d0 I J e ψ ∧ semN d0 I J e1 (pre φ (len e)).2)
        (fun _ _ => ⟨fun ⟨a, b⟩ => ⟨b, a⟩, fun ⟨a, b⟩ => ⟨b, a⟩⟩)) ?_
      refine (qp_const_and d0 _ _ _ _).trans ⟨fun ⟨a, b⟩ => ⟨(pre_ok K J φ e h1).1 b, a⟩,
        fun ⟨a, b⟩ => ⟨b, (pre_ok K J φ e h1).2 a⟩⟩
  | .or φ ψ, e, ⟨h1, h2⟩ => by
    show QP ((pre φ (len e)).1 ++ (pre ψ (len e)).1) e
      (fun e' => semN d0 I J e' (pre φ (len e)).2 ∨ semN d0 I J e' (shN (len e) (lenB (pre φ (len e)).1) (pre ψ (len e)).2)) ↔ _
    have sc1 := pre_sc φ (len e) h1
    refine (qp_app _ _ e _).trans ?_
    refine Iff.trans (qp_congr _ e _ (fun e1 => semN d0 I J e1 (pre φ (len e)).2 ∨ semN d0 I J e ψ) (fun u hu => ?_)) ?_
    · refine (qp_congr _ (e ++ u) _ (fun e2 => semN d0 I J (e ++ u) (pre φ (len e)).2 ∨
          semN d0 I J e2 (shN (len e) (len u) (pre ψ (len e)).2)) (fun v _ => ?_)).trans ?_
      · rw [hu]
        exact ⟨fun h => h.elim (fun a => Or.inl ((loc_qf d0 I J (e ++ u) v _ (pre_qf φ _) (by rw [len_app, hu]; exact sc1)).1 a)) Or.inr,
          fun h => h.elim (fun a => Or.inl ((loc_qf d0 I J (e ++ u) v _ (pre_qf φ _) (by rw [len_app, hu]; exact sc1)).2 a)) Or.inr⟩
      · refine (qp_const_or d0 K _ _ _ _).trans ⟨fun h => h.elim Or.inl (fun b => Or.inr ?_), fun h => h.elim Or.inl (fun b => Or.inr ?_)⟩
        · have b' := (qp_sh d0 I J (pre ψ (len e)).2 e u _ []).1 (by rw [app_nil']; exact b)
          rw [app_nil'] at b'
          exact (pre_ok K J ψ e h2).1 b'
        · have := (pre_ok K J ψ e h2).2 b
          have := (qp_sh d0 I J (pre ψ (len e)).2 e u _ []).2 (by rw [app_nil']; exact this)
          rw [app_nil'] at this
          exact this
    · refine Iff.trans (qp_congr _ e _ (fun e1 => semN d0 I J e ψ ∨ semN d0 I J e1 (pre φ (len e)).2)
        (fun _ _ => ⟨fun h => h.elim Or.inr Or.inl, fun h => h.elim Or.inr Or.inl⟩)) ?_
      refine (qp_const_or d0 K _ _ _ _).trans ⟨fun h => h.elim Or.inr (fun a => Or.inl ((pre_ok K J φ e h1).1 a)),
        fun h => h.elim (fun a => Or.inr ((pre_ok K J φ e h1).2 a)) Or.inl⟩
  | .ex φ, e, h => by
    show (∃ a, QP (pre φ (len e + 1)).1 (e ++ [a]) (fun e' => semN d0 I J e' (pre φ (len e + 1)).2)) ↔
      ∃ a, semN d0 I J (e ++ [a]) φ
    refine ⟨fun ⟨a, s⟩ => ⟨a, ?_⟩, fun ⟨a, s⟩ => ⟨a, ?_⟩⟩
    · have ih := pre_ok K J φ (e ++ [a]) (by rw [len_snoc']; exact h)
      rw [len_snoc'] at ih
      exact ih.1 s
    · have ih := pre_ok K J φ (e ++ [a]) (by rw [len_snoc']; exact h)
      rw [len_snoc'] at ih
      exact ih.2 s
  | .all φ, e, h => by
    show (∀ a, QP (pre φ (len e + 1)).1 (e ++ [a]) (fun e' => semN d0 I J e' (pre φ (len e + 1)).2)) ↔
      ∀ a, semN d0 I J (e ++ [a]) φ
    refine ⟨fun s a => ?_, fun s a => ?_⟩
    · have ih := pre_ok K J φ (e ++ [a]) (by rw [len_snoc']; exact h)
      rw [len_snoc'] at ih
      exact ih.1 (s a)
    · have ih := pre_ok K J φ (e ++ [a]) (by rw [len_snoc']; exact h)
      rw [len_snoc'] at ih
      exact ih.2 (s a)

end DE

end Found

#print axioms Found.DE.sh_ok
#print axioms Found.DE.loc_qf
#print axioms Found.DE.sc_sh
#print axioms Found.DE.qp_app
#print axioms Found.DE.qp_congr
#print axioms Found.DE.qp_const_and
#print axioms Found.DE.qp_const_or
#print axioms Found.DE.qp_sh
#print axioms Found.DE.pre_qf
#print axioms Found.DE.pre_sc
#print axioms Found.DE.pre_ok
#print axioms Found.DE.blt_t'
#print axioms Found.DE.blt_f'
#print axioms Found.DE.get_sh
#print axioms Found.DE.args_sh
#print axioms Found.DE.shi_lt
#print axioms Found.DE.allLt_mono
#print axioms Found.DE.args_loc
#print axioms Found.DE.shi_bnd
#print axioms Found.DE.shL_bnd
#print axioms Found.DE.qf_sh
#print axioms Found.DE.scN_mono
#print axioms Found.DE.lenB_app
#print axioms Found.DE.len_snoc'
