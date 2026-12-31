/-
  T208 (L2). found/FOCompleteness — first-order intuitionistic logic:
  syntax (pure predicate logic, de Bruijn variables), natural deduction,
  admissible renaming; (later parts) Heyting-valued semantics with
  quantifiers as existing infima/suprema, soundness and completeness via the
  Lindenbaum structure, compactness, and Löwenheim–Skolem (the term model
  has domain ℕ).
  Part 1: syntax, renaming lemmas, derivations, renaming admissible.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Compactness

namespace Found

namespace FO

inductive Fm where
  | atom : Nat → List Nat → Fm
  | bot : Fm
  | conj : Fm → Fm → Fm
  | disj : Fm → Fm → Fm
  | imp : Fm → Fm → Fm
  | all : Fm → Fm
  | ex : Fm → Fm

def up (ρ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => ρ n + 1

def mapL (ρ : Nat → Nat) : List Nat → List Nat
  | [] => []
  | a :: l => ρ a :: mapL ρ l

def ren (ρ : Nat → Nat) : Fm → Fm
  | .atom r l => .atom r (mapL ρ l)
  | .bot => .bot
  | .conj a b => .conj (ren ρ a) (ren ρ b)
  | .disj a b => .disj (ren ρ a) (ren ρ b)
  | .imp a b => .imp (ren ρ a) (ren ρ b)
  | .all a => .all (ren (up ρ) a)
  | .ex a => .ex (ren (up ρ) a)

theorem mapL_ext {ρ σ : Nat → Nat} (h : ∀ n, ρ n = σ n) : (l : List Nat) → mapL ρ l = mapL σ l
  | [] => rfl
  | a :: l => by show ρ a :: mapL ρ l = σ a :: mapL σ l; rw [h a, mapL_ext h l]

theorem mapL_comp (ρ σ : Nat → Nat) : (l : List Nat) → mapL ρ (mapL σ l) = mapL (fun n => ρ (σ n)) l
  | [] => rfl
  | a :: l => congrArg (List.cons (ρ (σ a))) (mapL_comp ρ σ l)

theorem up_ext {ρ σ : Nat → Nat} (h : ∀ n, ρ n = σ n) : ∀ n, up ρ n = up σ n
  | 0 => rfl
  | n + 1 => congrArg (· + 1) (h n)

theorem up_comp (ρ σ : Nat → Nat) : ∀ n, up ρ (up σ n) = up (fun n => ρ (σ n)) n
  | 0 => rfl
  | _ + 1 => rfl

theorem ren_ext : (φ : Fm) → {ρ σ : Nat → Nat} → (∀ n, ρ n = σ n) → ren ρ φ = ren σ φ
  | .atom r l, _, _, h => congrArg (Fm.atom r) (mapL_ext h l)
  | .bot, _, _, _ => rfl
  | .conj a b, _, _, h => by show Fm.conj _ _ = Fm.conj _ _; rw [ren_ext a h, ren_ext b h]
  | .disj a b, _, _, h => by show Fm.disj _ _ = Fm.disj _ _; rw [ren_ext a h, ren_ext b h]
  | .imp a b, _, _, h => by show Fm.imp _ _ = Fm.imp _ _; rw [ren_ext a h, ren_ext b h]
  | .all a, _, _, h => congrArg Fm.all (ren_ext a (up_ext h))
  | .ex a, _, _, h => congrArg Fm.ex (ren_ext a (up_ext h))

theorem ren_ren : (φ : Fm) → (ρ σ : Nat → Nat) → ren ρ (ren σ φ) = ren (fun n => ρ (σ n)) φ
  | .atom r l, ρ, σ => congrArg (Fm.atom r) (mapL_comp ρ σ l)
  | .bot, _, _ => rfl
  | .conj a b, ρ, σ => by show Fm.conj _ _ = Fm.conj _ _; rw [ren_ren a ρ σ, ren_ren b ρ σ]
  | .disj a b, ρ, σ => by show Fm.disj _ _ = Fm.disj _ _; rw [ren_ren a ρ σ, ren_ren b ρ σ]
  | .imp a b, ρ, σ => by show Fm.imp _ _ = Fm.imp _ _; rw [ren_ren a ρ σ, ren_ren b ρ σ]
  | .all a, ρ, σ => congrArg Fm.all ((ren_ren a (up ρ) (up σ)).trans (ren_ext a (up_comp ρ σ)))
  | .ex a, ρ, σ => congrArg Fm.ex ((ren_ren a (up ρ) (up σ)).trans (ren_ext a (up_comp ρ σ)))

def shift (φ : Fm) : Fm := ren Nat.succ φ

def cons0 (y : Nat) : Nat → Nat
  | 0 => y
  | n + 1 => n

/-- instantiate the bound variable 0 of a body by the variable y -/
def inst (y : Nat) (a : Fm) : Fm := ren (cons0 y) a

theorem ren_shift (ρ : Nat → Nat) (φ : Fm) : ren (up ρ) (shift φ) = shift (ren ρ φ) :=
  (ren_ren φ (up ρ) Nat.succ).trans ((ren_ext φ (fun _ => rfl)).trans (ren_ren φ Nat.succ ρ).symm)

theorem ren_inst (ρ : Nat → Nat) (y : Nat) (a : Fm) : ren ρ (inst y a) = inst (ρ y) (ren (up ρ) a) := by
  unfold inst
  rw [ren_ren, ren_ren]
  exact ren_ext a (fun n => match n with
    | 0 => rfl
    | _ + 1 => rfl)

def mapF (ρ : Nat → Nat) : List Fm → List Fm
  | [] => []
  | a :: l => ren ρ a :: mapF ρ l

def sh (Γ : List Fm) : List Fm := mapF Nat.succ Γ

theorem mapF_sh (ρ : Nat → Nat) : (Γ : List Fm) → mapF (up ρ) (sh Γ) = sh (mapF ρ Γ)
  | [] => rfl
  | a :: Γ => by
    show ren (up ρ) (shift a) :: mapF (up ρ) (sh Γ) = shift (ren ρ a) :: sh (mapF ρ Γ)
    rw [ren_shift, mapF_sh ρ Γ]

theorem mem_mapF (ρ : Nat → Nat) {a : Fm} : (Γ : List Fm) → a ∈ Γ → ren ρ a ∈ mapF ρ Γ
  | [], m => nomatch m
  | _ :: Γ, m => by
    cases m with
    | head => exact .head _
    | tail _ m' => exact .tail _ (mem_mapF ρ Γ m')

/-! ## natural deduction -/

inductive Pf : List Fm → Fm → Prop where
  | hyp {Γ a} : a ∈ Γ → Pf Γ a
  | botE {Γ a} : Pf Γ .bot → Pf Γ a
  | conjI {Γ a b} : Pf Γ a → Pf Γ b → Pf Γ (.conj a b)
  | conjL {Γ a b} : Pf Γ (.conj a b) → Pf Γ a
  | conjR {Γ a b} : Pf Γ (.conj a b) → Pf Γ b
  | disjL {Γ a b} : Pf Γ a → Pf Γ (.disj a b)
  | disjR {Γ a b} : Pf Γ b → Pf Γ (.disj a b)
  | disjE {Γ a b c} : Pf Γ (.disj a b) → Pf (a :: Γ) c → Pf (b :: Γ) c → Pf Γ c
  | impI {Γ a b} : Pf (a :: Γ) b → Pf Γ (.imp a b)
  | impE {Γ a b} : Pf Γ (.imp a b) → Pf Γ a → Pf Γ b
  | allI {Γ a} : Pf (sh Γ) a → Pf Γ (.all a)
  | allE {Γ a} (y : Nat) : Pf Γ (.all a) → Pf Γ (inst y a)
  | exI {Γ a} (y : Nat) : Pf Γ (inst y a) → Pf Γ (.ex a)
  | exE {Γ a c} : Pf Γ (.ex a) → Pf (a :: sh Γ) (shift c) → Pf Γ c

/-- renaming is admissible -/
theorem pf_ren {Γ : List Fm} {φ : Fm} (d : Pf Γ φ) : ∀ ρ : Nat → Nat, Pf (mapF ρ Γ) (ren ρ φ) := by
  induction d with
  | hyp m => exact fun ρ => .hyp (mem_mapF ρ _ m)
  | botE _ ih => exact fun ρ => .botE (ih ρ)
  | conjI _ _ iha ihb => exact fun ρ => .conjI (iha ρ) (ihb ρ)
  | conjL _ ih => exact fun ρ => .conjL (ih ρ)
  | conjR _ ih => exact fun ρ => .conjR (ih ρ)
  | disjL _ ih => exact fun ρ => .disjL (ih ρ)
  | disjR _ ih => exact fun ρ => .disjR (ih ρ)
  | disjE _ _ _ ih ih1 ih2 => exact fun ρ => .disjE (ih ρ) (ih1 ρ) (ih2 ρ)
  | impI _ ih => exact fun ρ => .impI (ih ρ)
  | impE _ _ ih1 ih2 => exact fun ρ => .impE (ih1 ρ) (ih2 ρ)
  | @allI Γ a _ ih =>
    exact fun ρ => .allI (by have h := ih (up ρ); rw [mapF_sh] at h; exact h)
  | @allE Γ a y _ ih =>
    exact fun ρ => by rw [ren_inst]; exact .allE (ρ y) (ih ρ)
  | @exI Γ a y _ ih =>
    exact fun ρ => .exI (ρ y) (by have h := ih ρ; rw [ren_inst] at h; exact h)
  | @exE Γ a c _ _ ih1 ih2 =>
    exact fun ρ => .exE (ih1 ρ) (by
      have h := ih2 (up ρ)
      show Pf (ren (up ρ) a :: sh (mapF ρ Γ)) (shift (ren ρ c))
      rw [← mapF_sh, ← ren_shift]
      exact h)

/-! ## Part 2: freshness, weakening, quantifiers as infima/suprema of instances -/

def sumN : List Nat → Nat
  | [] => 0
  | a :: l => a + sumN l

theorem le_sumN : (l : List Nat) → {a : Nat} → a ∈ l → a ≤ sumN l
  | [], _, m => nomatch m
  | _ :: l, _, m => by
    cases m with
    | head => exact Nat.le_add_right _ _
    | tail _ m' => exact Nat.le_trans (le_sumN l m') (Nat.le_add_left _ _)

/-- an upper bound for the free variables -/
def bound : Fm → Nat
  | .atom _ l => sumN l + 1
  | .bot => 0
  | .conj a b => bound a + bound b
  | .disj a b => bound a + bound b
  | .imp a b => bound a + bound b
  | .all a => bound a
  | .ex a => bound a

theorem mapL_bound {ρ σ : Nat → Nat} : (l : List Nat) → (∀ n, n < sumN l + 1 → ρ n = σ n) → mapL ρ l = mapL σ l
  | [], _ => rfl
  | a :: l, h => by
    show ρ a :: mapL ρ l = σ a :: mapL σ l
    rw [h a (Nat.lt_succ_of_le (Nat.le_add_right _ _)),
      mapL_bound l (fun n hn => h n (Nat.lt_of_lt_of_le hn (Nat.succ_le_succ (Nat.le_add_left _ _))))]

theorem up_bound {ρ σ : Nat → Nat} {B : Nat} (h : ∀ n, n < B → ρ n = σ n) : ∀ n, n < B + 1 → up ρ n = up σ n
  | 0, _ => rfl
  | n + 1, hn => congrArg (· + 1) (h n (Nat.lt_of_succ_lt_succ hn))

theorem ren_bound : (φ : Fm) → {ρ σ : Nat → Nat} → (∀ n, n < bound φ → ρ n = σ n) → ren ρ φ = ren σ φ
  | .atom r l, _, _, h => congrArg (Fm.atom r) (mapL_bound l h)
  | .bot, _, _, _ => rfl
  | .conj a b, _, _, h => by
    show Fm.conj _ _ = Fm.conj _ _
    rw [ren_bound a (fun n hn => h n (Nat.lt_of_lt_of_le hn (Nat.le_add_right _ _))),
        ren_bound b (fun n hn => h n (Nat.lt_of_lt_of_le hn (Nat.le_add_left _ _)))]
  | .disj a b, _, _, h => by
    show Fm.disj _ _ = Fm.disj _ _
    rw [ren_bound a (fun n hn => h n (Nat.lt_of_lt_of_le hn (Nat.le_add_right _ _))),
        ren_bound b (fun n hn => h n (Nat.lt_of_lt_of_le hn (Nat.le_add_left _ _)))]
  | .imp a b, _, _, h => by
    show Fm.imp _ _ = Fm.imp _ _
    rw [ren_bound a (fun n hn => h n (Nat.lt_of_lt_of_le hn (Nat.le_add_right _ _))),
        ren_bound b (fun n hn => h n (Nat.lt_of_lt_of_le hn (Nat.le_add_left _ _)))]
  | .all a, _, _, h => congrArg Fm.all (ren_bound a (fun n hn =>
      match n with
      | 0 => rfl
      | m + 1 => congrArg (· + 1) (h m (Nat.lt_of_succ_lt hn))))
  | .ex a, _, _, h => congrArg Fm.ex (ren_bound a (fun n hn =>
      match n with
      | 0 => rfl
      | m + 1 => congrArg (· + 1) (h m (Nat.lt_of_succ_lt hn))))

theorem ren_id (φ : Fm) : ren (fun n => n) φ = φ := by
  induction φ with
  | atom r l =>
    show Fm.atom r (mapL (fun n => n) l) = _
    have : ∀ l : List Nat, mapL (fun n => n) l = l := fun l => by
      induction l with
      | nil => rfl
      | cons a l ih => exact congrArg (List.cons a) ih
    rw [this]
  | bot => rfl
  | conj a b iha ihb => show Fm.conj _ _ = _; rw [iha, ihb]
  | disj a b iha ihb => show Fm.disj _ _ = _; rw [iha, ihb]
  | imp a b iha ihb => show Fm.imp _ _ = _; rw [iha, ihb]
  | all a ih =>
    show Fm.all (ren (up fun n => n) a) = _
    rw [ren_ext a (σ := fun n => n) (fun n => match n with | 0 => rfl | _ + 1 => rfl), ih]
  | ex a ih =>
    show Fm.ex (ren (up fun n => n) a) = _
    rw [ren_ext a (σ := fun n => n) (fun n => match n with | 0 => rfl | _ + 1 => rfl), ih]

def ltb : Nat → Nat → Bool
  | _, 0 => false
  | 0, _ + 1 => true
  | a + 1, b + 1 => ltb a b

theorem ltb_true : (a b : Nat) → a < b → ltb a b = true
  | _, 0, h => absurd h (Nat.not_lt_zero _)
  | 0, _ + 1, _ => rfl
  | a + 1, b + 1, h => ltb_true a b (Nat.lt_of_succ_lt_succ h)

theorem ltb_false : (a b : Nat) → ltb a b = false → b ≤ a
  | _, 0, _ => Nat.zero_le _
  | 0, _ + 1, h => Bool.noConfusion h
  | a + 1, b + 1, h => Nat.succ_le_succ (ltb_false a b h)

def eqb : Nat → Nat → Bool
  | 0, 0 => true
  | 0, _ + 1 => false
  | _ + 1, 0 => false
  | a + 1, b + 1 => eqb a b

theorem eqb_refl : (a : Nat) → eqb a a = true
  | 0 => rfl
  | a + 1 => eqb_refl a

theorem ltb_irrefl : (a : Nat) → ltb a a = false
  | 0 => rfl
  | a + 1 => ltb_irrefl a

/-- the renaming that sends N to 0 and shifts everything below N -/
def sig (N n : Nat) : Nat :=
  match ltb n N with
  | true => n + 1
  | false => match eqb n N with
    | true => 0
    | false => n

theorem sig_lt (N n : Nat) (h : n < N) : sig N n = n + 1 := by
  unfold sig
  rw [ltb_true n N h]

theorem sig_N (N : Nat) : sig N N = 0 := by
  unfold sig
  rw [ltb_irrefl, eqb_refl]

theorem sig_shift (N : Nat) (ψ : Fm) (h : bound ψ ≤ N) : ren (sig N) ψ = shift ψ :=
  ren_bound ψ (fun n hn => sig_lt N n (Nat.lt_of_lt_of_le hn h))

theorem sig_inst (N : Nat) (a : Fm) (h : bound a ≤ N + 1) : ren (sig N) (inst N a) = a := by
  unfold inst
  rw [ren_ren]
  refine (ren_bound a (σ := fun n => n) (fun n hn => ?_)).trans (ren_id a)
  match n with
  | 0 => exact sig_N N
  | m + 1 => exact sig_lt N m (Nat.lt_of_succ_lt_succ (Nat.lt_of_lt_of_le hn h))

/-- weakening -/
def Sub (Γ Δ : List Fm) : Prop := ∀ a, a ∈ Γ → a ∈ Δ

theorem mem_sh {a : Fm} : (Γ : List Fm) → a ∈ sh Γ → ∃ b, b ∈ Γ ∧ a = shift b
  | [], m => nomatch m
  | b :: Γ, m => by
    cases m with
    | head => exact ⟨b, .head _, rfl⟩
    | tail _ m' => exact match mem_sh Γ m' with | ⟨c, hc, e⟩ => ⟨c, .tail _ hc, e⟩

theorem sub_sh {Γ Δ : List Fm} (h : Sub Γ Δ) : Sub (sh Γ) (sh Δ) := fun _ m =>
  match mem_sh Γ m with
  | ⟨b, hb, e⟩ => e ▸ mem_mapF Nat.succ Δ (h b hb)

theorem sub_cons {Γ Δ : List Fm} (a : Fm) (h : Sub Γ Δ) : Sub (a :: Γ) (a :: Δ) := fun b m => by
  cases m with
  | head => exact .head _
  | tail _ m' => exact .tail _ (h b m')

theorem weaken {Γ : List Fm} {φ : Fm} (d : Pf Γ φ) : ∀ {Δ : List Fm}, Sub Γ Δ → Pf Δ φ := by
  induction d with
  | hyp m => exact fun h => .hyp (h _ m)
  | botE _ ih => exact fun h => .botE (ih h)
  | conjI _ _ iha ihb => exact fun h => .conjI (iha h) (ihb h)
  | conjL _ ih => exact fun h => .conjL (ih h)
  | conjR _ ih => exact fun h => .conjR (ih h)
  | disjL _ ih => exact fun h => .disjL (ih h)
  | disjR _ ih => exact fun h => .disjR (ih h)
  | disjE _ _ _ ih ih1 ih2 => exact fun h => .disjE (ih h) (ih1 (sub_cons _ h)) (ih2 (sub_cons _ h))
  | impI _ ih => exact fun h => .impI (ih (sub_cons _ h))
  | impE _ _ ih1 ih2 => exact fun h => .impE (ih1 h) (ih2 h)
  | allI _ ih => exact fun h => .allI (ih (sub_sh h))
  | allE y _ ih => exact fun h => .allE y (ih h)
  | exI y _ ih => exact fun h => .exI y (ih h)
  | exE _ _ ih1 ih2 => exact fun h => .exE (ih1 h) (ih2 (sub_cons _ (sub_sh h)))

/-- ∀ is the infimum of its instances (Lindenbaum, one hypothesis) -/
theorem all_inf (ψ a : Fm) (h : ∀ y, Pf [ψ] (inst y a)) : Pf [ψ] (.all a) := by
  have hN := pf_ren (h (bound ψ + bound a)) (sig (bound ψ + bound a))
  rw [sig_inst _ a (Nat.le_succ_of_le (Nat.le_add_left _ _))] at hN
  have e : mapF (sig (bound ψ + bound a)) [ψ] = sh [ψ] := by
    show [ren (sig (bound ψ + bound a)) ψ] = [shift ψ]
    rw [sig_shift _ ψ (Nat.le_add_right _ _)]
  rw [e] at hN
  exact .allI hN

/-- ∃ is the supremum of its instances -/
theorem ex_sup (ψ a : Fm) (h : ∀ y, Pf [inst y a] ψ) : Pf [.ex a] ψ := by
  have hN := pf_ren (h (bound ψ + bound a)) (sig (bound ψ + bound a))
  have e : mapF (sig (bound ψ + bound a)) [inst (bound ψ + bound a) a] = [a] := by
    show [ren (sig (bound ψ + bound a)) (inst (bound ψ + bound a) a)] = [a]
    rw [sig_inst _ a (Nat.le_succ_of_le (Nat.le_add_left _ _))]
  rw [e, sig_shift _ ψ (Nat.le_add_right _ _)] at hN
  exact .exE (.hyp (.head _)) (weaken hN (fun b m => by
    cases m with
    | head => exact .head _
    | tail _ m' => exact nomatch m'))

/-! ## Part 3: Heyting-valued structures, values, soundness -/

theorem distrib (H : HA.{0}) (c a b : H.car) :
    H.le (H.meet c (H.join a b)) (H.join (H.meet c a) (H.meet c b)) := by
  have ha : H.le a (H.imp c (H.join (H.meet c a) (H.meet c b))) :=
    H.imp_adj.mp (H.le_trans (H.meet_univ (H.meet_r _ _) (H.meet_l _ _)) (H.join_l _ _))
  have hb : H.le b (H.imp c (H.join (H.meet c a) (H.meet c b))) :=
    H.imp_adj.mp (H.le_trans (H.meet_univ (H.meet_r _ _) (H.meet_l _ _)) (H.join_r _ _))
  have hj := H.imp_adj.mpr (H.join_univ ha hb)
  exact H.le_trans (H.meet_univ (H.meet_r _ _) (H.meet_l _ _)) hj

structure Str where
  H : HA.{0}
  D : Type
  R : Nat → List D → H.car

def mapD {D : Type _} (v : Nat → D) : List Nat → List D
  | [] => []
  | a :: l => v a :: mapD v l

def ext {D : Type _} (v : Nat → D) (d : D) : Nat → D
  | 0 => d
  | n + 1 => v n

inductive Val (M : Str) : Fm → (Nat → M.D) → M.H.car → Prop where
  | atom {r l v} : Val M (.atom r l) v (M.R r (mapD v l))
  | bot {v} : Val M .bot v M.H.bot
  | conj {a b v x y} : Val M a v x → Val M b v y → Val M (.conj a b) v (M.H.meet x y)
  | disj {a b v x y} : Val M a v x → Val M b v y → Val M (.disj a b) v (M.H.join x y)
  | imp {a b v x y} : Val M a v x → Val M b v y → Val M (.imp a b) v (M.H.imp x y)
  | all {a v h} (f : M.D → M.H.car) : (∀ d, Val M a (ext v d) (f d)) → (∀ d, M.H.le h (f d)) →
      (∀ c, (∀ d, M.H.le c (f d)) → M.H.le c h) → Val M (.all a) v h
  | ex {a v h} (f : M.D → M.H.car) : (∀ d, Val M a (ext v d) (f d)) → (∀ d, M.H.le (f d) h) →
      (∀ c, (∀ d, M.H.le (f d) c) → M.H.le h c) → Val M (.ex a) v h

/-- every formula has a value under every valuation -/
def Safe (M : Str) : Prop := ∀ φ v, ∃ x, Val M φ v x

theorem mapD_ext {D : Type _} {v w : Nat → D} (h : ∀ n, v n = w n) : (l : List Nat) → mapD v l = mapD w l
  | [] => rfl
  | a :: l => by show v a :: mapD v l = w a :: mapD w l; rw [h a, mapD_ext h l]

theorem ext_ext {D : Type _} {v w : Nat → D} (h : ∀ n, v n = w n) (d : D) : ∀ n, ext v d n = ext w d n
  | 0 => rfl
  | n + 1 => h n

theorem val_ext {M : Str} {φ : Fm} {v : Nat → M.D} {x : M.H.car} (hv : Val M φ v x) :
    ∀ {w : Nat → M.D}, (∀ n, v n = w n) → Val M φ w x := by
  induction hv with
  | @atom r l v => exact fun h => by rw [mapD_ext h l]; exact .atom
  | bot => exact fun _ => .bot
  | conj _ _ ih1 ih2 => exact fun h => .conj (ih1 h) (ih2 h)
  | disj _ _ ih1 ih2 => exact fun h => .disj (ih1 h) (ih2 h)
  | imp _ _ ih1 ih2 => exact fun h => .imp (ih1 h) (ih2 h)
  | all f _ h1 h2 ih => exact fun h => .all f (fun d => ih d (ext_ext h d)) h1 h2
  | ex f _ h1 h2 ih => exact fun h => .ex f (fun d => ih d (ext_ext h d)) h1 h2

theorem mapD_mapL {D : Type _} (v : Nat → D) (ρ : Nat → Nat) : (l : List Nat) →
    mapD v (mapL ρ l) = mapD (fun n => v (ρ n)) l
  | [] => rfl
  | a :: l => congrArg (List.cons (v (ρ a))) (mapD_mapL v ρ l)

theorem ext_up {D : Type _} (v : Nat → D) (ρ : Nat → Nat) (d : D) :
    ∀ n, ext v d (up ρ n) = ext (fun m => v (ρ m)) d n
  | 0 => rfl
  | _ + 1 => rfl

theorem val_ren_mp (M : Str) : (φ : Fm) → (ρ : Nat → Nat) → (v : Nat → M.D) → (x : M.H.car) →
    Val M (ren ρ φ) v x → Val M φ (fun n => v (ρ n)) x
  | .atom r l, ρ, v, _, h => by
    cases h
    rw [mapD_mapL]
    exact .atom
  | .bot, _, _, _, h => by cases h; exact .bot
  | .conj a b, ρ, v, _, h => by
    cases h with
    | conj h1 h2 => exact .conj (val_ren_mp M a ρ v _ h1) (val_ren_mp M b ρ v _ h2)
  | .disj a b, ρ, v, _, h => by
    cases h with
    | disj h1 h2 => exact .disj (val_ren_mp M a ρ v _ h1) (val_ren_mp M b ρ v _ h2)
  | .imp a b, ρ, v, _, h => by
    cases h with
    | imp h1 h2 => exact .imp (val_ren_mp M a ρ v _ h1) (val_ren_mp M b ρ v _ h2)
  | .all a, ρ, v, _, h => by
    cases h with
    | all f hf h1 h2 =>
      exact .all f (fun d => val_ext (val_ren_mp M a (up ρ) (ext v d) _ (hf d)) (ext_up v ρ d)) h1 h2
  | .ex a, ρ, v, _, h => by
    cases h with
    | ex f hf h1 h2 =>
      exact .ex f (fun d => val_ext (val_ren_mp M a (up ρ) (ext v d) _ (hf d)) (ext_up v ρ d)) h1 h2

theorem val_ren_mpr (M : Str) : (φ : Fm) → (ρ : Nat → Nat) → (v : Nat → M.D) → (x : M.H.car) →
    Val M φ (fun n => v (ρ n)) x → Val M (ren ρ φ) v x
  | .atom r l, ρ, v, _, h => by
    cases h
    show Val M (.atom r (mapL ρ l)) v _
    rw [← mapD_mapL]
    exact .atom
  | .bot, _, _, _, h => by cases h; exact .bot
  | .conj a b, ρ, v, _, h => by
    cases h with
    | conj h1 h2 => exact .conj (val_ren_mpr M a ρ v _ h1) (val_ren_mpr M b ρ v _ h2)
  | .disj a b, ρ, v, _, h => by
    cases h with
    | disj h1 h2 => exact .disj (val_ren_mpr M a ρ v _ h1) (val_ren_mpr M b ρ v _ h2)
  | .imp a b, ρ, v, _, h => by
    cases h with
    | imp h1 h2 => exact .imp (val_ren_mpr M a ρ v _ h1) (val_ren_mpr M b ρ v _ h2)
  | .all a, ρ, v, _, h => by
    cases h with
    | all f hf h1 h2 =>
      exact .all f (fun d => val_ren_mpr M a (up ρ) (ext v d) _
        (val_ext (hf d) (fun n => (ext_up v ρ d n).symm))) h1 h2
  | .ex a, ρ, v, _, h => by
    cases h with
    | ex f hf h1 h2 =>
      exact .ex f (fun d => val_ren_mpr M a (up ρ) (ext v d) _
        (val_ext (hf d) (fun n => (ext_up v ρ d n).symm))) h1 h2

/-- values are unique up to ≤ both ways -/
theorem val_le {M : Str} : (φ : Fm) → {v : Nat → M.D} → {x y : M.H.car} →
    Val M φ v x → Val M φ v y → M.H.le x y
  | .atom _ _, _, _, _, hx, hy => by cases hx; cases hy; exact M.H.le_refl _
  | .bot, _, _, _, hx, hy => by cases hx; cases hy; exact M.H.le_refl _
  | .conj a b, _, _, _, hx, hy => by
    cases hx with
    | conj x1 x2 => cases hy with
      | conj y1 y2 => exact (M.H.meet_univ (M.H.le_trans (M.H.meet_l _ _) (val_le a x1 y1)) (M.H.le_trans (M.H.meet_r _ _) (val_le b x2 y2)))
  | .disj a b, _, _, _, hx, hy => by
    cases hx with
    | disj x1 x2 => cases hy with
      | disj y1 y2 => exact (M.H.join_univ (M.H.le_trans (val_le a x1 y1) (M.H.join_l _ _)) (M.H.le_trans (val_le b x2 y2) (M.H.join_r _ _)))
  | .imp a b, _, _, _, hx, hy => by
    cases hx with
    | imp x1 x2 => cases hy with
      | imp y1 y2 =>
        exact (M.H.imp_adj.mp (M.H.le_trans (M.H.le_trans (M.H.meet_univ (M.H.meet_l _ _) (M.H.le_trans (M.H.meet_r _ _) (val_le a y1 x1))) (HA.mp M.H _ _)) (val_le b x2 y2)))
  | .all a, _, _, _, hx, hy => by
    cases hx with
    | all f hf h1 _ => cases hy with
      | all g hg _ k2 => exact k2 _ (fun d => M.H.le_trans (h1 d) (val_le a (hf d) (hg d)))
  | .ex a, _, _, _, hx, hy => by
    cases hx with
    | ex f hf _ h2 => cases hy with
      | ex g hg k1 _ => exact h2 _ (fun d => M.H.le_trans (val_le a (hf d) (hg d)) (k1 d))

theorem val_inst {M : Str} (y : Nat) (a : Fm) (v : Nat → M.D) (z : M.H.car) :
    Val M (inst y a) v z ↔ Val M a (ext v (v y)) z :=
  ⟨fun h => val_ext (val_ren_mp M a (cons0 y) v z h) (fun n => match n with | 0 => rfl | _ + 1 => rfl),
   fun h => val_ren_mpr M a (cons0 y) v z (val_ext h (fun n => match n with | 0 => rfl | _ + 1 => rfl))⟩

theorem val_shift {M : Str} (c : Fm) (v : Nat → M.D) (d : M.D) (z : M.H.car) :
    Val M (shift c) (ext v d) z ↔ Val M c v z :=
  ⟨fun h => val_ext (val_ren_mp M c Nat.succ (ext v d) z h) (fun _ => rfl),
   fun h => val_ren_mpr M c Nat.succ (ext v d) z (val_ext h (fun _ => rfl))⟩

/-- soundness: derivable ⟹ in every safe structure, any lower bound of the
  hypotheses' values is below the conclusion's value -/
theorem sound {Γ : List Fm} {φ : Fm} (d : Pf Γ φ) (M : Str) (hM : Safe M) :
    ∀ (v : Nat → M.D) (c : M.H.car), (∀ γ x, γ ∈ Γ → Val M γ v x → M.H.le c x) →
      ∀ y, Val M φ v y → M.H.le c y := by
  induction d with
  | hyp m =>
    intro v c hc y hy
    exact hc _ y m hy
  | botE _ ih => exact fun v c hc y _ => M.H.le_trans (ih v c hc _ .bot) (M.H.bot_le y)
  | conjI _ _ ih1 ih2 =>
    intro v c hc y hy
    cases hy with
    | conj h1 h2 => exact M.H.meet_univ (ih1 v c hc _ h1) (ih2 v c hc _ h2)
  | @conjL Γ a b _ ih =>
    intro v c hc y hy
    exact
      match hM b v with
      | ⟨xb, hb⟩ => M.H.le_trans (ih v c hc _ (.conj hy hb)) (M.H.meet_l _ _)
  | @conjR Γ a b _ ih =>
    intro v c hc y hy
    exact
      match hM a v with
      | ⟨xa, ha⟩ => M.H.le_trans (ih v c hc _ (.conj ha hy)) (M.H.meet_r _ _)
  | @disjL Γ a b _ ih =>
    intro v c hc y hy
    cases hy with
    | disj h1 _ => exact M.H.le_trans (ih v c hc _ h1) (M.H.join_l _ _)
  | @disjR Γ a b _ ih =>
    intro v c hc y hy
    cases hy with
    | disj _ h2 => exact M.H.le_trans (ih v c hc _ h2) (M.H.join_r _ _)
  | @disjE Γ a b e _ _ _ ih ih1 ih2 =>
    intro v c hc y hy
    exact
      match hM a v, hM b v with
      | ⟨xa, ha⟩, ⟨xb, hb⟩ =>
        have k := ih v c hc _ (.disj ha hb)
        have k1 : M.H.le (M.H.meet c xa) y := ih1 v _ (fun γ x m hx => by
          cases m with
          | head => exact M.H.le_trans (M.H.meet_r _ _) (val_le a ha hx)
          | tail _ m' => exact M.H.le_trans (M.H.meet_l _ _) (hc γ x m' hx)) y hy
        have k2 : M.H.le (M.H.meet c xb) y := ih2 v _ (fun γ x m hx => by
          cases m with
          | head => exact M.H.le_trans (M.H.meet_r _ _) (val_le b hb hx)
          | tail _ m' => exact M.H.le_trans (M.H.meet_l _ _) (hc γ x m' hx)) y hy
        M.H.le_trans (M.H.meet_univ (M.H.le_refl c) k)
          (M.H.le_trans (distrib M.H c xa xb) (M.H.join_univ k1 k2))
  | @impI Γ a b _ ih =>
    intro v c hc y hy
    cases hy with
    | imp ha hb =>
      exact M.H.imp_adj.mp (ih v _ (fun γ x m hx => by
        cases m with
        | head => exact M.H.le_trans (M.H.meet_r _ _) (val_le a ha hx)
        | tail _ m' => exact M.H.le_trans (M.H.meet_l _ _) (hc γ x m' hx)) _ hb)
  | @impE Γ a b _ _ ih1 ih2 =>
    intro v c hc y hy
    exact
      match hM a v with
      | ⟨xa, ha⟩ => HA.imp_elim M.H (ih1 v c hc _ (.imp ha hy)) (ih2 v c hc _ ha)
  | @allI Γ a _ ih =>
    intro v c hc y hy
    cases hy with
    | all f hf _ h2 =>
      exact h2 c (fun d => ih (ext v d) c (fun γ x m hx =>
        match mem_sh Γ m with
        | ⟨g, hg, e⟩ => hc g x hg ((val_shift g v d x).mp (e ▸ hx))) _ (hf d))
  | @allE Γ a t _ ih =>
    intro v c hc y hy
    exact
      match hM (.all a) v with
      | ⟨h, hh⟩ => by
        cases hh with
        | all f hf h1 _ =>
          exact M.H.le_trans (ih v c hc _ (.all f hf h1 (by assumption)))
            (M.H.le_trans (h1 (v t)) (val_le a (hf (v t)) ((val_inst t a v y).mp hy)))
  | @exI Γ a t _ ih =>
    intro v c hc y hy
    cases hy with
    | ex f hf h1 _ =>
      exact match hM (inst t a) v with
      | ⟨z, hz⟩ => M.H.le_trans (ih v c hc _ hz)
          (M.H.le_trans (val_le a ((val_inst t a v z).mp hz) (hf (v t))) (h1 (v t)))
  | @exE Γ a e _ _ ih1 ih2 =>
    intro v c hc y hy
    exact
      match hM (.ex a) v with
      | ⟨h, hh⟩ => by
        cases hh with
        | ex f hf h1 h2 =>
          have k1 := ih1 v c hc _ (.ex f hf h1 h2)
          have k2 : M.H.le h (M.H.imp c y) := h2 _ (fun d => M.H.imp_adj.mp (ih2 (ext v d) _
            (fun γ x m hx => by
              cases m with
              | head => exact M.H.le_trans (M.H.meet_l _ _) (val_le a (hf d) hx)
              | tail _ m' =>
                exact match mem_sh Γ m' with
                | ⟨g, hg, e⟩ => M.H.le_trans (M.H.meet_r _ _) (hc g x hg ((val_shift g v d x).mp (e ▸ hx))))
            _ ((val_shift e v d y).mpr hy)))
          exact HA.imp_elim M.H (M.H.le_trans k1 k2) (M.H.le_refl c)

/-! ## Part 4: the Lindenbaum structure (domain ℕ), completeness -/

theorem cut {Γ : List Fm} {x y : Fm} (hx : Pf Γ x) (hy : Pf [x] y) : Pf Γ y :=
  .impE (weaken (Pf.impI hy) (fun _ m => nomatch m)) hx

theorem sub_one {a : Fm} {Γ : List Fm} (h : a ∈ Γ) : Sub [a] Γ := fun _ m => by
  cases m with
  | head => exact h
  | tail _ m' => exact nomatch m'

def LH : HA.{0} where
  car := Fm
  le a b := Pf [a] b
  le_refl _ := .hyp (.head _)
  le_trans h1 h2 := cut h1 h2
  top := .imp .bot .bot
  bot := .bot
  meet := .conj
  join := .disj
  imp := .imp
  le_top _ := .impI (.hyp (.head _))
  bot_le _ := .botE (.hyp (.head _))
  meet_l _ _ := .conjL (.hyp (.head _))
  meet_r _ _ := .conjR (.hyp (.head _))
  meet_univ h1 h2 := .conjI h1 h2
  join_l _ _ := .disjL (.hyp (.head _))
  join_r _ _ := .disjR (.hyp (.head _))
  join_univ h1 h2 := .disjE (.hyp (.head _)) (weaken h1 (sub_one (.head _))) (weaken h2 (sub_one (.head _)))
  imp_adj := ⟨fun h => .impI (cut (.conjI (.hyp (.tail _ (.head _))) (.hyp (.head _))) h),
    fun h => .impE (cut (.conjL (.hyp (.head _))) h) (.conjR (.hyp (.head _)))⟩

def LS : Str := ⟨LH, Nat, fun r l => .atom r l⟩

theorem mapD_mapL' (v : Nat → Nat) : (l : List Nat) → mapD v l = mapL v l
  | [] => rfl
  | a :: l => congrArg (List.cons (v a)) (mapD_mapL' v l)

theorem inst_ext (v : Nat → Nat) (d : Nat) (a : Fm) : ren (ext v d) a = inst d (ren (up v) a) := by
  unfold inst
  rw [ren_ren]
  exact ren_ext a (fun n => match n with | 0 => rfl | _ + 1 => rfl)

/-- in the Lindenbaum structure every formula has its own (renamed) value -/
theorem val_lind : (φ : Fm) → (v : Nat → Nat) → Val LS φ v (ren v φ)
  | .atom r l, v => by
    show Val LS (.atom r l) v (Fm.atom r (mapL v l))
    rw [← mapD_mapL']
    exact .atom
  | .bot, _ => .bot
  | .conj a b, v => .conj (val_lind a v) (val_lind b v)
  | .disj a b, v => .disj (val_lind a v) (val_lind b v)
  | .imp a b, v => .imp (val_lind a v) (val_lind b v)
  | .all a, v => .all (fun d => ren (ext v d) a) (fun d => val_lind a (ext v d))
      (fun (d : Nat) => by
        show Pf [Fm.all (ren (up v) a)] (ren (ext (D := Nat) v d) a)
        rw [inst_ext]
        exact .allE d (.hyp (.head _)))
      (fun c hc => all_inf c (ren (up v) a) (fun y => by
        have := hc y
        rw [inst_ext] at this
        exact this))
  | .ex a, v => .ex (fun d => ren (ext v d) a) (fun d => val_lind a (ext v d))
      (fun (d : Nat) => by
        show Pf [ren (ext (D := Nat) v d) a] (Fm.ex (ren (up v) a))
        rw [inst_ext]
        exact .exI d (.hyp (.head _)))
      (fun c hc => ex_sup c (ren (up v) a) (fun y => by
        have := hc y
        rw [inst_ext] at this
        exact this))

theorem lind_safe : Safe LS := fun φ v => ⟨ren v φ, val_lind φ v⟩

def Valid (Γ : List Fm) (φ : Fm) : Prop :=
  ∀ M : Str, Safe M → ∀ (v : Nat → M.D) (c : M.H.car),
    (∀ γ x, γ ∈ Γ → Val M γ v x → M.H.le c x) → ∀ y, Val M φ v y → M.H.le c y

def bigConj : List Fm → Fm
  | [] => .imp .bot .bot
  | a :: Γ => .conj a (bigConj Γ)

theorem big_mem {γ : Fm} : (Γ : List Fm) → γ ∈ Γ → Pf [bigConj Γ] γ
  | [], m => nomatch m
  | _ :: Γ, m => by
    cases m with
    | head => exact .conjL (.hyp (.head _))
    | tail _ m' => exact cut (.conjR (.hyp (.head _))) (big_mem Γ m')

theorem big_intro : (Γ : List Fm) → Pf Γ (bigConj Γ)
  | [] => .impI (.hyp (.head _))
  | _ :: Γ => .conjI (.hyp (.head _)) (weaken (big_intro Γ) (fun _ m => .tail _ m))

theorem soundness {Γ : List Fm} {φ : Fm} (d : Pf Γ φ) : Valid Γ φ := fun M hM => sound d M hM

/-- completeness: valid in every safe Heyting-valued structure ⟹ derivable -/
theorem completeness {Γ : List Fm} {φ : Fm} (h : Valid Γ φ) : Pf Γ φ := by
  have key : Pf [bigConj Γ] (ren (fun n => n) φ) :=
    h LS lind_safe (fun n => n) (bigConj Γ) (fun γ x m hx =>
      cut (big_mem Γ m) (by
        have e := val_le (M := LS) γ (val_lind γ (fun n => n)) hx
        rw [ren_id] at e
        exact e)) _ (val_lind φ (fun n => n))
  rw [ren_id] at key
  exact cut (big_intro Γ) key

theorem complete_iff (Γ : List Fm) (φ : Fm) : Pf Γ φ ↔ Valid Γ φ := ⟨soundness, completeness⟩

end FO

end Found

#print axioms Found.FO.ren_ren
#print axioms Found.FO.ren_inst
#print axioms Found.FO.pf_ren
#print axioms Found.FO.weaken
#print axioms Found.FO.all_inf
#print axioms Found.FO.ex_sup
#print axioms Found.FO.val_le
#print axioms Found.FO.sound
#print axioms Found.FO.val_lind
#print axioms Found.FO.completeness
#print axioms Found.FO.complete_iff
#print axioms Found.FO.mapL_ext
#print axioms Found.FO.mapL_comp
#print axioms Found.FO.up_ext
#print axioms Found.FO.up_comp
#print axioms Found.FO.ren_ext
#print axioms Found.FO.ren_shift
#print axioms Found.FO.mapF_sh
#print axioms Found.FO.mem_mapF
#print axioms Found.FO.le_sumN
#print axioms Found.FO.mapL_bound
#print axioms Found.FO.up_bound
#print axioms Found.FO.ren_bound
#print axioms Found.FO.ren_id
#print axioms Found.FO.ltb_true
#print axioms Found.FO.ltb_false
#print axioms Found.FO.eqb_refl
#print axioms Found.FO.ltb_irrefl
#print axioms Found.FO.sig_lt
#print axioms Found.FO.sig_N
#print axioms Found.FO.sig_shift
#print axioms Found.FO.sig_inst
#print axioms Found.FO.mem_sh
#print axioms Found.FO.sub_sh
#print axioms Found.FO.sub_cons
#print axioms Found.FO.distrib
#print axioms Found.FO.mapD_ext
#print axioms Found.FO.ext_ext
#print axioms Found.FO.val_ext
#print axioms Found.FO.mapD_mapL
#print axioms Found.FO.ext_up
#print axioms Found.FO.val_ren_mp
#print axioms Found.FO.val_ren_mpr
#print axioms Found.FO.val_inst
#print axioms Found.FO.val_shift
#print axioms Found.FO.cut
#print axioms Found.FO.sub_one
#print axioms Found.FO.mapD_mapL'
#print axioms Found.FO.inst_ext
#print axioms Found.FO.lind_safe
#print axioms Found.FO.big_mem
#print axioms Found.FO.big_intro
#print axioms Found.FO.soundness
