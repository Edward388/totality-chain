/-
  T208 (L2) slices L2b, L2c. found/FOCompact —
  * Löwenheim–Skolem (Heyting-valued form): validity in all safe structures
    equals validity in the single Lindenbaum structure, whose domain is ℕ.
  * Compactness / strong completeness for a theory T of sentences (possibly
    infinite): if every safe structure in which c lies below the values of
    all of T also has c below φ's value, then φ is derivable from finitely
    many members of T.  Built from the T-relative Lindenbaum structure
    (a ≤ b iff some finite part Γ of T gives a, Γ ⊢ b).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.FOCompleteness

namespace Found

namespace FO

/-! ## Löwenheim–Skolem -/

def ValidIn (M : Str) (Γ : List Fm) (φ : Fm) : Prop :=
  ∀ (v : Nat → M.D) (c : M.H.car), (∀ γ x, γ ∈ Γ → Val M γ v x → M.H.le c x) → ∀ y, Val M φ v y → M.H.le c y

theorem complete_LS {Γ : List Fm} {φ : Fm} (h : ValidIn LS Γ φ) : Pf Γ φ := by
  have key : Pf [bigConj Γ] (ren (fun n => n) φ) :=
    h (fun n => n) (bigConj Γ) (fun γ x m hx =>
      cut (big_mem Γ m) (by
        have e := val_le (M := LS) γ (val_lind γ (fun n => n)) hx
        rw [ren_id] at e
        exact e)) _ (val_lind φ (fun n => n))
  rw [ren_id] at key
  exact cut (big_intro Γ) key

/-- a consequence valid in the countable (domain ℕ) Lindenbaum structure is valid everywhere -/
theorem lowenheim_skolem (Γ : List Fm) (φ : Fm) : ValidIn LS Γ φ ↔ Valid Γ φ :=
  ⟨fun h => soundness (complete_LS h), fun h => h LS lind_safe⟩

/-! ## T-relative Lindenbaum structure -/

def Ctx (T : Fm → Prop) (Γ : List Fm) : Prop := ∀ γ, γ ∈ Γ → T γ

theorem mem_app_inv' {a : Fm} : (l k : List Fm) → a ∈ l ++ k → a ∈ l ∨ a ∈ k
  | [], _, m => Or.inr m
  | _ :: l, k, m => by
    cases m with
    | head => exact Or.inl (.head _)
    | tail _ m' => exact (mem_app_inv' l k m').elim (fun h => Or.inl (.tail _ h)) Or.inr

theorem mem_app_l' {a : Fm} : (l k : List Fm) → a ∈ l → a ∈ l ++ k
  | _ :: _, _, .head _ => .head _
  | _ :: l, k, .tail _ m => .tail _ (mem_app_l' l k m)

theorem mem_app_r' {a : Fm} : (l k : List Fm) → a ∈ k → a ∈ l ++ k
  | [], _, m => m
  | _ :: l, k, m => .tail _ (mem_app_r' l k m)

theorem ctx_app {T : Fm → Prop} {Γ Δ : List Fm} (h1 : Ctx T Γ) (h2 : Ctx T Δ) : Ctx T (Γ ++ Δ) :=
  fun γ m => (mem_app_inv' Γ Δ m).elim (h1 γ) (h2 γ)

theorem sub_l (a : Fm) (Γ Δ : List Fm) : Sub (a :: Γ) (a :: (Γ ++ Δ)) := fun b m => by
  cases m with
  | head => exact .head _
  | tail _ m' => exact .tail _ (mem_app_l' Γ Δ m')

theorem sub_r (a : Fm) (Γ Δ : List Fm) : Sub (a :: Δ) (a :: (Γ ++ Δ)) := fun b m => by
  cases m with
  | head => exact .head _
  | tail _ m' => exact .tail _ (mem_app_r' Γ Δ m')

theorem cutC {Γ : List Fm} {a b c : Fm} (h1 : Pf (a :: Γ) b) (h2 : Pf (b :: Γ) c) : Pf (a :: Γ) c :=
  .impE (weaken (Pf.impI h2) (fun _ m => .tail _ m)) h1

theorem ctx_nil (T : Fm → Prop) : Ctx T [] := fun _ m => nomatch m

def LT (T : Fm → Prop) : HA.{0} where
  car := Fm
  le a b := ∃ Γ, Ctx T Γ ∧ Pf (a :: Γ) b
  le_refl _ := ⟨[], ctx_nil T, .hyp (.head _)⟩
  le_trans := fun ⟨Γ, hΓ, h1⟩ ⟨Δ, hΔ, h2⟩ =>
    ⟨Γ ++ Δ, ctx_app hΓ hΔ, cutC (weaken h1 (sub_l _ Γ Δ)) (weaken h2 (sub_r _ Γ Δ))⟩
  top := .imp .bot .bot
  bot := .bot
  meet := .conj
  join := .disj
  imp := .imp
  le_top _ := ⟨[], ctx_nil T, .impI (.hyp (.head _))⟩
  bot_le _ := ⟨[], ctx_nil T, .botE (.hyp (.head _))⟩
  meet_l _ _ := ⟨[], ctx_nil T, .conjL (.hyp (.head _))⟩
  meet_r _ _ := ⟨[], ctx_nil T, .conjR (.hyp (.head _))⟩
  meet_univ := fun ⟨Γ, hΓ, h1⟩ ⟨Δ, hΔ, h2⟩ =>
    ⟨Γ ++ Δ, ctx_app hΓ hΔ, .conjI (weaken h1 (sub_l _ Γ Δ)) (weaken h2 (sub_r _ Γ Δ))⟩
  join_l _ _ := ⟨[], ctx_nil T, .disjL (.hyp (.head _))⟩
  join_r _ _ := ⟨[], ctx_nil T, .disjR (.hyp (.head _))⟩
  join_univ := fun ⟨Γ, hΓ, h1⟩ ⟨Δ, hΔ, h2⟩ =>
    ⟨Γ ++ Δ, ctx_app hΓ hΔ, .disjE (.hyp (.head _))
      (weaken h1 (fun b m => by
        cases m with
        | head => exact .head _
        | tail _ m' => exact .tail _ (.tail _ (mem_app_l' Γ Δ m'))))
      (weaken h2 (fun b m => by
        cases m with
        | head => exact .head _
        | tail _ m' => exact .tail _ (.tail _ (mem_app_r' Γ Δ m'))))⟩
  imp_adj := ⟨fun ⟨Γ, hΓ, h⟩ => ⟨Γ, hΓ, .impI (.impE (weaken (Pf.impI h) (fun _ m => .tail _ (.tail _ m)))
      (.conjI (.hyp (.tail _ (.head _))) (.hyp (.head _))))⟩,
    fun ⟨Γ, hΓ, h⟩ => ⟨Γ, hΓ, .impE (cutC (.conjL (.hyp (.head _))) (weaken h (fun b m => by
        cases m with
        | head => exact .head _
        | tail _ m' => exact .tail _ m'))) (.conjR (.hyp (.head _)))⟩⟩

/-! ## sentences, quantifier lemmas relative to T -/

def Sent (T : Fm → Prop) : Prop := ∀ γ, T γ → bound γ = 0

theorem ren_closed (ρ : Nat → Nat) (γ : Fm) (h : bound γ = 0) : ren ρ γ = γ :=
  (ren_bound γ (σ := fun n => n) (fun n hn => absurd (h ▸ hn) (Nat.not_lt_zero n))).trans (ren_id γ)

theorem mapF_closed {T : Fm → Prop} (hT : Sent T) (ρ : Nat → Nat) : (Γ : List Fm) → Ctx T Γ → mapF ρ Γ = Γ
  | [], _ => rfl
  | γ :: Γ, h => by
    show ren ρ γ :: mapF ρ Γ = γ :: Γ
    rw [ren_closed ρ γ (hT γ (h γ (.head _))), mapF_closed hT ρ Γ (fun g m => h g (.tail _ m))]

theorem all_inf_T {T : Fm → Prop} (hT : Sent T) (ψ a : Fm)
    (h : ∀ y, ∃ Γ, Ctx T Γ ∧ Pf (ψ :: Γ) (inst y a)) : ∃ Γ, Ctx T Γ ∧ Pf (ψ :: Γ) (.all a) :=
  match h (bound ψ + bound a) with
  | ⟨Γ, hΓ, d⟩ => by
    have hN := pf_ren d (sig (bound ψ + bound a))
    rw [sig_inst _ a (Nat.le_succ_of_le (Nat.le_add_left _ _))] at hN
    have e : mapF (sig (bound ψ + bound a)) (ψ :: Γ) = sh (ψ :: Γ) := by
      show ren (sig (bound ψ + bound a)) ψ :: mapF (sig (bound ψ + bound a)) Γ = shift ψ :: mapF Nat.succ Γ
      rw [sig_shift _ ψ (Nat.le_add_right _ _), mapF_closed hT _ Γ hΓ, mapF_closed hT _ Γ hΓ]
    rw [e] at hN
    exact ⟨Γ, hΓ, .allI hN⟩

theorem ex_sup_T {T : Fm → Prop} (hT : Sent T) (ψ a : Fm)
    (h : ∀ y, ∃ Γ, Ctx T Γ ∧ Pf (inst y a :: Γ) ψ) : ∃ Γ, Ctx T Γ ∧ Pf (.ex a :: Γ) ψ :=
  match h (bound ψ + bound a) with
  | ⟨Γ, hΓ, d⟩ => by
    have hN := pf_ren d (sig (bound ψ + bound a))
    have e : mapF (sig (bound ψ + bound a)) (inst (bound ψ + bound a) a :: Γ) = a :: Γ := by
      show ren (sig (bound ψ + bound a)) (inst (bound ψ + bound a) a) :: mapF (sig (bound ψ + bound a)) Γ = a :: Γ
      rw [sig_inst _ a (Nat.le_succ_of_le (Nat.le_add_left _ _)), mapF_closed hT _ Γ hΓ]
    rw [e, sig_shift _ ψ (Nat.le_add_right _ _)] at hN
    have e2 : sh (Fm.ex a :: Γ) = shift (.ex a) :: Γ := by
      show shift (.ex a) :: mapF Nat.succ Γ = _
      rw [mapF_closed hT _ Γ hΓ]
    refine ⟨Γ, hΓ, .exE (.hyp (.head _)) ?_⟩
    rw [e2]
    exact weaken hN (fun b m => by
      cases m with
      | head => exact .head _
      | tail _ m' => exact .tail _ (.tail _ m'))

def LST (T : Fm → Prop) : Str := ⟨LT T, Nat, fun r l => .atom r l⟩

theorem val_lindT {T : Fm → Prop} (hT : Sent T) : (φ : Fm) → (v : Nat → Nat) → Val (LST T) φ v (ren v φ)
  | .atom r l, v => by
    show Val (LST T) (.atom r l) v (Fm.atom r (mapL v l))
    rw [← mapD_mapL']
    exact .atom
  | .bot, _ => .bot
  | .conj a b, v => .conj (val_lindT hT a v) (val_lindT hT b v)
  | .disj a b, v => .disj (val_lindT hT a v) (val_lindT hT b v)
  | .imp a b, v => .imp (val_lindT hT a v) (val_lindT hT b v)
  | .all a, v => .all (fun d => ren (ext v d) a) (fun d => val_lindT hT a (ext v d))
      (fun (d : Nat) => ⟨[], ctx_nil T, by
        show Pf [Fm.all (ren (up v) a)] (ren (ext (D := Nat) v d) a)
        rw [inst_ext]
        exact .allE d (.hyp (.head _))⟩)
      (fun c hc => all_inf_T hT c (ren (up v) a) (fun (y : Nat) =>
        match hc y with
        | ⟨Γ, hΓ, h⟩ => ⟨Γ, hΓ, by
          have h' : Pf (c :: Γ) (ren (ext (D := Nat) v y) a) := h
          rw [inst_ext] at h'
          exact h'⟩))
  | .ex a, v => .ex (fun d => ren (ext v d) a) (fun d => val_lindT hT a (ext v d))
      (fun (d : Nat) => ⟨[], ctx_nil T, by
        show Pf [ren (ext (D := Nat) v d) a] (Fm.ex (ren (up v) a))
        rw [inst_ext]
        exact .exI d (.hyp (.head _))⟩)
      (fun c hc => ex_sup_T hT c (ren (up v) a) (fun (y : Nat) =>
        match hc y with
        | ⟨Γ, hΓ, h⟩ => ⟨Γ, hΓ, by
          have h' : Pf (ren (ext (D := Nat) v y) a :: Γ) c := h
          rw [inst_ext] at h'
          exact h'⟩))

theorem lindT_safe {T : Fm → Prop} (hT : Sent T) : Safe (LST T) := fun φ v => ⟨ren v φ, val_lindT hT φ v⟩

/-- semantic consequence from a (possibly infinite) theory -/
def TValid (T : Fm → Prop) (φ : Fm) : Prop :=
  ∀ M : Str, Safe M → ∀ (v : Nat → M.D) (c : M.H.car),
    (∀ γ x, T γ → Val M γ v x → M.H.le c x) → ∀ y, Val M φ v y → M.H.le c y

/-- compactness (strong completeness): a semantic consequence of a theory of
  sentences follows from finitely many of its members -/
theorem compactness {T : Fm → Prop} (hT : Sent T) {φ : Fm} (h : TValid T φ) :
    ∃ Γ, Ctx T Γ ∧ Pf Γ φ := by
  have key := h (LST T) (lindT_safe hT) (fun n => n) (.imp .bot .bot) (fun γ x hγ hx =>
    match val_le (M := LST T) γ (val_lindT hT γ (fun n => n)) hx with
    | ⟨Γ', hΓ', d⟩ => ⟨γ :: Γ', fun g m => by
        cases m with
        | head => exact hγ
        | tail _ m' => exact hΓ' g m', by
        rw [ren_id] at d
        exact weaken d (fun b m => by
          cases m with
          | head => exact .tail _ (.head _)
          | tail _ m' => exact .tail _ (.tail _ m'))⟩) _ (val_lindT hT φ (fun n => n))
  match key with
  | ⟨Γ, hΓ, d⟩ => exact ⟨Γ, hΓ, .impE (.impI (by rw [ren_id] at d; exact d)) (.impI (.hyp (.head _)))⟩

/-- and conversely (soundness for theories) -/
theorem compactness_converse {T : Fm → Prop} {φ : Fm} (h : ∃ Γ, Ctx T Γ ∧ Pf Γ φ) : TValid T φ :=
  fun M hM v c hc y hy => match h with
  | ⟨_, hΓ, d⟩ => sound d M hM v c (fun γ x m hx => hc γ x (hΓ γ m) hx) y hy

end FO

end Found

#print axioms Found.FO.lowenheim_skolem
#print axioms Found.FO.LT
#print axioms Found.FO.all_inf_T
#print axioms Found.FO.ex_sup_T
#print axioms Found.FO.val_lindT
#print axioms Found.FO.compactness
#print axioms Found.FO.compactness_converse
#print axioms Found.FO.complete_LS
#print axioms Found.FO.mem_app_inv'
#print axioms Found.FO.mem_app_l'
#print axioms Found.FO.mem_app_r'
#print axioms Found.FO.ctx_app
#print axioms Found.FO.sub_l
#print axioms Found.FO.sub_r
#print axioms Found.FO.cutC
#print axioms Found.FO.ctx_nil
#print axioms Found.FO.ren_closed
#print axioms Found.FO.mapF_closed
#print axioms Found.FO.lindT_safe
