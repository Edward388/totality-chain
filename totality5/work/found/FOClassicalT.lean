/-
  T208 (L2), infinite theories. found/FOClassicalT — Gödel's
  completeness theorem for an arbitrary, possibly infinite, theory T (a
  predicate on formulas, no closedness condition: a member stands for its
  universal closure) in the classical point (excluded middle and choice as
  the data of found/ClassicalPoint, not as Lean axioms):
  * classical derivability: natural deduction (found/FOCompleteness) from
    instances of excluded middle and their universal closures;
  * two-valued Tarski semantics over any domain;
  * soundness: derivable ⟹ true in every two-valued structure;
  * the axioms are the excluded-middle instances and all renamings of
    members of T, with their universal closures; a model of T makes every
    member true under every valuation;
  * completeness (completenessT): true in every model of T ⟹ derivable from
    finitely many axioms (so also compactness), by a
    Henkin construction: formulas are enumerated (an injective code into ℕ
    through the Hessenberg pairing), a consistent list is extended step by
    step deciding each formula, with a witness variable for every ∃ added and
    a counter-witness for every ∀ refuted (fresh-variable renaming moves the
    used excluded-middle instances under the quantifier), and the term model
    on ℕ satisfies exactly the formulas collected (truth lemma).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.FOCompact
import found.Hessenberg

namespace Found

namespace FOCT

open FO CP Card

/-! ## classical derivability -/

def neg (a : Fm) : Fm := .imp a .bot
def lemF (a : Fm) : Fm := .disj a (neg a)

def clo : Nat → Fm → Fm
  | 0, a => a
  | j + 1, a => .all (clo j a)

/-- the axioms: excluded-middle instances and renamings of members of the theory -/
def Ax (T : Fm → Prop) (a : Fm) : Prop := (∃ b, a = lemF b) ∨ (∃ b σ, T b ∧ a = ren σ b)
def InT (T : Fm → Prop) (δ : Fm) : Prop := ∃ j a, Ax T a ∧ δ = clo j a
def CtxT (T : Fm → Prop) (Δ : List Fm) : Prop := ∀ δ, δ ∈ Δ → InT T δ

/-- derivable from finitely many closures of axioms -/
def PC (T : Fm → Prop) (S : List Fm) (φ : Fm) : Prop := ∃ Δ, CtxT T Δ ∧ Pf (Δ ++ S) φ

def Con (T : Fm → Prop) (S : List Fm) : Prop := ¬ PC T S .bot

variable {T : Fm → Prop}

theorem pc_of {S : List Fm} {φ : Fm} (d : Pf S φ) : PC T S φ := ⟨[], ⟨(fun _ m => nomatch m), d⟩⟩

/-! ## list and context helpers -/

theorem sub_trans' {A B C : List Fm} (h1 : Sub A B) (h2 : Sub B C) : Sub A C := fun a m => h2 a (h1 a m)
theorem sub_tl (y : Fm) (A : List Fm) : Sub A (y :: A) := fun _ m => .tail _ m
theorem sub_appL' (A B : List Fm) : Sub A (A ++ B) := fun _ m => mem_app_l' A B m
theorem sub_appR' (A B : List Fm) : Sub B (A ++ B) := fun _ m => mem_app_r' A B m
theorem sub_app_of {A B T : List Fm} (h1 : Sub A T) (h2 : Sub B T) : Sub (A ++ B) T := fun a m =>
  (mem_app_inv' A B m).elim (h1 a) (h2 a)
theorem sub_cons_of {x : Fm} {A T : List Fm} (hx : x ∈ T) (h : Sub A T) : Sub (x :: A) T := fun a m => by
  cases m with
  | head => exact hx
  | tail _ m' => exact h a m'
theorem sub_nil (T : List Fm) : Sub [] T := fun _ m => nomatch m

theorem ctx_app' {A B : List Fm} (h1 : CtxT T A) (h2 : CtxT T B) : CtxT T (A ++ B) := fun a m =>
  (mem_app_inv' A B m).elim (h1 a) (h2 a)
theorem ctx_cons {x : Fm} {A : List Fm} (hx : InT T x) (h : CtxT T A) : CtxT T (x :: A) := fun a m => by
  cases m with
  | head => exact hx
  | tail _ m' => exact h a m'
theorem lem_in (a : Fm) : InT T (lemF a) := ⟨0, lemF a, Or.inl ⟨a, rfl⟩, rfl⟩

theorem mapF_app (ρ : Nat → Nat) : (A B : List Fm) → mapF ρ (A ++ B) = mapF ρ A ++ mapF ρ B
  | [], _ => rfl
  | a :: A, B => congrArg (List.cons (ren ρ a)) (mapF_app ρ A B)

theorem mem_mapF_inv (ρ : Nat → Nat) {a : Fm} : (Γ : List Fm) → a ∈ mapF ρ Γ → ∃ b, b ∈ Γ ∧ a = ren ρ b
  | [], m => nomatch m
  | b :: Γ, m => by
    cases m with
    | head => exact ⟨b, .head _, rfl⟩
    | tail _ m' => exact match mem_mapF_inv ρ Γ m' with | ⟨c, hc, e⟩ => ⟨c, .tail _ hc, e⟩

def upn : Nat → (Nat → Nat) → (Nat → Nat)
  | 0, ρ => ρ
  | j + 1, ρ => upn j (up ρ)

theorem ren_clo : (j : Nat) → (ρ : Nat → Nat) → (x : Fm) → ren ρ (clo j x) = clo j (ren (upn j ρ) x)
  | 0, _, _ => rfl
  | j + 1, ρ, x => by
    show Fm.all (ren (up ρ) (clo j x)) = Fm.all (clo j (ren (upn j (up ρ)) x))
    rw [ren_clo j (up ρ) x]

theorem ax_ren (σ : Nat → Nat) {a : Fm} (h : Ax T a) : Ax T (ren σ a) :=
  match h with
  | .inl ⟨b, e⟩ => .inl ⟨ren σ b, by rw [e]; rfl⟩
  | .inr ⟨b, τ, hb, e⟩ => .inr ⟨b, fun n => σ (τ n), hb, by rw [e, ren_ren]⟩

theorem inT_ren (ρ : Nat → Nat) {δ : Fm} (h : InT T δ) : InT T (ren ρ δ) :=
  match h with
  | ⟨j, a, ha, e⟩ => ⟨j, ren (upn j ρ) a, ax_ren (upn j ρ) ha, by rw [e, ren_clo]⟩

theorem ctx_ren (ρ : Nat → Nat) {Δ : List Fm} (h : CtxT T Δ) : CtxT T (mapF ρ Δ) := fun _ m =>
  match mem_mapF_inv ρ Δ m with
  | ⟨b, hb, e⟩ => e ▸ inT_ren ρ (h b hb)

def allL : List Fm → List Fm
  | [] => []
  | δ :: Δ => .all δ :: allL Δ

theorem ctx_allL : {Δ : List Fm} → CtxT T Δ → CtxT T (allL Δ)
  | [], _ => fun _ m => nomatch m
  | _ :: Δ, h => ctx_cons (match h _ (.head _) with
      | ⟨j, a, ha, e⟩ => ⟨j + 1, a, ha, by rw [e]; rfl⟩) (ctx_allL (fun b m => h b (.tail _ m)))

theorem mem_allL {δ : Fm} : (Δ : List Fm) → δ ∈ Δ → Fm.all δ ∈ allL Δ
  | [], m => nomatch m
  | _ :: Δ, m => by
    cases m with
    | head => exact .head _
    | tail _ m' => exact .tail _ (mem_allL Δ m')

theorem inst0_shift (δ : Fm) : inst 0 (ren (up Nat.succ) δ) = δ := by
  unfold inst
  rw [ren_ren]
  exact (ren_ext δ (σ := fun n => n) (fun n => match n with
    | 0 => rfl
    | _ + 1 => rfl)).trans (ren_id δ)

/-- the closures, shifted under a binder, give back the instances -/
theorem pf_allL (Δ T : List Fm) (h : Sub (sh (allL Δ)) T) : ∀ δ, δ ∈ Δ → Pf T δ := fun δ m => by
  have m1 : shift (Fm.all δ) ∈ sh (allL Δ) := mem_mapF Nat.succ _ (mem_allL Δ m)
  have p : Pf T (Fm.all (ren (up Nat.succ) δ)) := .hyp (h _ m1)
  have q := Pf.allE 0 p
  rw [inst0_shift] at q
  exact q

/-- discharge hypotheses that are derivable -/
theorem discharge : (Δ : List Fm) → {L T : List Fm} → {φ : Fm} → Pf (Δ ++ L) φ → Sub L T →
    (∀ δ, δ ∈ Δ → Pf T δ) → Pf T φ
  | [], _, _, _, d, hL, _ => weaken d hL
  | δ :: Δ, _, _, _, d, hL, hΔ =>
    .impE (discharge Δ (Pf.impI d) hL (fun b m => hΔ b (.tail _ m))) (hΔ δ (.head _))

def boundL : List Fm → Nat
  | [] => 0
  | a :: S => bound a + boundL S

theorem bound_le : (S : List Fm) → {s : Fm} → s ∈ S → bound s ≤ boundL S
  | [], _, m => nomatch m
  | _ :: S, _, m => by
    cases m with
    | head => exact Nat.le_add_right _ _
    | tail _ m' => exact Nat.le_trans (bound_le S m') (Nat.le_add_left _ _)

theorem mapF_sig (N : Nat) : (S : List Fm) → (∀ s, s ∈ S → bound s ≤ N) → mapF (sig N) S = sh S
  | [], _ => rfl
  | a :: S, h => by
    show ren (sig N) a :: mapF (sig N) S = shift a :: sh S
    rw [sig_shift N a (h a (.head _)), mapF_sig N S (fun s m => h s (.tail _ m))]

/-! ## consistency steps -/

variable (K : Classical') (T)

theorem con_mono {S S' : List Fm} (h : Con T S') (hs : Sub S S') : Con T S := fun ⟨Δ, c, d⟩ =>
  h ⟨Δ, c, weaken d (sub_app_of (sub_appL' Δ S') (sub_trans' hs (sub_appR' Δ S')))⟩

include K in
/-- deciding a formula keeps consistency -/
theorem decide_con (S : List Fm) (ψ : Fm) (h : Con T S) : Con T (ψ :: S) ∨ Con T (neg ψ :: S) :=
  (K.lem (Con T (ψ :: S))).elim Or.inl (fun h1 => (K.lem (Con T (neg ψ :: S))).elim Or.inr (fun h2 =>
    (h (match dne K _ h1, dne K _ h2 with
      | ⟨Δ1, c1, d1⟩, ⟨Δ2, c2, d2⟩ =>
        let T := lemF ψ :: ((Δ1 ++ Δ2) ++ S)
        ⟨lemF ψ :: (Δ1 ++ Δ2), ctx_cons (lem_in ψ) (ctx_app' c1 c2),
          .disjE (.hyp (.head _))
            (weaken d1 (sub_app_of (sub_trans' (sub_appL' Δ1 Δ2) (sub_trans' (sub_appL' _ S)
                (sub_trans' (sub_tl _ _) (sub_tl _ T))))
              (sub_cons_of (.head _) (sub_trans' (sub_appR' _ S) (sub_trans' (sub_tl _ _) (sub_tl _ T))))))
            (weaken d2 (sub_app_of (sub_trans' (sub_appR' Δ1 Δ2) (sub_trans' (sub_appL' _ S)
                (sub_trans' (sub_tl _ _) (sub_tl _ T))))
              (sub_cons_of (.head _) (sub_trans' (sub_appR' _ S) (sub_trans' (sub_tl _ _) (sub_tl _ T))))))⟩)).elim))

include K in
/-- a consistent ∃ has a consistent witness -/
theorem henkin_ex (S : List Fm) (a : Fm) (h : Con T (.ex a :: S)) : ∃ y, Con T (inst y a :: S) := by
  refine dne K _ (fun hn => h ?_)
  have hy : PC T (inst (boundL (.ex a :: S)) a :: S) .bot := dne K _ (fun hc => hn ⟨_, hc⟩)
  match hy with
  | ⟨Δ, cΔ, d⟩ =>
    have hbS : ∀ s, s ∈ S → bound s ≤ boundL (.ex a :: S) := fun s m => bound_le _ (.tail _ m)
    have hba : bound a ≤ boundL (.ex a :: S) + 1 := Nat.le_succ_of_le (bound_le (.ex a :: S) (s := .ex a) (.head _))
    have d1 := pf_ren d (sig (boundL (.ex a :: S)))
    rw [mapF_app] at d1
    have e1 : mapF (sig (boundL (.ex a :: S))) (inst (boundL (.ex a :: S)) a :: S) = a :: sh S := by
      show ren (sig _) (inst _ a) :: mapF (sig _) S = a :: sh S
      rw [sig_inst _ a hba, mapF_sig _ S hbS]
    rw [e1] at d1
    let Δ' := mapF (sig (boundL (.ex a :: S))) Δ
    let Γ := allL Δ' ++ .ex a :: S
    have sS : Sub S Γ := sub_trans' (sub_tl _ _) (sub_appR' _ _)
    have d2 : Pf (a :: sh Γ) .bot := discharge Δ' d1 (sub_cons a (sub_sh sS))
      (pf_allL Δ' _ (sub_trans' (sub_sh (sub_appL' _ _)) (sub_tl _ _)))
    exact ⟨allL Δ', ctx_allL (ctx_ren _ cΔ), .exE (.hyp (mem_app_r' _ _ (.head _))) d2⟩

include K in
/-- a consistent refuted ∀ has a consistent counter-witness -/
theorem henkin_all (S : List Fm) (b : Fm) (h : Con T (neg (.all b) :: S)) : ∃ y, Con T (neg (inst y b) :: S) := by
  refine dne K _ (fun hn => h ?_)
  have hy : PC T (neg (inst (boundL (neg (.all b) :: S)) b) :: S) .bot := dne K _ (fun hc => hn ⟨_, hc⟩)
  match hy with
  | ⟨Δ, cΔ, d⟩ =>
    have hbS : ∀ s, s ∈ S → bound s ≤ boundL (neg (.all b) :: S) := fun s m => bound_le _ (.tail _ m)
    have hbb : bound b ≤ boundL (neg (.all b) :: S) + 1 := Nat.le_succ_of_le (bound_le (neg (.all b) :: S) (s := neg (.all b)) (.head _))
    have d1 := pf_ren d (sig (boundL (neg (.all b) :: S)))
    rw [mapF_app] at d1
    have e1 : mapF (sig (boundL (neg (.all b) :: S))) (neg (inst (boundL (neg (.all b) :: S)) b) :: S) =
        neg b :: sh S := by
      show neg (ren (sig _) (inst _ b)) :: mapF (sig _) S = neg b :: sh S
      rw [sig_inst _ b hbb, mapF_sig _ S hbS]
    rw [e1] at d1
    let Δ' := mapF (sig (boundL (neg (.all b) :: S))) Δ
    have d2 : Pf ((lemF b :: Δ') ++ sh S) b :=
      .disjE (.hyp (.head _)) (.hyp (.head _)) (.botE (weaken d1
        (sub_app_of (sub_trans' (sub_appL' Δ' (sh S)) (sub_trans' (sub_tl _ _) (sub_tl _ _)))
          (sub_cons_of (.head _) (sub_trans' (sub_appR' Δ' (sh S)) (sub_trans' (sub_tl _ _) (sub_tl _ _)))))))
    let Δ2 := lemF b :: Δ'
    let Γ := allL Δ2 ++ neg (.all b) :: S
    have sS : Sub S Γ := sub_trans' (sub_tl _ _) (sub_appR' _ _)
    have d3 : Pf (sh Γ) b := discharge Δ2 d2 (sub_sh sS) (pf_allL Δ2 _ (sub_sh (sub_appL' _ _)))
    exact ⟨allL Δ2, ctx_allL (ctx_cons (lem_in b) (ctx_ren _ cΔ)),
      .impE (.hyp (mem_app_r' _ _ (.head _))) (.allI d3)⟩

/-! ## enumeration of formulas -/

def pr (n : Nat × Nat) : Nat :=
  K.ch (fun F : Nat × Nat → Nat => Inj F) (Hess.hessenberg K (e := fun n : Nat => n) (fun _ _ h => h)) n

theorem pr_inj : Inj (pr K) :=
  K.ch_spec (fun F : Nat × Nat → Nat => Inj F) (Hess.hessenberg K (e := fun n : Nat => n) (fun _ _ h => h))

def encL : List Nat → Nat
  | [] => pr K (0, 0)
  | x :: l => pr K (1, pr K (x, encL l))

def enc : Fm → Nat
  | .atom r l => pr K (0, pr K (r, encL K l))
  | .bot => pr K (1, 0)
  | .conj a b => pr K (2, pr K (enc a, enc b))
  | .disj a b => pr K (3, pr K (enc a, enc b))
  | .imp a b => pr K (4, pr K (enc a, enc b))
  | .all a => pr K (5, enc a)
  | .ex a => pr K (6, enc a)

theorem pair_eq {a b c d : Nat} (h : (a, b) = (c, d)) : a = c ∧ b = d :=
  ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

theorem encL_inj : (l m : List Nat) → encL K l = encL K m → l = m
  | [], [], _ => rfl
  | [], _ :: _, h => Bool.noConfusion (congrArg (fun p : Nat × Nat => Nat.beq p.1 0) (pr_inj K _ _ h))
  | _ :: _, [], h => Bool.noConfusion (congrArg (fun p : Nat × Nat => Nat.beq p.1 1) (pr_inj K _ _ h))
  | x :: l, y :: m, h => by
    have h2 := (pair_eq (pr_inj K _ _ h)).2
    have h3 := pair_eq (pr_inj K _ _ h2)
    rw [h3.1, encL_inj l m h3.2]

theorem enc_inj (φ : Fm) : ∀ ψ, enc K φ = enc K ψ → φ = ψ := by
  induction φ with
  | atom r l =>
    intro ψ h
    cases ψ <;> (try exact Bool.noConfusion (congrArg (fun p : Nat × Nat => Nat.beq p.1 0) (pr_inj K _ _ h)))
    have h3 := pair_eq (pr_inj K _ _ (pair_eq (pr_inj K _ _ h)).2)
    rw [h3.1, encL_inj K _ _ h3.2]
  | bot =>
    intro ψ h
    cases ψ <;> (try exact Bool.noConfusion (congrArg (fun p : Nat × Nat => Nat.beq p.1 1) (pr_inj K _ _ h)))
    rfl
  | conj a b iha ihb =>
    intro ψ h
    cases ψ <;> (try exact Bool.noConfusion (congrArg (fun p : Nat × Nat => Nat.beq p.1 2) (pr_inj K _ _ h)))
    have h3 := pair_eq (pr_inj K _ _ (pair_eq (pr_inj K _ _ h)).2)
    rw [iha _ h3.1, ihb _ h3.2]
  | disj a b iha ihb =>
    intro ψ h
    cases ψ <;> (try exact Bool.noConfusion (congrArg (fun p : Nat × Nat => Nat.beq p.1 3) (pr_inj K _ _ h)))
    have h3 := pair_eq (pr_inj K _ _ (pair_eq (pr_inj K _ _ h)).2)
    rw [iha _ h3.1, ihb _ h3.2]
  | imp a b iha ihb =>
    intro ψ h
    cases ψ <;> (try exact Bool.noConfusion (congrArg (fun p : Nat × Nat => Nat.beq p.1 4) (pr_inj K _ _ h)))
    have h3 := pair_eq (pr_inj K _ _ (pair_eq (pr_inj K _ _ h)).2)
    rw [iha _ h3.1, ihb _ h3.2]
  | all a iha =>
    intro ψ h
    cases ψ <;> (try exact Bool.noConfusion (congrArg (fun p : Nat × Nat => Nat.beq p.1 5) (pr_inj K _ _ h)))
    rw [iha _ (pair_eq (pr_inj K _ _ h)).2]
  | ex a iha =>
    intro ψ h
    cases ψ <;> (try exact Bool.noConfusion (congrArg (fun p : Nat × Nat => Nat.beq p.1 6) (pr_inj K _ _ h)))
    rw [iha _ (pair_eq (pr_inj K _ _ h)).2]

theorem dec_ex (n : Nat) : ∃ ψ, (∃ φ, enc K φ = n) → enc K ψ = n :=
  (K.lem (∃ φ, enc K φ = n)).elim (fun ⟨φ, h⟩ => ⟨φ, fun _ => h⟩) (fun hn => ⟨.bot, fun h => (hn h).elim⟩)

def decF (n : Nat) : Fm := K.ch (fun ψ => (∃ φ, enc K φ = n) → enc K ψ = n) (dec_ex K n)

theorem decF_enc (φ : Fm) : decF K (enc K φ) = φ :=
  enc_inj K _ _ (K.ch_spec (fun ψ => (∃ φ', enc K φ' = enc K φ) → enc K ψ = enc K φ) (dec_ex K _) ⟨φ, rfl⟩)

/-! ## the Henkin sequence -/

theorem con_dup {x : Fm} {S : List Fm} (h : Con T (x :: S)) : Con T (x :: x :: S) :=
  con_mono T h (sub_cons_of (.head _) (fun _ m => m))

include K in
theorem wEx_ex (S : List Fm) (a : Fm) : ∃ y, Con T (.ex a :: S) → Con T (inst y a :: .ex a :: S) :=
  (K.lem (Con T (.ex a :: S))).elim
    (fun hc => match henkin_ex T K (.ex a :: S) a (con_dup T hc) with | ⟨y, hy⟩ => ⟨y, fun _ => hy⟩)
    (fun hn => ⟨0, fun h => (hn h).elim⟩)

def wEx (S : List Fm) (a : Fm) : Nat := K.ch _ (wEx_ex T K S a)

include K in
theorem wAll_ex (S : List Fm) (b : Fm) : ∃ y, Con T (neg (.all b) :: S) → Con T (neg (inst y b) :: neg (.all b) :: S) :=
  (K.lem (Con T (neg (.all b) :: S))).elim
    (fun hc => match henkin_all T K (neg (.all b) :: S) b (con_dup T hc) with | ⟨y, hy⟩ => ⟨y, fun _ => hy⟩)
    (fun hn => ⟨0, fun h => (hn h).elim⟩)

def wAll (S : List Fm) (b : Fm) : Nat := K.ch _ (wAll_ex T K S b)

def stepT (S : List Fm) : Fm → List Fm
  | .atom r l => .atom r l :: S
  | .bot => .bot :: S
  | .conj a b => .conj a b :: S
  | .disj a b => .disj a b :: S
  | .imp a b => .imp a b :: S
  | .all a => .all a :: S
  | .ex a => inst (wEx T K S a) a :: .ex a :: S

def stepF (S : List Fm) : Fm → List Fm
  | .atom r l => neg (.atom r l) :: S
  | .bot => neg .bot :: S
  | .conj a b => neg (.conj a b) :: S
  | .disj a b => neg (.disj a b) :: S
  | .imp a b => neg (.imp a b) :: S
  | .all b => neg (inst (wAll T K S b) b) :: neg (.all b) :: S
  | .ex a => neg (.ex a) :: S

def step (S : List Fm) (ψ : Fm) : List Fm := cond (dec K (Con T (ψ :: S))) (stepT T K S ψ) (stepF T K S ψ)

theorem stepT_spec (S : List Fm) : (ψ : Fm) → ψ ∈ stepT T K S ψ ∧ Sub S (stepT T K S ψ)
  | .atom _ _ => ⟨.head _, sub_tl _ _⟩
  | .bot => ⟨.head _, sub_tl _ _⟩
  | .conj _ _ => ⟨.head _, sub_tl _ _⟩
  | .disj _ _ => ⟨.head _, sub_tl _ _⟩
  | .imp _ _ => ⟨.head _, sub_tl _ _⟩
  | .all _ => ⟨.head _, sub_tl _ _⟩
  | .ex _ => ⟨.tail _ (.head _), sub_trans' (sub_tl _ _) (sub_tl _ _)⟩

theorem stepF_spec (S : List Fm) : (ψ : Fm) → neg ψ ∈ stepF T K S ψ ∧ Sub S (stepF T K S ψ)
  | .atom _ _ => ⟨.head _, sub_tl _ _⟩
  | .bot => ⟨.head _, sub_tl _ _⟩
  | .conj _ _ => ⟨.head _, sub_tl _ _⟩
  | .disj _ _ => ⟨.head _, sub_tl _ _⟩
  | .imp _ _ => ⟨.head _, sub_tl _ _⟩
  | .all _ => ⟨.tail _ (.head _), sub_trans' (sub_tl _ _) (sub_tl _ _)⟩
  | .ex _ => ⟨.head _, sub_tl _ _⟩

theorem con_stepT (S : List Fm) : (ψ : Fm) → Con T (ψ :: S) → Con T (stepT T K S ψ)
  | .atom _ _, h => h
  | .bot, h => h
  | .conj _ _, h => h
  | .disj _ _, h => h
  | .imp _ _, h => h
  | .all _, h => h
  | .ex a, h => K.ch_spec (fun y => Con T (.ex a :: S) → Con T (inst y a :: .ex a :: S)) (wEx_ex T K S a) h

theorem con_stepF (S : List Fm) : (ψ : Fm) → Con T (neg ψ :: S) → Con T (stepF T K S ψ)
  | .atom _ _, h => h
  | .bot, h => h
  | .conj _ _, h => h
  | .disj _ _, h => h
  | .imp _ _, h => h
  | .all b, h => K.ch_spec (fun y => Con T (neg (.all b) :: S) → Con T (neg (inst y b) :: neg (.all b) :: S))
      (wAll_ex T K S b) h
  | .ex _, h => h

theorem step_sub (S : List Fm) (ψ : Fm) : Sub S (step T K S ψ) := by
  unfold step
  cases dec K (Con T (ψ :: S)) with
  | true => exact (stepT_spec T K S ψ).2
  | false => exact (stepF_spec T K S ψ).2

theorem con_step (S : List Fm) (ψ : Fm) (h : Con T S) : Con T (step T K S ψ) := by
  unfold step
  cases hd : dec K (Con T (ψ :: S)) with
  | true => exact con_stepT T K S ψ ((dec_spec K _).1 hd)
  | false =>
    have hn : ¬ Con T (ψ :: S) := fun hc => Bool.noConfusion (hd.symm.trans ((dec_spec K _).2 hc))
    exact con_stepF T K S ψ ((decide_con T K S ψ h).elim (fun hc => (hn hc).elim) id)

section Henkin

variable (S0 : List Fm) (c0 : Con T S0)

def seq : Nat → List Fm
  | 0 => S0
  | n + 1 => step T K (seq n) (decF K n)

include c0 in
theorem con_seq : (n : Nat) → Con T (seq T K S0 n)
  | 0 => c0
  | n + 1 => con_step T K _ _ (con_seq n)

theorem sub_seq (n : Nat) : (k : Nat) → Sub (seq T K S0 n) (seq T K S0 (n + k))
  | 0 => fun _ m => m
  | k + 1 => sub_trans' (sub_seq n k) (step_sub T K _ _)

theorem seq_mono {n N : Nat} (h : n ≤ N) : Sub (seq T K S0 n) (seq T K S0 N) := by
  induction h with
  | refl => exact fun _ m => m
  | step _ ih => exact sub_trans' ih (step_sub T K _ _)

def UU (χ : Fm) : Prop := ∃ n, χ ∈ seq T K S0 n

theorem common {a b : Fm} (ha : UU T K S0 a) (hb : UU T K S0 b) : ∃ n, a ∈ seq T K S0 n ∧ b ∈ seq T K S0 n :=
  match ha, hb with
  | ⟨n, hn⟩, ⟨m, hm⟩ => ⟨n + m, seq_mono T K S0 (Nat.le_add_right n m) _ hn,
      seq_mono T K S0 (Nat.le_add_left m n) _ hm⟩

theorem common3 {a b c : Fm} (ha : UU T K S0 a) (hb : UU T K S0 b) (hc : UU T K S0 c) :
    ∃ n, a ∈ seq T K S0 n ∧ b ∈ seq T K S0 n ∧ c ∈ seq T K S0 n :=
  match ha, hb, hc with
  | ⟨n, hn⟩, ⟨m, hm⟩, ⟨k, hk⟩ =>
    ⟨n + m + k, seq_mono T K S0 (Nat.le_trans (Nat.le_add_right n m) (Nat.le_add_right _ k)) _ hn,
      seq_mono T K S0 (Nat.le_trans (Nat.le_add_left m n) (Nat.le_add_right _ k)) _ hm,
      seq_mono T K S0 (Nat.le_add_left k (n + m)) _ hk⟩

theorem decided (ψ : Fm) : UU T K S0 ψ ∨ UU T K S0 (neg ψ) := by
  have : ψ ∈ step T K (seq T K S0 (enc K ψ)) (decF K (enc K ψ)) ∨ neg ψ ∈ step T K (seq T K S0 (enc K ψ)) (decF K (enc K ψ)) := by
    rw [decF_enc]
    unfold step
    cases dec K (Con T (ψ :: seq T K S0 (enc K ψ))) with
    | true => exact Or.inl (stepT_spec T K _ ψ).1
    | false => exact Or.inr (stepF_spec T K _ ψ).1
  exact this.elim (fun h => Or.inl ⟨enc K ψ + 1, h⟩) (fun h => Or.inr ⟨enc K ψ + 1, h⟩)

include c0 in
theorem not_both {χ : Fm} (h1 : UU T K S0 χ) (h2 : UU T K S0 (neg χ)) : False :=
  match common T K S0 h1 h2 with
  | ⟨n, m1, m2⟩ => con_seq T K S0 c0 n (pc_of <| .impE (.hyp m2) (.hyp m1))

include c0 in
theorem closed2 {a b c : Fm} (ha : UU T K S0 a) (hb : UU T K S0 b) (d : Pf [a, b] c) : UU T K S0 c :=
  (decided T K S0 c).elim id (fun h => match common3 T K S0 ha hb h with
    | ⟨n, ma, mb, mc⟩ => (con_seq T K S0 c0 n (pc_of <|
        .impE (.hyp mc) (weaken d (sub_cons_of ma (sub_cons_of mb (sub_nil _)))))).elim)

include c0 in
theorem closed1 {a c : Fm} (ha : UU T K S0 a) (d : Pf [a] c) : UU T K S0 c :=
  closed2 T K S0 c0 ha ha (weaken d (sub_cons_of (.head _) (sub_nil _)))

include c0 in
theorem bot_not (h : UU T K S0 .bot) : False :=
  match h with
  | ⟨n, m⟩ => con_seq T K S0 c0 n (pc_of <| .hyp m)

include c0 in
theorem henkin_ex_U (a : Fm) (h : UU T K S0 (.ex a)) : ∃ y, UU T K S0 (inst y a) := by
  have e : seq T K S0 (enc K (.ex a) + 1) = step T K (seq T K S0 (enc K (.ex a))) (.ex a) := by
    show step T K (seq T K S0 (enc K (.ex a))) (decF K (enc K (.ex a))) = _
    rw [decF_enc]
  revert e
  unfold step
  cases hd : dec K (Con T (.ex a :: seq T K S0 (enc K (.ex a)))) with
  | true => exact fun e => ⟨_, enc K (.ex a) + 1, by rw [e]; exact .head _⟩
  | false =>
    intro _
    have hn : ¬ Con T (.ex a :: seq T K S0 (enc K (.ex a))) :=
      fun hc => Bool.noConfusion (hd.symm.trans ((dec_spec K _).2 hc))
    match h with
    | ⟨m, hm⟩ => exact (hn (con_mono T (con_seq T K S0 c0 (enc K (.ex a) + m))
        (sub_cons_of (seq_mono T K S0 (Nat.le_add_left m _) _ hm) (seq_mono T K S0 (Nat.le_add_right _ m))))).elim

include c0 in
theorem henkin_all_U (b : Fm) (h : ¬ UU T K S0 (.all b)) : ∃ y, ¬ UU T K S0 (inst y b) := by
  have e : seq T K S0 (enc K (.all b) + 1) = step T K (seq T K S0 (enc K (.all b))) (.all b) := by
    show step T K (seq T K S0 (enc K (.all b))) (decF K (enc K (.all b))) = _
    rw [decF_enc]
  revert e
  unfold step
  cases hd : dec K (Con T (.all b :: seq T K S0 (enc K (.all b)))) with
  | true => exact fun e => (h ⟨enc K (.all b) + 1, by rw [e]; exact .head _⟩).elim
  | false => exact fun e => ⟨_, fun hu => not_both T K S0 c0 hu ⟨enc K (.all b) + 1, by rw [e]; exact .head _⟩⟩

/-! ## the term model and the truth lemma -/

/-- two-valued Tarski semantics -/
def Sat {D : Type _} (R : Nat → List D → Prop) : Fm → (Nat → D) → Prop
  | .atom r l, v => R r (mapD v l)
  | .bot, _ => False
  | .conj a b, v => Sat R a v ∧ Sat R b v
  | .disj a b, v => Sat R a v ∨ Sat R b v
  | .imp a b, v => Sat R a v → Sat R b v
  | .all a, v => ∀ d, Sat R a (ext v d)
  | .ex a, v => ∃ d, Sat R a (ext v d)

include c0 in
/-- the truth lemma for the term model on ℕ -/
theorem truth : (φ : Fm) → (v : Nat → Nat) → (Sat (fun r l => UU T K S0 (.atom r l)) φ v ↔ UU T K S0 (ren v φ))
  | .atom r l, v => by
    show UU T K S0 (.atom r (mapD v l)) ↔ UU T K S0 (.atom r (mapL v l))
    rw [mapD_mapL']
  | .bot, _ => ⟨False.elim, bot_not T K S0 c0⟩
  | .conj a b, v =>
    ⟨fun ⟨ha, hb⟩ => closed2 T K S0 c0 ((truth a v).1 ha) ((truth b v).1 hb)
        (.conjI (.hyp (.head _)) (.hyp (.tail _ (.head _)))),
     fun h => ⟨(truth a v).2 (closed1 T K S0 c0 h (.conjL (.hyp (.head _)))),
       (truth b v).2 (closed1 T K S0 c0 h (.conjR (.hyp (.head _))))⟩⟩
  | .disj a b, v =>
    ⟨fun h => h.elim (fun ha => closed1 T K S0 c0 ((truth a v).1 ha) (.disjL (.hyp (.head _))))
        (fun hb => closed1 T K S0 c0 ((truth b v).1 hb) (.disjR (.hyp (.head _)))),
     fun h => (decided T K S0 (ren v a)).elim (fun ha => Or.inl ((truth a v).2 ha))
       (fun na => (decided T K S0 (ren v b)).elim (fun hb => Or.inr ((truth b v).2 hb))
         (fun nb => (not_both T K S0 c0 h (closed2 T K S0 c0 na nb
           (.impI (.disjE (.hyp (.head _))
             (.impE (.hyp (.tail _ (.tail _ (.head _)))) (.hyp (.head _)))
             (.impE (.hyp (.tail _ (.tail _ (.tail _ (.head _))))) (.hyp (.head _))))))).elim))⟩
  | .imp a b, v =>
    ⟨fun h => (K.lem (UU T K S0 (ren v a))).elim
        (fun ha => closed1 T K S0 c0 ((truth b v).1 (h ((truth a v).2 ha))) (.impI (.hyp (.tail _ (.head _)))))
        (fun na => (decided T K S0 (ren v a)).elim (fun ha => (na ha).elim)
          (fun hn => closed1 T K S0 c0 hn (.impI (.botE (.impE (.hyp (.tail _ (.head _))) (.hyp (.head _))))))),
     fun h ha => (truth b v).2 (closed2 T K S0 c0 h ((truth a v).1 ha)
        (.impE (.hyp (.head _)) (.hyp (.tail _ (.head _)))))⟩
  | .all a, v =>
    ⟨fun h => (K.lem (UU T K S0 (.all (ren (up v) a)))).elim id (fun hn =>
        match henkin_all_U T K S0 c0 _ hn with
        | ⟨y, hy⟩ => (hy (by
            have := (truth a (ext v y)).1 (h y)
            rw [inst_ext] at this
            exact this)).elim),
     fun h d => (truth a (ext v d)).2 (by
        rw [inst_ext]
        exact closed1 T K S0 c0 h (.allE d (.hyp (.head _))))⟩
  | .ex a, v =>
    ⟨fun ⟨d, hd⟩ => closed1 T K S0 c0 (by
        have := (truth a (ext v d)).1 hd
        rw [inst_ext] at this
        exact this) (.exI d (.hyp (.head _))),
     fun h => match henkin_ex_U T K S0 c0 _ h with
       | ⟨y, hy⟩ => ⟨y, (truth a (ext v y)).2 (by rw [inst_ext]; exact hy)⟩⟩

end Henkin

/-! ## soundness and completeness -/

theorem sat_ext {D : Type _} (R : Nat → List D → Prop) : (φ : Fm) → {v w : Nat → D} → (∀ n, v n = w n) →
    (Sat R φ v ↔ Sat R φ w)
  | .atom r l, _, _, h => by
    show R r (mapD _ l) ↔ R r (mapD _ l)
    rw [mapD_ext h l]
  | .bot, _, _, _ => Iff.rfl
  | .conj a b, _, _, h => ⟨fun ⟨x, y⟩ => ⟨(sat_ext R a h).1 x, (sat_ext R b h).1 y⟩,
      fun ⟨x, y⟩ => ⟨(sat_ext R a h).2 x, (sat_ext R b h).2 y⟩⟩
  | .disj a b, _, _, h => ⟨fun x => x.elim (fun x => Or.inl ((sat_ext R a h).1 x)) (fun y => Or.inr ((sat_ext R b h).1 y)),
      fun x => x.elim (fun x => Or.inl ((sat_ext R a h).2 x)) (fun y => Or.inr ((sat_ext R b h).2 y))⟩
  | .imp a b, _, _, h => ⟨fun f x => (sat_ext R b h).1 (f ((sat_ext R a h).2 x)),
      fun f x => (sat_ext R b h).2 (f ((sat_ext R a h).1 x))⟩
  | .all a, _, _, h => ⟨fun f d => (sat_ext R a (ext_ext h d)).1 (f d), fun f d => (sat_ext R a (ext_ext h d)).2 (f d)⟩
  | .ex a, _, _, h => ⟨fun ⟨d, x⟩ => ⟨d, (sat_ext R a (ext_ext h d)).1 x⟩, fun ⟨d, x⟩ => ⟨d, (sat_ext R a (ext_ext h d)).2 x⟩⟩

theorem sat_ren {D : Type _} (R : Nat → List D → Prop) : (φ : Fm) → (ρ : Nat → Nat) → (v : Nat → D) →
    (Sat R (ren ρ φ) v ↔ Sat R φ (fun n => v (ρ n)))
  | .atom r l, ρ, v => by
    show R r (mapD v (mapL ρ l)) ↔ R r (mapD _ l)
    rw [mapD_mapL]
  | .bot, _, _ => Iff.rfl
  | .conj a b, ρ, v => ⟨fun ⟨x, y⟩ => ⟨(sat_ren R a ρ v).1 x, (sat_ren R b ρ v).1 y⟩,
      fun ⟨x, y⟩ => ⟨(sat_ren R a ρ v).2 x, (sat_ren R b ρ v).2 y⟩⟩
  | .disj a b, ρ, v => ⟨fun x => x.elim (fun x => Or.inl ((sat_ren R a ρ v).1 x)) (fun y => Or.inr ((sat_ren R b ρ v).1 y)),
      fun x => x.elim (fun x => Or.inl ((sat_ren R a ρ v).2 x)) (fun y => Or.inr ((sat_ren R b ρ v).2 y))⟩
  | .imp a b, ρ, v => ⟨fun f x => (sat_ren R b ρ v).1 (f ((sat_ren R a ρ v).2 x)),
      fun f x => (sat_ren R b ρ v).2 (f ((sat_ren R a ρ v).1 x))⟩
  | .all a, ρ, v => ⟨fun f d => (sat_ext R a (ext_up v ρ d)).1 ((sat_ren R a (up ρ) (ext v d)).1 (f d)),
      fun f d => (sat_ren R a (up ρ) (ext v d)).2 ((sat_ext R a (ext_up v ρ d)).2 (f d))⟩
  | .ex a, ρ, v => ⟨fun ⟨d, x⟩ => ⟨d, (sat_ext R a (ext_up v ρ d)).1 ((sat_ren R a (up ρ) (ext v d)).1 x)⟩,
      fun ⟨d, x⟩ => ⟨d, (sat_ren R a (up ρ) (ext v d)).2 ((sat_ext R a (ext_up v ρ d)).2 x)⟩⟩

theorem sat_shift {D : Type _} (R : Nat → List D → Prop) (c : Fm) (v : Nat → D) (d : D) :
    Sat R (shift c) (ext v d) ↔ Sat R c v :=
  (sat_ren R c Nat.succ (ext v d)).trans (sat_ext R c (fun _ => rfl))

theorem sat_inst {D : Type _} (R : Nat → List D → Prop) (y : Nat) (a : Fm) (v : Nat → D) :
    Sat R (inst y a) v ↔ Sat R a (ext v (v y)) :=
  (sat_ren R a (cons0 y) v).trans (sat_ext R a (fun n => match n with
    | 0 => rfl
    | _ + 1 => rfl))

/-- soundness of natural deduction for two-valued semantics -/
theorem sound {D : Type _} (R : Nat → List D → Prop) {Γ : List Fm} {φ : Fm} (d : Pf Γ φ) :
    ∀ v, (∀ γ, γ ∈ Γ → Sat R γ v) → Sat R φ v := by
  induction d with
  | hyp m => exact fun v h => h _ m
  | botE _ ih => exact fun v h => (ih v h).elim
  | conjI _ _ ih1 ih2 => exact fun v h => ⟨ih1 v h, ih2 v h⟩
  | conjL _ ih => exact fun v h => (ih v h).1
  | conjR _ ih => exact fun v h => (ih v h).2
  | disjL _ ih => exact fun v h => Or.inl (ih v h)
  | disjR _ ih => exact fun v h => Or.inr (ih v h)
  | disjE _ _ _ ih ih1 ih2 => exact (fun v h => (ih v h).elim
      (fun x => ih1 v (fun γ m => by cases m with | head => exact x | tail _ m' => exact h γ m'))
      (fun y => ih2 v (fun γ m => by cases m with | head => exact y | tail _ m' => exact h γ m')))
  | impI _ ih => exact fun v h x => ih v (fun γ m => by cases m with | head => exact x | tail _ m' => exact h γ m')
  | impE _ _ ih1 ih2 => exact fun v h => ih1 v h (ih2 v h)
  | allI _ ih => exact (fun v h d => ih (ext v d) (fun γ m => match mem_sh _ m with
      | ⟨b, hb, e⟩ => by rw [e]; exact (sat_shift R b v d).2 (h b hb)))
  | allE y _ ih => exact fun v h => (sat_inst R y _ v).2 (ih v h (v y))
  | exI y _ ih => exact fun v h => ⟨v y, (sat_inst R y _ v).1 (ih v h)⟩
  | exE _ _ ih1 ih2 => exact (fun v h => match ih1 v h with
      | ⟨d, x⟩ => (sat_shift R _ v d).1 (ih2 (ext v d) (fun γ m => by
          cases m with
          | head => exact x
          | tail _ m' => exact match mem_sh _ m' with
            | ⟨b, hb, e⟩ => by rw [e]; exact (sat_shift R b v d).2 (h b hb))))

/-- the models of T: every member is true under every valuation -/
def ModT {D : Type _} (R : Nat → List D → Prop) : Prop := ∀ b, T b → ∀ w : Nat → D, Sat R b w

include K in
theorem sat_ax {D : Type _} (R : Nat → List D → Prop) (hM : ModT T R) {a : Fm} (ha : Ax T a) (v : Nat → D) :
    Sat R a v :=
  match ha with
  | .inl ⟨b, e⟩ => e ▸ K.lem (Sat R b v)
  | .inr ⟨b, σ, hb, e⟩ => e ▸ (sat_ren R b σ v).2 (hM b hb _)

include K in
theorem sat_clo {D : Type _} (R : Nat → List D → Prop) (hM : ModT T R) {a : Fm} (ha : Ax T a) :
    (j : Nat) → ∀ v, Sat R (clo j a) v
  | 0, v => sat_ax T K R hM ha v
  | j + 1, v => fun d => sat_clo R hM ha j (ext v d)

/-- truth in every two-valued model of T -/
def ValidT (Γ : List Fm) (φ : Fm) : Prop :=
  ∀ (D : Type) (R : Nat → List D → Prop) (v : Nat → D), ModT T R → (∀ γ, γ ∈ Γ → Sat R γ v) → Sat R φ v

include K in
theorem soundnessT {Γ : List Fm} {φ : Fm} (h : PC T Γ φ) : ValidT T Γ φ := fun _ R v hM hΓ =>
  match h with
  | ⟨Δ, cΔ, d⟩ => sound R d v (fun γ m => (mem_app_inv' Δ Γ m).elim
      (fun mΔ => match cΔ γ mΔ with | ⟨j, _, ha, e⟩ => e ▸ sat_clo T K R hM ha j v) (hΓ γ))

include K in
/-- soundness for models in any universe -/
theorem soundnessU {Γ : List Fm} {φ : Fm} (h : PC T Γ φ) {D : Type _} (R : Nat → List D → Prop) (v : Nat → D)
    (hM : ModT T R) (hΓ : ∀ γ, γ ∈ Γ → Sat R γ v) : Sat R φ v :=
  match h with
  | ⟨Δ, cΔ, d⟩ => sound R d v (fun γ m => (mem_app_inv' Δ Γ m).elim
      (fun mΔ => match cΔ γ mΔ with | ⟨j, _, ha, e⟩ => e ▸ sat_clo T K R hM ha j v) (hΓ γ))

include K in
/-- every axiom lies in the Henkin set -/
theorem uu_ax (S0 : List Fm) (c0 : Con T S0) {c : Fm} (hc : InT T c) : UU T K S0 c :=
  (decided T K S0 c).elim id (fun h => match h with
    | ⟨n, m⟩ =>
      have cc : CtxT T [c] := fun _ m' => by
        cases m' with
        | head => exact hc
        | tail _ m'' => exact nomatch m''
      have d : Pf ([c] ++ seq T K S0 n) Fm.bot := .impE (.hyp (.tail _ m)) (.hyp (.head _))
      (con_seq T K S0 c0 n ⟨[c], cc, d⟩).elim)

include K in
/-- Gödel's completeness theorem for an arbitrary (possibly infinite) theory T
  (two-valued, in the classical point): true in every model of T ⟹ derivable
  from finitely many axioms of T and excluded-middle instances -/
theorem completenessT {Γ : List Fm} {φ : Fm} (h : ValidT T Γ φ) : PC T Γ φ := dne K _ (fun hn => by
  have c0 : Con T (neg φ :: Γ) := fun ⟨Δ, cΔ, d⟩ => hn ⟨lemF φ :: Δ, ctx_cons (lem_in φ) cΔ,
    .disjE (.hyp (.head _)) (.hyp (.head _)) (.botE (weaken d (sub_app_of
      (sub_trans' (sub_appL' Δ Γ) (sub_trans' (sub_tl _ _) (sub_tl _ _)))
      (sub_cons_of (.head _) (sub_trans' (sub_appR' Δ Γ) (sub_trans' (sub_tl _ _) (sub_tl _ _)))))))⟩
  have hM : ModT T (fun r l => UU T K (neg φ :: Γ) (.atom r l)) := fun b hb w =>
    (truth T K _ c0 b w).2 (uu_ax T K _ c0 ⟨0, ren w b, .inr ⟨b, w, hb, rfl⟩, rfl⟩)
  have hv := h Nat (fun r l => UU T K (neg φ :: Γ) (.atom r l)) (fun n => n) hM (fun γ m =>
    (truth T K _ c0 γ (fun n => n)).2 (by rw [ren_id]; exact ⟨0, .tail _ m⟩))
  have u := (truth T K _ c0 φ (fun n => n)).1 hv
  rw [ren_id] at u
  exact not_both T K _ c0 u ⟨0, .head _⟩)

include K in
theorem complete_iffT (Γ : List Fm) (φ : Fm) : PC T Γ φ ↔ ValidT T Γ φ := ⟨soundnessT T K, completenessT T K⟩

end FOCT

end Found

#print axioms Found.FOCT.inst0_shift
#print axioms Found.FOCT.pf_allL
#print axioms Found.FOCT.discharge
#print axioms Found.FOCT.decide_con
#print axioms Found.FOCT.henkin_ex
#print axioms Found.FOCT.henkin_all
#print axioms Found.FOCT.enc_inj
#print axioms Found.FOCT.decF_enc
#print axioms Found.FOCT.con_step
#print axioms Found.FOCT.con_seq
#print axioms Found.FOCT.decided
#print axioms Found.FOCT.closed2
#print axioms Found.FOCT.henkin_ex_U
#print axioms Found.FOCT.henkin_all_U
#print axioms Found.FOCT.truth
#print axioms Found.FOCT.sat_ren
#print axioms Found.FOCT.sound
#print axioms Found.FOCT.soundnessT
#print axioms Found.FOCT.soundnessU
#print axioms Found.FOCT.completenessT
#print axioms Found.FOCT.complete_iffT
#print axioms Found.FOCT.pc_of
#print axioms Found.FOCT.sub_trans'
#print axioms Found.FOCT.sub_tl
#print axioms Found.FOCT.sub_appL'
#print axioms Found.FOCT.sub_appR'
#print axioms Found.FOCT.sub_app_of
#print axioms Found.FOCT.sub_cons_of
#print axioms Found.FOCT.sub_nil
#print axioms Found.FOCT.ctx_app'
#print axioms Found.FOCT.ctx_cons
#print axioms Found.FOCT.lem_in
#print axioms Found.FOCT.mapF_app
#print axioms Found.FOCT.mem_mapF_inv
#print axioms Found.FOCT.ren_clo
#print axioms Found.FOCT.ax_ren
#print axioms Found.FOCT.inT_ren
#print axioms Found.FOCT.ctx_ren
#print axioms Found.FOCT.ctx_allL
#print axioms Found.FOCT.mem_allL
#print axioms Found.FOCT.bound_le
#print axioms Found.FOCT.mapF_sig
#print axioms Found.FOCT.con_mono
#print axioms Found.FOCT.pr_inj
#print axioms Found.FOCT.pair_eq
#print axioms Found.FOCT.encL_inj
#print axioms Found.FOCT.dec_ex
#print axioms Found.FOCT.con_dup
#print axioms Found.FOCT.wEx_ex
#print axioms Found.FOCT.wAll_ex
#print axioms Found.FOCT.stepT_spec
#print axioms Found.FOCT.stepF_spec
#print axioms Found.FOCT.con_stepT
#print axioms Found.FOCT.con_stepF
#print axioms Found.FOCT.step_sub
#print axioms Found.FOCT.sub_seq
#print axioms Found.FOCT.seq_mono
#print axioms Found.FOCT.common
#print axioms Found.FOCT.common3
#print axioms Found.FOCT.not_both
#print axioms Found.FOCT.closed1
#print axioms Found.FOCT.bot_not
#print axioms Found.FOCT.sat_ext
#print axioms Found.FOCT.sat_shift
#print axioms Found.FOCT.sat_inst
#print axioms Found.FOCT.sat_ax
#print axioms Found.FOCT.sat_clo
#print axioms Found.FOCT.uu_ax
