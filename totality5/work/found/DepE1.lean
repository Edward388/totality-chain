/-
  Line dependence logic ↔ ESO (Väänänen), part 1. found/DepE1 — both
  logics over a relational vocabulary (I r : List D → Prop), with variables
  as de Bruijn levels, so that a team of a formula with k free variables is
  a relation on k-tuples:
  * dependence logic in negation normal form: R ī, ¬R ī, xᵢ = xⱼ, xᵢ ≠ xⱼ,
    =(ī, j), ∧, ∨ (team split), ∃ (a supplementing function), ∀ (duplication);
  * existential second-order logic: a first-order matrix with relation
    variables Xᵢ, true when some interpretation J of the variables makes it
    true (∃ J, sat J [] θ);
  * congruence of both semantics under pointwise equivalent teams and
    relation interpretations.

  Lean 4 core only, hand-written proofs, no axioms.
-/

namespace Found

namespace DE

variable {D : Type}

/-! ## tuples -/

def get (d0 : D) : List D → Nat → D
  | [], _ => d0
  | a :: _, 0 => a
  | _ :: u, i + 1 => get d0 u i

def args (d0 : D) (u : List D) : List Nat → List D
  | [] => []
  | i :: is => get d0 u i :: args d0 u is

def range' (b : Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => b :: range' (b + 1) k

def len : List D → Nat
  | [] => 0
  | _ :: u => len u + 1

/-! ## dependence logic -/

inductive DF where
  | rel : Nat → List Nat → DF
  | nrel : Nat → List Nat → DF
  | eq : Nat → Nat → DF
  | neq : Nat → Nat → DF
  | dep : List Nat → Nat → DF
  | and : DF → DF → DF
  | or : DF → DF → DF
  | ex : DF → DF
  | all : DF → DF

abbrev Team (D : Type) := List D → Prop

def TS (d0 : D) (I : Nat → List D → Prop) : Team D → DF → Prop
  | T, .rel r is => ∀ u, T u → I r (args d0 u is)
  | T, .nrel r is => ∀ u, T u → ¬ I r (args d0 u is)
  | T, .eq i j => ∀ u, T u → get d0 u i = get d0 u j
  | T, .neq i j => ∀ u, T u → get d0 u i ≠ get d0 u j
  | T, .dep is j => ∀ u v, T u → T v → args d0 u is = args d0 v is → get d0 u j = get d0 v j
  | T, .and φ ψ => TS d0 I T φ ∧ TS d0 I T ψ
  | T, .or φ ψ => ∃ T1 T2 : Team D, (∀ u, T u → T1 u ∨ T2 u) ∧ (∀ u, T1 u → T u) ∧ (∀ u, T2 u → T u) ∧
      TS d0 I T1 φ ∧ TS d0 I T2 ψ
  | T, .ex φ => ∃ F : List D → D, TS d0 I (fun u' => ∃ u, T u ∧ u' = u ++ [F u]) φ
  | T, .all φ => TS d0 I (fun u' => ∃ u a, T u ∧ u' = u ++ [a]) φ

/-- truth of a sentence: the team of the empty tuple -/
def DTrue (d0 : D) (I : Nat → List D → Prop) (φ : DF) : Prop := TS d0 I (fun u => u = []) φ

theorem ts_congr (d0 : D) (I : Nat → List D → Prop) : (φ : DF) → (T T' : Team D) → (∀ u, T u ↔ T' u) →
    (TS d0 I T φ ↔ TS d0 I T' φ)
  | .rel _ _, _, _, h => ⟨fun s u hu => s u ((h u).2 hu), fun s u hu => s u ((h u).1 hu)⟩
  | .nrel _ _, _, _, h => ⟨fun s u hu => s u ((h u).2 hu), fun s u hu => s u ((h u).1 hu)⟩
  | .eq _ _, _, _, h => ⟨fun s u hu => s u ((h u).2 hu), fun s u hu => s u ((h u).1 hu)⟩
  | .neq _ _, _, _, h => ⟨fun s u hu => s u ((h u).2 hu), fun s u hu => s u ((h u).1 hu)⟩
  | .dep _ _, _, _, h => ⟨fun s u v hu hv => s u v ((h u).2 hu) ((h v).2 hv),
      fun s u v hu hv => s u v ((h u).1 hu) ((h v).1 hv)⟩
  | .and φ ψ, T, T', h => ⟨fun ⟨a, b⟩ => ⟨(ts_congr d0 I φ T T' h).1 a, (ts_congr d0 I ψ T T' h).1 b⟩,
      fun ⟨a, b⟩ => ⟨(ts_congr d0 I φ T T' h).2 a, (ts_congr d0 I ψ T T' h).2 b⟩⟩
  | .or _ _, _, _, h => ⟨fun ⟨T1, T2, c, s1, s2, a, b⟩ => ⟨T1, T2, fun u hu => c u ((h u).2 hu),
        fun u hu => (h u).1 (s1 u hu), fun u hu => (h u).1 (s2 u hu), a, b⟩,
      fun ⟨T1, T2, c, s1, s2, a, b⟩ => ⟨T1, T2, fun u hu => c u ((h u).1 hu),
        fun u hu => (h u).2 (s1 u hu), fun u hu => (h u).2 (s2 u hu), a, b⟩⟩
  | .ex φ, _, _, h => ⟨fun ⟨F, a⟩ => ⟨F, (ts_congr d0 I φ _ _ (fun _ => ⟨fun ⟨u, hu, e⟩ => ⟨u, (h u).2 hu, e⟩,
        fun ⟨u, hu, e⟩ => ⟨u, (h u).1 hu, e⟩⟩)).2 a⟩,
      fun ⟨F, a⟩ => ⟨F, (ts_congr d0 I φ _ _ (fun _ => ⟨fun ⟨u, hu, e⟩ => ⟨u, (h u).2 hu, e⟩,
        fun ⟨u, hu, e⟩ => ⟨u, (h u).1 hu, e⟩⟩)).1 a⟩⟩
  | .all φ, _, _, h => (ts_congr d0 I φ _ _ (fun _ => ⟨fun ⟨u, a, hu, e⟩ => ⟨u, a, (h u).1 hu, e⟩,
        fun ⟨u, a, hu, e⟩ => ⟨u, a, (h u).2 hu, e⟩⟩))

/-! ## existential second-order logic -/

inductive EF where
  | rel : Nat → List Nat → EF
  | svar : Nat → List Nat → EF
  | eq : Nat → Nat → EF
  | neg : EF → EF
  | and : EF → EF → EF
  | or : EF → EF → EF
  | ex : EF → EF
  | all : EF → EF

abbrev SVal (D : Type) := Nat → List D → Prop

def sat (d0 : D) (I : Nat → List D → Prop) (J : SVal D) : List D → EF → Prop
  | e, .rel r is => I r (args d0 e is)
  | e, .svar i is => J i (args d0 e is)
  | e, .eq i j => get d0 e i = get d0 e j
  | e, .neg φ => ¬ sat d0 I J e φ
  | e, .and φ ψ => sat d0 I J e φ ∧ sat d0 I J e ψ
  | e, .or φ ψ => sat d0 I J e φ ∨ sat d0 I J e ψ
  | e, .ex φ => ∃ a, sat d0 I J (e ++ [a]) φ
  | e, .all φ => ∀ a, sat d0 I J (e ++ [a]) φ

/-- truth of an ESO sentence: some interpretation of the relation variables -/
def ETrue (d0 : D) (I : Nat → List D → Prop) (θ : EF) : Prop := ∃ J, sat d0 I J [] θ

/-- the relation variables of θ are below m -/
def SB : EF → Nat → Prop
  | .rel _ _, _ => True
  | .svar i _, m => i < m
  | .eq _ _, _ => True
  | .neg φ, m => SB φ m
  | .and φ ψ, m => SB φ m ∧ SB ψ m
  | .or φ ψ, m => SB φ m ∧ SB ψ m
  | .ex φ, m => SB φ m
  | .all φ, m => SB φ m

theorem sat_congrJ (d0 : D) (I : Nat → List D → Prop) : (θ : EF) → (m : Nat) → SB θ m → (J J' : SVal D) →
    (∀ i, i < m → ∀ u, J i u ↔ J' i u) → (e : List D) → (sat d0 I J e θ ↔ sat d0 I J' e θ)
  | .rel _ _, _, _, _, _, _, _ => Iff.rfl
  | .svar i _, _, hb, _, _, h, _ => h i hb _
  | .eq _ _, _, _, _, _, _, _ => Iff.rfl
  | .neg φ, m, hb, J, J', h, e => ⟨fun s t => s ((sat_congrJ d0 I φ m hb J J' h e).2 t),
      fun s t => s ((sat_congrJ d0 I φ m hb J J' h e).1 t)⟩
  | .and φ ψ, m, ⟨h1, h2⟩, J, J', h, e => ⟨fun ⟨a, b⟩ => ⟨(sat_congrJ d0 I φ m h1 J J' h e).1 a, (sat_congrJ d0 I ψ m h2 J J' h e).1 b⟩,
      fun ⟨a, b⟩ => ⟨(sat_congrJ d0 I φ m h1 J J' h e).2 a, (sat_congrJ d0 I ψ m h2 J J' h e).2 b⟩⟩
  | .or φ ψ, m, ⟨h1, h2⟩, J, J', h, e => ⟨fun s => s.elim (fun a => Or.inl ((sat_congrJ d0 I φ m h1 J J' h e).1 a))
        (fun b => Or.inr ((sat_congrJ d0 I ψ m h2 J J' h e).1 b)),
      fun s => s.elim (fun a => Or.inl ((sat_congrJ d0 I φ m h1 J J' h e).2 a))
        (fun b => Or.inr ((sat_congrJ d0 I ψ m h2 J J' h e).2 b))⟩
  | .ex φ, m, hb, J, J', h, _ => ⟨fun ⟨a, s⟩ => ⟨a, (sat_congrJ d0 I φ m hb J J' h _).1 s⟩,
      fun ⟨a, s⟩ => ⟨a, (sat_congrJ d0 I φ m hb J J' h _).2 s⟩⟩
  | .all φ, m, hb, J, J', h, _ => ⟨fun s a => (sat_congrJ d0 I φ m hb J J' h _).1 (s a),
      fun s a => (sat_congrJ d0 I φ m hb J J' h _).2 (s a)⟩

theorem sb_mono : (θ : EF) → {m m' : Nat} → m ≤ m' → SB θ m → SB θ m'
  | .rel _ _, _, _, _, _ => trivial
  | .svar _ _, _, _, hm, hb => Nat.lt_of_lt_of_le hb hm
  | .eq _ _, _, _, _, _ => trivial
  | .neg φ, _, _, hm, hb => sb_mono φ hm hb
  | .and φ ψ, _, _, hm, ⟨a, b⟩ => ⟨sb_mono φ hm a, sb_mono ψ hm b⟩
  | .or φ ψ, _, _, hm, ⟨a, b⟩ => ⟨sb_mono φ hm a, sb_mono ψ hm b⟩
  | .ex φ, _, _, hm, hb => sb_mono φ hm hb
  | .all φ, _, _, hm, hb => sb_mono φ hm hb

end DE

end Found

#print axioms Found.DE.ts_congr
#print axioms Found.DE.sat_congrJ
#print axioms Found.DE.sb_mono
