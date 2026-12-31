/-
  T165 (general), part G2. found/IZ12 — Zermelo's well-ordering theorem
  inside a model of ZFC: every set X is enumerated without repetition by a
  set-function e on some ordinal δ. The enumeration is the transfinite
  recursion (found/IZ4p, parameters X and a choice function c on the
  nonempty subsets of X, found/IZ11) "the chosen member of what is left";
  the recursion runs out below some ordinal, since otherwise replacement on
  X would collect all ordinals into a set.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.IZ11

namespace Found

namespace IZ

open FO FOCT NBGc

variable (M : ZM)

/-! ## values of a parametrised recursion -/

section V

variable {M} (S : StepP M) (ρ : Nat → M.D)

theorem def_ValP (i j c : Nat) : Def M (fun v => ValP S (fun n => v (n + c)) (v i) (v j)) :=
  def_congr M (fun _ => Iff.rfl) (def_ex M (def_ex M (def_and M (def_AttP S 1 0 (c + 2))
    (def_and M (def_mem M (i + 2) 0) (def_InG M 1 (i + 2) (j + 2))))))

def vec2 (b z : M.D) : Nat → M.D
  | 0 => b
  | 1 => z
  | n + 2 => ρ n

theorem valP_resp {b z b' z' : M.D} (eb : Ceq M.R b b') (ez : Ceq M.R z z') (h : ValP S ρ b z) :
    ValP S ρ b' z' :=
  def_resp M (def_ValP S 0 1 2) (v := vec2 ρ b z) (w := vec2 ρ b' z') (fun n => match n with
    | 0 => eb
    | 1 => ez
    | _ + 2 => ceq_refl M.R _) h

theorem valP_step (K : CP.Classical') {b z : M.D} (h : ValP S ρ b z) :
    ∃ g, S.G z b g ρ ∧ ∀ c, In M c b → ∀ u, (InG M g c u ↔ ValP S ρ c u) :=
  match h with
  | ⟨g, d, ha, hb, hz⟩ => ⟨g, ha.2.2.2.2 b z hb hz, fun c hc _ =>
    have hcd : In M c d := ha.1.1 b c hb hc
    ⟨fun h => ⟨g, d, ha, hcd, h⟩,
     fun h => match ha.2.1 c hcd with
      | ⟨_, hu'⟩ => InG_resp M (ceq_refl M.R _) (ceq_refl M.R _)
          (valP_uniq S ρ K ⟨g, d, ha, hcd, hu'⟩ h) hu'⟩⟩

end V

/-! ## the step -/

def RestZ (g b X t : M.D) : Prop := In M t X ∧ ∀ e z, In M e b → InG M g e z → ¬ Ceq M.R t z

theorem def_RestZ (gi bi Xi ti : Nat) : Def M (fun v => RestZ M (v gi) (v bi) (v Xi) (v ti)) :=
  def_congr M (fun _ => Iff.rfl) (def_and M (def_mem M ti Xi) (def_all M (def_all M (def_imp M
    (def_mem M 1 (bi + 2)) (def_imp M (def_InG M (gi + 2) 1 0) (def_not M (def_ceq M (ti + 2) 0)))))))

def GoodZ (X c : M.D) : Prop := ∀ r, (∀ t, In M t r → In M t X) → (∃ t, In M t r) →
  (∃ y, In M y r ∧ InG M c r y) ∧ ∀ y y', InG M c r y → InG M c r y' → Ceq M.R y y'

theorem def_GoodZ (Xi ci : Nat) : Def M (fun v => GoodZ M (v Xi) (v ci)) :=
  def_congr M (fun _ => Iff.rfl) (def_all M (def_imp M
    (def_all M (def_imp M (def_mem M 0 1) (def_mem M 0 (Xi + 2))))
    (def_imp M (def_ex M (def_mem M 0 1))
      (def_and M (def_ex M (def_and M (def_mem M 0 1) (def_InG M (ci + 2) 1 0)))
        (def_all M (def_all M (def_imp M (def_InG M (ci + 3) 2 1)
          (def_imp M (def_InG M (ci + 3) 2 0) (def_ceq M 1 0)))))))))

def MainZ (y b g X c : M.D) : Prop := ∀ r, (∀ t, In M t r ↔ RestZ M g b X t) →
  ((∃ t, In M t r) → InG M c r y) ∧ (¬ (∃ t, In M t r) → Ceq M.R y X)

theorem def_MainZ (yi bi gi Xi ci : Nat) : Def M (fun v => MainZ M (v yi) (v bi) (v gi) (v Xi) (v ci)) :=
  def_congr M (fun _ => Iff.rfl) (def_all M (def_imp M
    (def_all M (def_iff M (def_mem M 0 1) (def_RestZ M (gi + 2) (bi + 2) (Xi + 2) 0)))
    (def_and M (def_imp M (def_ex M (def_mem M 0 1)) (def_InG M (ci + 1) 0 (yi + 1)))
      (def_imp M (def_not M (def_ex M (def_mem M 0 1))) (def_ceq M (yi + 1) (Xi + 1))))))

def GZ (y b g : M.D) (ρ : Nat → M.D) : Prop :=
  (GoodZ M (ρ 0) (ρ 1) → MainZ M y b g (ρ 0) (ρ 1)) ∧ (¬ GoodZ M (ρ 0) (ρ 1) → Ceq M.R y (ρ 0))

def vec3 (g b X : M.D) : Nat → M.D
  | 0 => g
  | 1 => b
  | _ + 2 => X

theorem rest_ex (g b X : M.D) : ∃ r, ∀ t, In M t r ↔ RestZ M g b X t :=
  match sep M (def_RestZ M 1 2 3 0) (vec3 M g b X) X with
  | ⟨r, hr⟩ => ⟨r, fun t => (hr t).trans ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩⟩

theorem rest_loc {g g' b X : M.D} (ag : ∀ c, In M c b → ∀ z, InG M g c z ↔ InG M g' c z) (t : M.D) :
    RestZ M g b X t → RestZ M g' b X t := fun ⟨h1, h2⟩ =>
  ⟨h1, fun e z he hz => h2 e z he ((ag e he z).2 hz)⟩

def stepZ (K : CP.Classical') : StepP M where
  G := GZ M
  dG := def_and M (def_imp M (def_GoodZ M 3 4) (def_MainZ M 0 1 2 3 4))
    (def_imp M (def_not M (def_GoodZ M 3 4)) (def_ceq M 0 3))
  loc := fun _ _ _ _ _ ag h => ⟨fun hG r hr => h.1 hG r (fun t => (hr t).trans
      ⟨rest_loc M (fun c hc z => (ag c hc z).symm) t, rest_loc M ag t⟩), h.2⟩
  fn := fun ρ g b y y' h1 h2 => (K.lem (GoodZ M (ρ 0) (ρ 1))).elim
    (fun hG => match rest_ex M g b (ρ 0) with
      | ⟨r, hr⟩ =>
        have m1 := h1.1 hG r hr
        have m2 := h2.1 hG r hr
        (K.lem (∃ t, In M t r)).elim
          (fun hne => (hG r (fun t ht => ((hr t).1 ht).1) hne).2 y y' (m1.1 hne) (m2.1 hne))
          (fun he => ceq_trans M.R (m1.2 he) (ceq_symm M.R (m2.2 he))))
    (fun hn => ceq_trans M.R (h1.2 hn) (ceq_symm M.R (h2.2 hn)))
  ex := fun ρ g b _ _ => (K.lem (GoodZ M (ρ 0) (ρ 1))).elim
    (fun hG => match rest_ex M g b (ρ 0) with
      | ⟨r, hr⟩ => (K.lem (∃ t, In M t r)).elim
        (fun hne => match (hG r (fun t ht => ((hr t).1 ht).1) hne).1 with
          | ⟨y, _, hy⟩ => ⟨y, fun _ r' hr' =>
            have e : Ceq M.R r r' := fun t => (hr t).trans (hr' t).symm
            ⟨fun _ => InG_resp M (ceq_refl M.R _) e (ceq_refl M.R _) hy,
             fun hn => (hn (match hne with | ⟨t, ht⟩ => ⟨t, (e t).1 ht⟩)).elim⟩,
            fun hn => (hn hG).elim⟩)
        (fun he => ⟨ρ 0, fun _ r' hr' =>
          have e : Ceq M.R r r' := fun t => (hr t).trans (hr' t).symm
          ⟨fun hne' => (he (match hne' with | ⟨t, ht⟩ => ⟨t, (e t).2 ht⟩)).elim,
           fun _ => ceq_refl M.R _⟩, fun _ => ceq_refl M.R _⟩))
    (fun hn => ⟨ρ 0, fun hG => (hn hG).elim, fun _ => ceq_refl M.R _⟩)

/-! ## the enumeration -/

section E

variable (K : CP.Classical') (ρ : Nat → M.D)

/-- what is left of X after the values below β -/
def RestV (X β t : M.D) : Prop := In M t X ∧ ∀ γ u, In M γ β → ValP (stepZ M K) ρ γ u → ¬ Ceq M.R t u

theorem def_RestV (xi bi ti c : Nat) : Def M (fun v => RestV M K (fun n => v (n + c)) (v xi) (v bi) (v ti)) :=
  def_congr M (fun _ => Iff.rfl) (def_and M (def_mem M ti xi) (def_all M (def_all M (def_imp M
    (def_mem M 1 (bi + 2)) (def_imp M (def_ValP (stepZ M K) 1 0 (c + 2)) (def_not M (def_ceq M (ti + 2) 0)))))))

theorem zval (hG : GoodZ M (ρ 0) (ρ 1)) {β z : M.D} (h : ValP (stepZ M K) ρ β z) :
    ((∃ t, RestV M K ρ (ρ 0) β t) → RestV M K ρ (ρ 0) β z) ∧ (¬ (∃ t, RestV M K ρ (ρ 0) β t) → Ceq M.R z (ρ 0)) :=
  match valP_step (stepZ M K) ρ K h with
  | ⟨g, hg, ag⟩ =>
    have rr : ∀ t, RestZ M g β (ρ 0) t ↔ RestV M K ρ (ρ 0) β t := fun _ =>
      ⟨fun ⟨h1, h2⟩ => ⟨h1, fun γ u hγ hv => h2 γ u hγ ((ag γ hγ u).2 hv)⟩,
       fun ⟨h1, h2⟩ => ⟨h1, fun γ u hγ hv => h2 γ u hγ ((ag γ hγ u).1 hv)⟩⟩
    match rest_ex M g β (ρ 0) with
    | ⟨r, hr⟩ =>
      have mm := hg.1 hG r hr
      ⟨fun ⟨t, ht⟩ =>
        have hne : ∃ t, In M t r := ⟨t, (hr t).2 ((rr t).2 ht)⟩
        have hsub : ∀ t, In M t r → In M t (ρ 0) := fun t ht => ((hr t).1 ht).1
        match (hG r hsub hne).1 with
        | ⟨y, hyr, hy⟩ =>
          have e : Ceq M.R y z := (hG r hsub hne).2 y z hy (mm.1 hne)
          (rr z).1 ((hr z).1 (mem_ceq_l M e hyr)),
       fun hn => mm.2 (fun ⟨t, ht⟩ => hn ⟨t, (rr t).1 ((hr t).1 ht)⟩)⟩

def ΘO (u : Nat → M.D) : Prop := Ord M (u 1) ∧ ValP (stepZ M K) (fun n => u (n + 2)) (u 1) (u 0)

theorem z_exhaust (hG : GoodZ M (ρ 0) (ρ 1)) : ∃ δ, Ord M δ ∧ ¬ ∃ t, RestV M K ρ (ρ 0) δ t :=
  CP.dne K _ (fun H =>
    have all : ∀ δ, Ord M δ → ∃ t, RestV M K ρ (ρ 0) δ t := fun δ hδ =>
      CP.dne K _ (fun hn => H ⟨δ, hδ, hn⟩)
    have rv : ∀ β z, Ord M β → ValP (stepZ M K) ρ β z → RestV M K ρ (ρ 0) β z := fun β _ hβ hv =>
      (zval M K ρ hG hv).1 (all β hβ)
    have hΘ : Def M (ΘO M K) := def_and M (def_Ord M 1) (def_ValP (stepZ M K) 1 0 2)
    match repl M hΘ ρ (ρ 0) (fun w _ z z' ⟨oz, vz⟩ ⟨oz', vz'⟩ =>
        (ord_cmp M K oz oz').elim
          (fun hm => ((rv z' w oz' vz').2 z w hm vz (ceq_refl M.R w)).elim)
          (fun h => h.elim id (fun hm => ((rv z w oz vz).2 z' w hm vz' (ceq_refl M.R w)).elim))) with
    | ⟨O, hO⟩ =>
      have inO : ∀ β, Ord M β → In M β O := fun β hβ => match valP_exists (stepZ M K) ρ K hβ with
        | ⟨w, hw⟩ => (hO β).2 ⟨w, (rv β w hβ hw).1, hβ, hw⟩
      match union_ex M O with
      | ⟨U, hU⟩ =>
        have hUo : Ord M U := ord_union M (fun y hy => match (hO y).1 hy with
          | ⟨_, _, ho, _⟩ => ho) hU
        match succ_exists M U with
        | ⟨U', hU'⟩ =>
          have hU'o : Ord M U' := ord_succ M hUo hU'
          not_mem_self M U ((hU U).2 ⟨U', inO U' hU'o, (hU' U).2 (.inr (ceq_refl M.R U))⟩))

end E

def vecXc (X c : M.D) : Nat → M.D
  | 0 => X
  | _ + 1 => c

/-- Zermelo: every set is enumerated without repetition by an ordinal -/
theorem zermelo (K : CP.Classical') (hac : ACsem M) (X : M.D) :
    ∃ δ e, Ord M δ ∧ (∀ β, In M β δ → ∃ x, In M x X ∧ InG M e β x) ∧
      (∀ β x, InG M e β x → In M β δ) ∧
      (∀ β x x', InG M e β x → InG M e β x' → Ceq M.R x x') ∧
      (∀ x, In M x X → ∃ β, In M β δ ∧ InG M e β x) ∧
      (∀ β γ x, InG M e β x → InG M e γ x → Ceq M.R β γ) := by
  match power_ex M X with
  | ⟨P, hP⟩ =>
  match sep M (P := fun u => ∃ t, In M t (u 0)) (def_ex M (def_mem M 0 1)) (fun _ => X) P with
  | ⟨A, hA⟩ =>
  match choice_fn M K hac A (fun a ha => ((hA a).1 ha).2) with
  | ⟨c, hc1, hc2⟩ =>
  let ρ := vecXc M X c
  have hG : GoodZ M (ρ 0) (ρ 1) := fun r hsub hne =>
    have hrA : In M r A := (hA r).2 ⟨(hP r).2 hsub, hne⟩
    ⟨hc1 r hrA, fun y y' h1 h2 => hc2 r y y' hrA h1 h2⟩
  let S := stepZ M K
  have hP0 : Def M (fun u => ¬ ∃ t, RestV M K (fun n => u (n + 1)) (u 1) (u 0) t) :=
    def_not M (def_congr M (fun _ => Iff.rfl) (def_ex M (def_RestV M K 2 1 0 2)))
  match ord_least M K hP0 ρ (z_exhaust M K ρ hG) with
  | ⟨δ, hδ, hemp, hmin⟩ =>
  have nonemp : ∀ β, In M β δ → ∃ t, RestV M K ρ (ρ 0) β t := fun β hβ =>
    CP.dne K _ (fun hn => (hmin β (ord_mem M hδ hβ) hn).elim
      (fun hm => not_mem_self M δ (hδ.1 β δ hβ hm))
      (fun e => not_mem_self M β (mem_ceq_r M e hβ)))
  have rv : ∀ β z, In M β δ → ValP S ρ β z → RestV M K ρ (ρ 0) β z := fun β z hβ hv =>
    (zval M K ρ hG hv).1 (nonemp β hβ)
  let Θ : (Nat → M.D) → Prop := fun u => ∃ x, ValP S (fun n => u (n + 2)) (u 0) x ∧ OPs M.R (u 1) (u 0) x
  have hΘ : Def M Θ := def_congr M (fun _ => Iff.rfl)
    (def_ex M (def_and M (def_ValP S 1 0 3) (def_op M 2 1 0)))
  match repl M hΘ ρ δ (fun β _ p p' ⟨x, hx, ho⟩ ⟨x', hx', ho'⟩ =>
      op_uniq M ho (op_resp M ho' (ceq_refl M.R p') (ceq_refl M.R β) (valP_uniq S ρ K hx' hx))) with
  | ⟨e, he⟩ =>
  have eg : ∀ β x, InG M e β x → In M β δ ∧ ValP S ρ β x := fun β x ⟨p, hp, ho⟩ =>
    match (he p).1 hp with
    | ⟨w, hw, x', hv, ho'⟩ =>
      have q := op_inj' M ho' ho
      ⟨mem_ceq_l M q.1 hw, valP_resp S ρ q.1 q.2 hv⟩
  have ge : ∀ β x, In M β δ → ValP S ρ β x → InG M e β x := fun β x hβ hv =>
    match op_exists M β x with
    | ⟨p, hp⟩ => ⟨p, (he p).2 ⟨β, hβ, x, hv, hp⟩, hp⟩
  exact ⟨δ, e, hδ,
    fun β hβ => match valP_exists S ρ K (ord_mem M hδ hβ) with
      | ⟨x, hx⟩ => ⟨x, (rv β x hβ hx).1, ge β x hβ hx⟩,
    fun β x h => (eg β x h).1,
    fun β x x' h1 h2 => valP_uniq S ρ K (eg β x h1).2 (eg β x' h2).2,
    fun x hx => CP.dne K _ (fun hn => hemp ⟨x, hx, fun γ u hγ hv hcu =>
      hn ⟨γ, hγ, ge γ x hγ (valP_resp S ρ (ceq_refl M.R γ) (ceq_symm M.R hcu) hv)⟩⟩),
    fun β γ x h1 h2 =>
      have a1 := eg β x h1
      have a2 := eg γ x h2
      (ord_cmp M K (ord_mem M hδ a1.1) (ord_mem M hδ a2.1)).elim
        (fun hm => ((rv γ x a2.1 a2.2).2 β x hm a1.2 (ceq_refl M.R x)).elim)
        (fun h => h.elim id (fun hm => ((rv β x a1.1 a1.2).2 γ x hm a2.2 (ceq_refl M.R x)).elim))⟩

end IZ

end Found

#print axioms Found.IZ.def_ValP
#print axioms Found.IZ.valP_resp
#print axioms Found.IZ.valP_step
#print axioms Found.IZ.stepZ
#print axioms Found.IZ.zval
#print axioms Found.IZ.z_exhaust
#print axioms Found.IZ.zermelo
#print axioms Found.IZ.def_RestZ
#print axioms Found.IZ.def_GoodZ
#print axioms Found.IZ.def_MainZ
#print axioms Found.IZ.rest_ex
#print axioms Found.IZ.rest_loc
#print axioms Found.IZ.def_RestV
