/-
  Shared tool R3, part 4. found/IZ4 — transfinite recursion inside a model
  of ZF, for a definable step relation G(y, β, g) ("y is the value at β when
  the earlier values are those of the set-function g"):
  * set-functions: InG g β y iff some ordered pair ⟨β, y⟩ is a member of g;
  * an attempt on an ordinal δ: a set-function defined exactly on δ,
    single-valued, whose value at every β ∈ δ satisfies the step;
  * uniqueness: two attempts agree where both are defined (least
    counterexample);
  * existence: every ordinal lies in the domain of an attempt (least
    ordinal without one; the earlier values are collected by replacement and
    the step adds the value at that ordinal).
  The step must be local (depend on g only below β), functional and total.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.IZ3

namespace Found

namespace IZ

open FO FOCT NBGc

variable (M : ZM)

def InG (g b y : M.D) : Prop := ∃ p, In M p g ∧ OPs M.R p b y

theorem def_InG (i j k : Nat) : Def M (fun v => InG M (v i) (v j) (v k)) :=
  def_congr M (fun _ => Iff.rfl) (def_ex M (def_and M (def_mem M 0 (i + 1)) (def_op M 0 (j + 1) (k + 1))))

theorem InG_resp {g b y g' b' y' : M.D} (eg : Ceq M.R g g') (eb : Ceq M.R b b') (ey : Ceq M.R y y')
    (h : InG M g b y) : InG M g' b' y' :=
  match h with
  | ⟨p, hp, ho⟩ => ⟨p, mem_ceq_r M eg hp, op_resp M ho (ceq_refl M.R p) eb ey⟩

/-- a recursion step -/
structure Step where
  G : M.D → M.D → M.D → Prop
  dG : Def M (fun v => G (v 0) (v 1) (v 2))
  loc : ∀ g g' b y, (∀ c, In M c b → ∀ z, InG M g c z ↔ InG M g' c z) → G y b g → G y b g'
  fn : ∀ g b y y', G y b g → G y' b g → Ceq M.R y y'
  ex : ∀ g b, Ord M b → (∀ c, In M c b → ∃ z, InG M g c z) → ∃ y, G y b g

variable {M} (S : Step M)

theorem G_resp {y b g y' b' g' : M.D} (ey : Ceq M.R y y') (eb : Ceq M.R b b') (eg : Ceq M.R g g')
    (h : S.G y b g) : S.G y' b' g' :=
  def_resp M S.dG (v := tri y b g) (w := tri y' b' g') (fun n => match n with
    | 0 => ey
    | 1 => eb
    | 2 => eg
    | _ + 3 => ey) h

/-- an attempt on δ -/
def Att (g d : M.D) : Prop :=
  Ord M d ∧ (∀ c, In M c d → ∃ z, InG M g c z) ∧ (∀ c z, InG M g c z → In M c d) ∧
    (∀ c z z', InG M g c z → InG M g c z' → Ceq M.R z z') ∧ (∀ c z, In M c d → InG M g c z → S.G z c g)

def σ3 (i j k : Nat) : Nat → Nat
  | 0 => i
  | 1 => j
  | 2 => k
  | n + 3 => n

theorem def_G (i j k : Nat) : Def M (fun v => S.G (v i) (v j) (v k)) :=
  def_congr M (fun _ => Iff.rfl) (def_ren M (σ3 i j k) S.dG)

theorem def_Att (i j : Nat) : Def M (fun v => Att S (v i) (v j)) :=
  def_and M (def_Ord M j)
    (def_and M (def_congr M (fun _ => Iff.rfl) (def_all M (def_imp M (def_mem M 0 (j + 1))
        (def_ex M (def_InG M (i + 2) 1 0)))))
      (def_and M (def_congr M (fun _ => Iff.rfl) (def_all M (def_all M (def_imp M (def_InG M (i + 2) 1 0)
          (def_mem M 1 (j + 2))))))
        (def_and M (def_congr M (fun _ => Iff.rfl) (def_all M (def_all M (def_all M (def_imp M
            (def_InG M (i + 3) 2 1) (def_imp M (def_InG M (i + 3) 2 0) (def_ceq M 1 0)))))))
          (def_congr M (fun _ => Iff.rfl) (def_all M (def_all M (def_imp M (def_mem M 1 (j + 2))
            (def_imp M (def_InG M (i + 2) 1 0) (def_G S 0 1 (i + 2))))))))))

/-! ## uniqueness -/

theorem att_uniq (K : CP.Classical') {g d g' d' : M.D} (ha : Att S g d) (ha' : Att S g' d') :
    ∀ b, In M b d → In M b d' → ∀ z z', InG M g b z → InG M g' b z' → Ceq M.R z z' := by
  let Bad : (Nat → M.D) → Prop := fun v =>
    In M (v 0) (v 2) ∧ In M (v 0) (v 4) ∧ ∃ z z', InG M (v 1) (v 0) z ∧ InG M (v 3) (v 0) z' ∧ ¬ Ceq M.R z z'
  have hBad : Def M Bad := def_and M (def_mem M 0 2) (def_and M (def_mem M 0 4)
    (def_congr M (fun _ => Iff.rfl) (def_ex M (def_ex M (def_and M (def_InG M 3 2 1)
      (def_and M (def_InG M 5 2 0) (def_not M (def_ceq M 1 0))))))))
  let par : Nat → M.D := fun n => match n with
    | 0 => g
    | 1 => d
    | 2 => g'
    | 3 => d'
    | _ => g
  intro b hb hb' z z' hz hz'
  refine CP.dne K _ (fun hn => ?_)
  match ord_least M K hBad par ⟨b, ord_mem M ha.1 hb, hb, hb', z, z', hz, hz', hn⟩ with
  | ⟨c, _, ⟨hc, hc', w, w', hw, hw', hnw⟩, cmin⟩ =>
    -- below c, g and g' agree
    have agree : ∀ e, In M e c → ∀ u, InG M g e u ↔ InG M g' e u := fun e he u =>
      have hed : In M e d := ha.1.1 c e hc he
      have hed' : In M e d' := ha'.1.1 c e hc' he
      have eo : Ord M e := ord_mem M ha.1 hed
      have noBad : ∀ u u', InG M g e u → InG M g' e u' → Ceq M.R u u' := fun u u' h1 h2 =>
        CP.dne K _ (fun hne => (cmin e eo ⟨hed, hed', u, u', h1, h2, hne⟩).elim
          (fun hce => not_mem_self M c ((ord_mem M ha.1 hc).1 e c he hce))
          (fun ece => not_mem_self M e (mem_ceq_r M ece he)))
      ⟨fun h1 => match ha'.2.1 e hed' with
        | ⟨u', h2⟩ => InG_resp M (ceq_refl M.R _) (ceq_refl M.R _) (ceq_symm M.R (noBad u u' h1 h2)) h2,
       fun h2 => match ha.2.1 e hed with
        | ⟨u', h1⟩ => InG_resp M (ceq_refl M.R _) (ceq_refl M.R _) (noBad u' u h1 h2) h1⟩
    have hg1 : S.G w c g := ha.2.2.2.2 c w hc hw
    have hg2 : S.G w' c g' := ha'.2.2.2.2 c w' hc' hw'
    exact hnw (S.fn g' c w w' (S.loc g g' c w agree hg1) hg2)

/-! ## existence -/

/-- the value at b, from some attempt -/
def Val (b z : M.D) : Prop := ∃ g d, Att S g d ∧ In M b d ∧ InG M g b z

theorem val_uniq (K : CP.Classical') {b z z' : M.D} (h1 : Val S b z) (h2 : Val S b z') : Ceq M.R z z' :=
  match h1, h2 with
  | ⟨_, _, ha, hb, hz⟩, ⟨_, _, ha', hb', hz'⟩ => att_uniq S K ha ha' b hb hb' z z' hz hz'

theorem att_exists (K : CP.Classical') : ∀ a, Ord M a → ∃ g d, Att S g d ∧ In M a d := by
  intro a0' ha0'
  let Lack : (Nat → M.D) → Prop := fun v => ¬ ∃ g d, Att S g d ∧ In M (v 0) d
  have hLack : Def M Lack := def_not M (def_congr M (fun _ => Iff.rfl)
    (def_ex M (def_ex M (def_and M (def_Att S 1 0) (def_mem M 2 0)))))
  refine CP.dne K _ (fun hn => ?_)
  match ord_least M K hLack (fun _ => M.d0) ⟨a0', ha0', hn⟩ with
  | ⟨a, ha, hLa, amin⟩ =>
    have hasAtt : ∀ b, In M b a → ∃ g d, Att S g d ∧ In M b d := fun b hb =>
      CP.dne K _ (fun hnb => (amin b (ord_mem M ha hb) hnb).elim (fun h => not_mem_self M a (ha.1 b a hb h))
        (fun e => not_mem_self M b (mem_ceq_r M e hb)))
    have hasVal : ∀ b, In M b a → ∃ z, Val S b z := fun b hb => match hasAtt b hb with
      | ⟨g, d, hat, hbd⟩ => match hat.2.1 b hbd with
        | ⟨z, hz⟩ => ⟨z, g, d, hat, hbd, hz⟩
    -- collect the pairs ⟨b, value at b⟩, b ∈ a
    let Θ : (Nat → M.D) → Prop := fun u => ∃ y, Val S (u 0) y ∧ OPs M.R (u 1) (u 0) y
    have hΘ : Def M Θ := def_congr M (fun _ => Iff.rfl) (def_ex M (def_and M
      (def_congr M (fun _ => Iff.rfl) (def_ex M (def_ex M (def_and M (def_Att S 1 0)
        (def_and M (def_mem M 3 0) (def_InG M 1 3 2))))))
      (def_op M 2 1 0)))
    match repl M hΘ (fun _ => M.d0) a (fun w _ z z' ⟨y, hy, hoy⟩ ⟨y', hy', hoy'⟩ =>
        op_uniq M hoy (op_resp M hoy' (ceq_refl M.R _) (ceq_refl M.R _) (ceq_symm M.R (val_uniq S K hy hy')))) with
    | ⟨G0, hG0⟩ =>
      have G0_in : ∀ c z, InG M G0 c z → ∃ b, In M b a ∧ Ceq M.R c b ∧ ∃ y, Val S b y ∧ Ceq M.R z y :=
        fun c z ⟨p, hp, ho⟩ => match (hG0 p).1 hp with
          | ⟨b, hb, y, hy, hoy⟩ =>
            have e := op_inj' M ho hoy
            ⟨b, hb, e.1, y, hy, e.2⟩
      have G0_of : ∀ c z, In M c a → Val S c z → InG M G0 c z := fun c z hc hz =>
        match op_exists M c z with
        | ⟨p, hp⟩ => ⟨p, (hG0 p).2 ⟨c, hc, z, hz, hp⟩, hp⟩
      have G0_tot : ∀ c, In M c a → ∃ z, InG M G0 c z := fun c hc => match hasVal c hc with
        | ⟨z, hz⟩ => ⟨z, G0_of c z hc hz⟩
      -- G0 agrees with an attempt below a point of both domains
      have agreeAtt : ∀ g d b, Att S g d → In M b d → In M b a → ∀ c, In M c b → ∀ z,
          InG M g c z ↔ InG M G0 c z := fun g d b hat hbd hba c hc z =>
        have hcd : In M c d := hat.1.1 b c hbd hc
        have hca : In M c a := ha.1 b c hba hc
        ⟨fun h => G0_of c z hca ⟨g, d, hat, hcd, h⟩,
         fun h => match G0_in c z h with
          | ⟨b', _, ecb, y, hy, ezy⟩ => match hat.2.1 c hcd with
            | ⟨u, hu⟩ =>
              have e1 : Ceq M.R u y := val_uniq S K ⟨g, d, hat, mem_ceq_l M ecb hcd,
                InG_resp M (ceq_refl M.R _) ecb (ceq_refl M.R _) hu⟩ hy
              InG_resp M (ceq_refl M.R _) (ceq_refl M.R _) (ceq_trans M.R e1 (ceq_symm M.R ezy)) hu⟩
      match S.ex G0 a ha G0_tot with
      | ⟨y0, hy0⟩ => match op_exists M a y0 with
        | ⟨p0, hp0⟩ => match sing_exists M p0 with
          | ⟨s0, hs0⟩ => match union2_exists M G0 s0 with
            | ⟨g, hg⟩ => match succ_exists M a with
              | ⟨d, hd⟩ =>
                -- entries of g
                have g_cases : ∀ c z, InG M g c z → InG M G0 c z ∨ (Ceq M.R c a ∧ Ceq M.R z y0) :=
                  fun c z ⟨p, hp, ho⟩ => ((hg p).1 hp).elim (fun h => .inl ⟨p, h, ho⟩)
                    (fun h => .inr (op_inj' M (op_resp M ho ((hs0 p).1 h) (ceq_refl M.R _) (ceq_refl M.R _)) hp0))
                have g_of : ∀ c z, InG M G0 c z → InG M g c z := fun c z ⟨p, hp, ho⟩ => ⟨p, (hg p).2 (.inl hp), ho⟩
                have g_top : InG M g a y0 := ⟨p0, (hg p0).2 (.inr ((hs0 p0).2 (ceq_refl M.R _))), hp0⟩
                have not_top : ∀ c z, InG M G0 c z → ¬ Ceq M.R c a := fun c z h e => match G0_in c z h with
                  | ⟨b, hb, ecb, _, _, _⟩ => not_mem_self M a (mem_ceq_l M (ceq_trans M.R (ceq_symm M.R ecb) e) hb)
                have agreeTop : ∀ c, In M c a → ∀ z, InG M g c z ↔ InG M G0 c z := fun c hc z =>
                  ⟨fun h => (g_cases c z h).elim id (fun ⟨e, _⟩ => (not_mem_self M a (mem_ceq_l M e hc)).elim),
                   g_of c z⟩
                have hatt : Att S g d := ⟨ord_succ M ha hd,
                  fun c hc => ((hd c).1 hc).elim (fun h => match G0_tot c h with
                      | ⟨z, hz⟩ => ⟨z, g_of c z hz⟩)
                    (fun e => ⟨y0, InG_resp M (ceq_refl M.R _) (ceq_symm M.R e) (ceq_refl M.R _) g_top⟩),
                  fun c z h => (g_cases c z h).elim (fun h' => match G0_in c z h' with
                      | ⟨b, hb, ecb, _, _, _⟩ => (hd c).2 (.inl (mem_ceq_l M (ceq_symm M.R ecb) hb)))
                    (fun ⟨e, _⟩ => (hd c).2 (.inr e)),
                  fun c z z' h1 h2 => match g_cases c z h1, g_cases c z' h2 with
                    | .inl h1', .inl h2' => match G0_in c z h1', G0_in c z' h2' with
                      | ⟨b, _, ecb, y, hy, ezy⟩, ⟨b', _, ecb', y', hy', ezy'⟩ =>
                        have hy2 : Val S b' y := match hy with
                          | ⟨g1, d1, a1, b1, i1⟩ => ⟨g1, d1, a1, mem_ceq_l M (ceq_trans M.R (ceq_symm M.R ecb) ecb') b1,
                              InG_resp M (ceq_refl M.R _) (ceq_trans M.R (ceq_symm M.R ecb) ecb') (ceq_refl M.R _) i1⟩
                        ceq_trans M.R ezy (ceq_trans M.R (val_uniq S K hy2 hy') (ceq_symm M.R ezy'))
                    | .inl h1', .inr ⟨e, _⟩ => (not_top c z h1' e).elim
                    | .inr ⟨e, _⟩, .inl h2' => (not_top c z' h2' e).elim
                    | .inr ⟨_, e1⟩, .inr ⟨_, e2⟩ => ceq_trans M.R e1 (ceq_symm M.R e2),
                  fun c z hc h => ((hd c).1 hc).elim
                    (fun hca => match g_cases c z h with
                      | .inl h' => match G0_in c z h' with
                        | ⟨b, hb, ecb, y, ⟨g1, d1, a1, b1, i1⟩, ezy⟩ =>
                          -- the value from attempt g1 satisfies the step there
                          have st : S.G y b g1 := a1.2.2.2.2 b y b1 i1
                          have ag : ∀ e, In M e b → ∀ u, InG M g1 e u ↔ InG M g e u := fun e he u =>
                            (agreeAtt g1 d1 b a1 b1 hb e he u).trans
                              (agreeTop e (ha.1 b e hb he) u).symm
                          G_resp S (ceq_symm M.R ezy) (ceq_symm M.R ecb) (ceq_refl M.R _) (S.loc g1 g b y ag st)
                      | .inr ⟨e, _⟩ => (not_mem_self M a (mem_ceq_l M e hca)).elim)
                    (fun eca => match g_cases c z h with
                      | .inl h' => (not_top c z h' eca).elim
                      | .inr ⟨_, ez⟩ =>
                        G_resp S (ceq_symm M.R ez) (ceq_symm M.R eca) (ceq_refl M.R _)
                          (S.loc G0 g a y0 (fun e he u => (agreeTop e he u).symm) hy0))⟩
                exact hLa ⟨g, d, hatt, (hd a).2 (.inr (ceq_refl M.R a))⟩

/-- the value of the recursion at every ordinal -/
theorem val_exists (K : CP.Classical') {a : M.D} (ha : Ord M a) : ∃ z, Val S a z :=
  match att_exists S K a ha with
  | ⟨g, d, hat, had⟩ => match hat.2.1 a had with
    | ⟨z, hz⟩ => ⟨z, g, d, hat, had, hz⟩

end IZ

end Found

#print axioms Found.IZ.def_Att
#print axioms Found.IZ.att_uniq
#print axioms Found.IZ.att_exists
#print axioms Found.IZ.val_exists
#print axioms Found.IZ.def_InG
#print axioms Found.IZ.InG_resp
#print axioms Found.IZ.G_resp
#print axioms Found.IZ.def_G
#print axioms Found.IZ.val_uniq
