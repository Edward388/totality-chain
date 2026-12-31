/-
  Shared tool R5, part 4. found/IZ9 — the stage recursion for reflection
  inside a model of ZF, for a finite list Ψ of L0 formulas:
  * WBL Ψ Y w: every formula of Ψ has its witness bound at level Y below w;
    definable, monotone, and some ordinal above any given ordinal works;
  * the stage step: the value at b is the least ordinal including every
    earlier (ordinal) value u and bounding the witnesses of Ψ for
    parameters from V_u; it is local, functional and total (bounds for each
    member of the set-function are collected by replacement).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.IZ8

namespace Found

namespace IZ

open FO FOCT NBGc RF

variable (M : ZM)

def WBL : List Fm → M.D → M.D → Prop
  | [], _, _ => True
  | ψ :: Ψ, Y, w => WBv M ψ (bound ψ) Y w ∧ WBL Ψ Y w

def L0L' (Ψ : List Fm) : Prop := ∀ ψ, ψ ∈ Ψ → L0 ψ

theorem fv_b (ψ : Fm) : FV (bound ψ + 1) ψ := fv_mono ψ (Nat.le_succ _) (fv_bound ψ)

theorem def_WBL : (Ψ : List Fm) → L0L' Ψ → (a b : Nat) → Def M (fun u => WBL M Ψ (u a) (u b))
  | [], _, _, _ => def_true M
  | ψ :: Ψ, h, a, b => def_and M (def_WBv M ψ (bound ψ) (h ψ (.head _)) (fv_b ψ) a b)
      (def_WBL Ψ (fun x m => h x (.tail _ m)) a b)

theorem wbl_mono (K : CP.Classical') : (Ψ : List Fm) → L0L' Ψ → ∀ {Y w w' : M.D}, Ord M w → Ord M w' →
    (∀ t, In M t w → In M t w') → WBL M Ψ Y w → WBL M Ψ Y w'
  | [], _, _, _, _, _, _, _, _ => trivial
  | ψ :: Ψ, h, _, _, _, hw, hw', hs, hb =>
    ⟨wbv_mono M ψ (bound ψ) K (h ψ (.head _)) (fv_b ψ) hw hw' hs hb.1,
     wbl_mono K Ψ (fun x m => h x (.tail _ m)) hw hw' hs hb.2⟩

/-- an ordinal including two ordinals -/
theorem ord_join {a b : M.D} (ha : Ord M a) (hb : Ord M b) :
    ∃ c, Ord M c ∧ (∀ t, In M t a → In M t c) ∧ (∀ t, In M t b → In M t c) :=
  match pairing M a b with
  | ⟨p, hp⟩ => match union_ex M p with
    | ⟨c, hc⟩ => ⟨c, ord_union M (fun y hy => ((hp y).1 hy).elim (fun e => ord_resp M (ceq_symm M.R e) ha)
        (fun e => ord_resp M (ceq_symm M.R e) hb)) hc,
      fun t ht => (hc t).2 ⟨a, (hp a).2 (.inl (ceq_refl M.R a)), ht⟩,
      fun t ht => (hc t).2 ⟨b, (hp b).2 (.inr (ceq_refl M.R b)), ht⟩⟩

theorem wbl_ex (K : CP.Classical') : (Ψ : List Fm) → L0L' Ψ → ∀ (Y u : M.D), Ord M u →
    ∃ w, Ord M w ∧ (∀ t, In M t u → In M t w) ∧ WBL M Ψ Y w
  | [], _, _, u, hu => ⟨u, hu, fun _ h => h, trivial⟩
  | ψ :: Ψ, h, Y, u, hu => match wbl_ex K Ψ (fun x m => h x (.tail _ m)) Y u hu,
      wbv_ex M ψ (bound ψ) K (h ψ (.head _)) (fv_b ψ) Y with
    | ⟨_, hw1, hs1, hb1⟩, ⟨_, hw2, hb2⟩ => match ord_join M hw1 hw2 with
      | ⟨c, hc, h1, h2⟩ => ⟨c, hc, fun t ht => h1 t (hs1 t ht),
          wbv_mono M ψ (bound ψ) K (h ψ (.head _)) (fv_b ψ) hw2 hc h2 hb2,
          wbl_mono M K Ψ (fun x m => h x (.tail _ m)) hw1 hc h1 hb1⟩

section S

variable (Ψ : List Fm) (hΨ : L0L' Ψ)

/-- the condition on a stage value y at b, given earlier values g -/
def QS (y b g : M.D) : Prop :=
  Ord M y ∧ ∀ c, In M c b → ∀ u, InG M g c u → Ord M u →
    (∀ t, In M t u → In M t y) ∧ ∃ yu, Vl M u yu ∧ WBL M Ψ yu y

include hΨ in
theorem def_QS (yi bi gi : Nat) : Def M (fun v => QS M Ψ (v yi) (v bi) (v gi)) :=
  def_and M (def_Ord M yi) (def_congr M (fun _ => Iff.rfl) (def_all M (def_imp M (def_mem M 0 (bi + 1))
    (def_all M (def_imp M (def_InG M (gi + 2) 1 0) (def_imp M (def_Ord M 0)
      (def_and M (def_all M (def_imp M (def_mem M 0 1) (def_mem M 0 (yi + 3))))
        (def_ex M (def_and M (def_Vl M 1 0) (def_WBL M Ψ hΨ 0 (yi + 3)))))))))))

def GS (y b g : M.D) : Prop := QS M Ψ y b g ∧ ∀ y', QS M Ψ y' b g → ∀ t, In M t y → In M t y'

include hΨ in
theorem def_GS : Def M (fun v => GS M Ψ (v 0) (v 1) (v 2)) :=
  def_and M (def_QS M Ψ hΨ 0 1 2) (def_congr M (fun _ => Iff.rfl) (def_all M (def_imp M (def_QS M Ψ hΨ 0 2 3)
    (def_all M (def_imp M (def_mem M 0 2) (def_mem M 0 1))))))

theorem qs_loc {g g' b y : M.D} (ag : ∀ c, In M c b → ∀ z, InG M g c z ↔ InG M g' c z) (h : QS M Ψ y b g) :
    QS M Ψ y b g' :=
  ⟨h.1, fun c hc u hu hou => h.2 c hc u ((ag c hc u).2 hu) hou⟩

/-- the bound for one member p = ⟨c, u⟩ of the set-function -/
def RS (v : Nat → M.D) : Prop := ∀ c u, OPs M.R (v 1) c u → In M c (v 2) → Ord M u →
    (∀ t, In M t u → In M t (v 0)) ∧ ∃ yu, Vl M u yu ∧ WBL M Ψ yu (v 0)

def ThS (v : Nat → M.D) : Prop := Ord M (v 1) ∧ RS M Ψ (tri (v 1) (v 0) (v 2)) ∧
    ∀ y', Ord M y' → RS M Ψ (tri y' (v 0) (v 2)) → ∀ t, In M t (v 1) → In M t y'

include hΨ in
theorem qs_ex (K : CP.Classical') (g b : M.D) : ∃ y, QS M Ψ y b g := by
  have hR : Def M (RS M Ψ) := def_congr M (fun _ => Iff.rfl) (def_all M (def_all M (def_imp M (def_op M 3 1 0)
    (def_imp M (def_mem M 1 4) (def_imp M (def_Ord M 0) (def_and M
      (def_all M (def_imp M (def_mem M 0 1) (def_mem M 0 3)))
      (def_ex M (def_and M (def_Vl M 1 0) (def_WBL M Ψ hΨ 0 3)))))))))
  have rex : ∀ p, ∃ y, Ord M y ∧ RS M Ψ (ext (ext (fun _ => b) p) y) := fun p =>
    (K.lem (∃ c u, OPs M.R p c u ∧ In M c b ∧ Ord M u)).elim
      (fun ⟨c, u, hop, _, hou⟩ => match vl_exists M K hou with
        | ⟨yu, hyu⟩ => match wbl_ex M K Ψ hΨ yu u hou with
          | ⟨w, hw, hs, hwb⟩ => ⟨w, hw, fun c' u' hop' _ hou' =>
            have e := op_inj' M hop hop'
            ⟨fun t ht => hs t ((e.2 t).2 ht), yu, vl_resp M e.2 (ceq_refl M.R yu) hyu, hwb⟩⟩)
      (fun hn => match empty_ord M with
        | ⟨e0, he0⟩ => ⟨e0, he0, fun c u hop hc hou => (hn ⟨c, u, hop, hc, hou⟩).elim⟩)
  have hΘ : Def M (ThS M Ψ) := def_and M (def_Ord M 1) (def_and M
    (def_congr M (fun _ => Iff.rfl) (def_ren M (opσ 1 0 2) hR))
    (def_congr M (fun _ => Iff.rfl) (def_all M (def_imp M (def_Ord M 0)
      (def_imp M (def_congr M (fun _ => Iff.rfl) (def_ren M (opσ 0 1 3) hR))
        (def_all M (def_imp M (def_mem M 0 3) (def_mem M 0 1))))))))
  have least : ∀ p, ∃ y, ThS M Ψ (ext (ext (fun _ => b) y) p) := fun p =>
    match ord_least M K hR (ext (fun _ => b) p) (rex p) with
    | ⟨y, hy, hRy, ymin⟩ => ⟨y, hy, hRy, fun y' hy' hR' t ht => (ymin y' hy' hR').elim
        (fun hm => hy'.1 y t hm ht) (fun e => (e t).1 ht)⟩
  match repl M hΘ (fun _ => b) g (fun _ _ z z' ⟨o1, h1, m1⟩ ⟨o2, h2, m2⟩ t =>
      ⟨fun ht => m1 z' o2 h2 t ht, fun ht => m2 z o1 h1 t ht⟩) with
  | ⟨W, hW⟩ => match union_ex M W with
    | ⟨U, hU⟩ =>
      have hWo : ∀ y, In M y W → Ord M y := fun y hy => match (hW y).1 hy with
        | ⟨_, _, ho, _, _⟩ => ho
      exact ⟨U, ord_union M hWo hU, fun c hc u ⟨p, hp, hop⟩ hou =>
        match least p with
        | ⟨y, hy, hRy, ymin⟩ =>
          have hyW : In M y W := (hW y).2 ⟨p, hp, hy, hRy, ymin⟩
          have hyU : ∀ t, In M t y → In M t U := fun t ht => (hU t).2 ⟨y, hyW, ht⟩
          match hRy c u hop hc hou with
          | ⟨hs, yu, hyu, hwb⟩ => ⟨fun t ht => hyU t (hs t ht), yu, hyu,
              wbl_mono M K Ψ hΨ hy (ord_union M hWo hU) hyU hwb⟩⟩

include hΨ in
/-- the stage step -/
def stepS (K : CP.Classical') : Step M where
  G := GS M Ψ
  dG := def_GS M Ψ hΨ
  loc := fun _ _ _ _ ag h => ⟨qs_loc M Ψ ag h.1, fun y' hq => h.2 y' (qs_loc M Ψ (fun c hc z => (ag c hc z).symm) hq)⟩
  fn := fun _ _ _ _ h1 h2 t => ⟨fun ht => h1.2 _ h2.1 t ht, fun ht => h2.2 _ h1.1 t ht⟩
  ex := fun g b _ _ =>
    let P : (Nat → M.D) → Prop := fun v => QS M Ψ (v 0) (v 1) (v 2)
    match ord_least M K (P := P) (def_QS M Ψ hΨ 0 1 2) (ext (fun _ => g) b)
        (match qs_ex M Ψ hΨ K g b with
          | ⟨y, hy⟩ => ⟨y, hy.1, hy⟩) with
    | ⟨y, _, hq, ymin⟩ => ⟨y, hq, fun y' hq' t ht => (ymin y' hq'.1 hq').elim
        (fun hm => hq'.1.1 y t hm ht) (fun e => (e t).1 ht)⟩

end S

end IZ

end Found

#print axioms Found.IZ.def_WBL
#print axioms Found.IZ.wbl_ex
#print axioms Found.IZ.def_GS
#print axioms Found.IZ.qs_ex
#print axioms Found.IZ.stepS
#print axioms Found.IZ.fv_b
#print axioms Found.IZ.wbl_mono
#print axioms Found.IZ.ord_join
#print axioms Found.IZ.def_QS
#print axioms Found.IZ.qs_loc
