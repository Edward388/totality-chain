/-
  Shared tool R4. found/IZ5 — the cumulative hierarchy inside a model of
  ZF, as an instance of found/IZ4:
  * the step: y is the set of all x included in an earlier value
    (V_β = ⋃_{γ<β} P(V_γ)); it is local, functional, and total (the
    candidates lie in the power set of ⋃⋃⋃g, so separation suffices);
  * Vl α y (y = V_α): definable, invariant under coextension, defined at
    every ordinal;
  * x ∈ V_α iff x ⊆ V_γ for some γ < α; every level is transitive and
    closed under subsets of members; earlier levels are included and are
    members;
  * every set belongs to some level (least levels of the members,
    collected by replacement, and their union).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.IZ4

namespace Found

namespace IZ

open FO FOCT NBGc

variable (M : ZM)

/-- the step of the hierarchy -/
def GV (y b g : M.D) : Prop := ∀ x, In M x y ↔ ∃ c, In M c b ∧ ∃ u, InG M g c u ∧ ∀ s, In M s x → In M s u

theorem def_GV : Def M (fun v => GV M (v 0) (v 1) (v 2)) :=
  def_congr M (fun _ => Iff.rfl) (def_all M (def_iff M (def_mem M 0 1)
    (def_ex M (def_and M (def_mem M 0 3) (def_ex M (def_and M (def_InG M 5 1 0)
      (def_all M (def_imp M (def_mem M 0 3) (def_mem M 0 1)))))))))

/-- values of a set-function lie in ⋃⋃g -/
theorem val_in_uu {g c u : M.D} (h : InG M g c u) {U1 U2 : M.D}
    (h1 : ∀ s, In M s U1 ↔ ∃ t, In M t g ∧ In M s t) (h2 : ∀ s, In M s U2 ↔ ∃ t, In M t U1 ∧ In M s t) :
    In M u U2 :=
  match h, pairing M c u with
  | ⟨p, hp, ho⟩, ⟨d, hd⟩ =>
    have hdp : In M d p := ((op_sem M.R p c u).1 ho d).2 (.inr hd)
    (h2 u).2 ⟨d, (h1 d).2 ⟨p, hp, hdp⟩, (hd u).2 (.inr (ceq_refl M.R u))⟩

def stepV : Step M where
  G := GV M
  dG := def_GV M
  loc := fun _ _ _ _ ag h x => (h x).trans
    ⟨fun ⟨c, hc, u, hu, hs⟩ => ⟨c, hc, u, (ag c hc u).1 hu, hs⟩,
     fun ⟨c, hc, u, hu, hs⟩ => ⟨c, hc, u, (ag c hc u).2 hu, hs⟩⟩
  fn := fun _ _ _ _ h1 h2 x => (h1 x).trans (h2 x).symm
  ex := fun g b _ _ =>
    match union_ex M g with
    | ⟨U1, h1⟩ => match union_ex M U1 with
      | ⟨U2, h2⟩ => match union_ex M U2 with
        | ⟨U3, h3⟩ => match power_ex M U3 with
          | ⟨P3, hP3⟩ =>
            let Q : (Nat → M.D) → Prop := fun v =>
              ∃ c, In M c (v 2) ∧ ∃ u, InG M (v 3) c u ∧ ∀ s, In M s (v 0) → In M s u
            have hQ : Def M Q := def_congr M (fun _ => Iff.rfl) (def_ex M (def_and M (def_mem M 0 3)
              (def_ex M (def_and M (def_InG M 5 1 0) (def_all M (def_imp M (def_mem M 0 3) (def_mem M 0 1)))))))
            let par : Nat → M.D := fun n => match n with
              | 0 => M.d0
              | 1 => b
              | 2 => g
              | _ => M.d0
            match sep M hQ par P3 with
            | ⟨Y, hY⟩ => ⟨Y, fun x =>
              ⟨fun hx => ((hY x).1 hx).2,
               fun ⟨c, hc, u, hu, hs⟩ => (hY x).2 ⟨(hP3 x).2 (fun s hsx =>
                  (h3 s).2 ⟨u, val_in_uu M hu h1 h2, hs s hsx⟩), c, hc, u, hu, hs⟩⟩⟩

/-- y = V_a -/
def Vl (a y : M.D) : Prop := Val (stepV M) a y

theorem def_Vl (i j : Nat) : Def M (fun v => Vl M (v i) (v j)) :=
  def_congr M (fun _ => Iff.rfl) (def_ex M (def_ex M (def_and M (def_Att (stepV M) 1 0)
    (def_and M (def_mem M (i + 2) 0) (def_InG M 1 (i + 2) (j + 2))))))

theorem vl_resp {a y a' y' : M.D} (ea : Ceq M.R a a') (ey : Ceq M.R y y') (h : Vl M a y) : Vl M a' y' :=
  def_resp M (def_Vl M 0 1) (v := tri a y a) (w := tri a' y' a') (fun n => match n with
    | 0 => ea
    | 1 => ey
    | 2 => ea
    | _ + 3 => ea) h

theorem vl_exists (K : CP.Classical') {a : M.D} (ha : Ord M a) : ∃ y, Vl M a y := val_exists (stepV M) K ha

theorem vl_uniq (K : CP.Classical') {a y y' : M.D} (h1 : Vl M a y) (h2 : Vl M a y') : Ceq M.R y y' := val_uniq (stepV M) K h1 h2

/-- x ∈ V_a iff x ⊆ V_c for some c ∈ a -/
theorem vl_mem (K : CP.Classical') {a y : M.D} (h : Vl M a y) (x : M.D) :
    In M x y ↔ ∃ c, In M c a ∧ ∃ u, Vl M c u ∧ ∀ s, In M s x → In M s u :=
  match h with
  | ⟨g, d, hat, had, hy⟩ =>
    have st : GV M y a g := hat.2.2.2.2 a y had hy
    ⟨fun hx => match (st x).1 hx with
      | ⟨c, hc, u, hu, hs⟩ => ⟨c, hc, u, ⟨g, d, hat, hat.1.1 a c had hc, hu⟩, hs⟩,
     fun ⟨c, hc, u, hu, hs⟩ =>
      have hcd : In M c d := hat.1.1 a c had hc
      match hat.2.1 c hcd with
      | ⟨u', hu'⟩ =>
        have e : Ceq M.R u u' := vl_uniq M K hu ⟨g, d, hat, hcd, hu'⟩
        (st x).2 ⟨c, hc, u', hu', fun s hsx => (e s).1 (hs s hsx)⟩⟩

theorem vl_trans (K : CP.Classical') {a y : M.D} (ha : Ord M a) (h : Vl M a y) : Trans M y := fun x w hx hw =>
  match (vl_mem M K h x).1 hx with
  | ⟨c, hc, _, hu, hs⟩ => match (vl_mem M K hu w).1 (hs w hw) with
    | ⟨c', hc', u', hu', hs'⟩ => (vl_mem M K h w).2 ⟨c', ha.1 c c' hc hc', u', hu', hs'⟩

theorem vl_sub (K : CP.Classical') {a y x z : M.D} (h : Vl M a y) (hz : In M z y) (hs : ∀ s, In M s x → In M s z) : In M x y :=
  match (vl_mem M K h z).1 hz with
  | ⟨c, hc, u, hu, hs'⟩ => (vl_mem M K h x).2 ⟨c, hc, u, hu, fun s hsx => hs' s (hs s hsx)⟩

/-- earlier levels are included -/
theorem vl_mono (K : CP.Classical') {a y c u : M.D} (ha : Ord M a) (h : Vl M a y) (hc : In M c a) (hu : Vl M c u) :
    ∀ s, In M s u → In M s y := fun s hsu =>
  match (vl_mem M K hu s).1 hsu with
  | ⟨c', hc', u', hu', hs⟩ => (vl_mem M K h s).2 ⟨c', ha.1 c c' hc hc', u', hu', hs⟩

theorem vl_mem_of (K : CP.Classical') {a y c u : M.D} (h : Vl M a y) (hc : In M c a) (hu : Vl M c u) : In M u y :=
  (vl_mem M K h u).2 ⟨c, hc, u, hu, fun _ h' => h'⟩

/-- levels grow with inclusion of ordinals -/
theorem vl_mono' (K : CP.Classical') {a y c u : M.D} (ha : Ord M a) (hc : Ord M c) (h : Vl M a y) (hu : Vl M c u)
    (hca : ∀ s, In M s c → In M s a) : ∀ s, In M s u → In M s y :=
  match ord_sub M K hc ha hca with
  | .inl hm => vl_mono M K ha h hm hu
  | .inr e => fun s hs => ((vl_uniq M K (vl_resp M e (ceq_refl M.R u) hu) h) s).1 hs

/-- every set belongs to some level -/
theorem vl_cover (K : CP.Classical') (x : M.D) : ∃ a y, Ord M a ∧ Vl M a y ∧ In M x y := by
  let No : (Nat → M.D) → Prop := fun v => ¬ ∃ a, Ord M a ∧ ∃ y, Vl M a y ∧ In M (v 0) y
  have hNo : Def M No := def_not M (def_congr M (fun _ => Iff.rfl) (def_ex M (def_and M (def_Ord M 0)
    (def_ex M (def_and M (def_Vl M 1 0) (def_mem M 2 0))))))
  refine CP.dne K _ (fun hn => ?_)
  match found M hNo (fun _ => M.d0) ⟨x, fun ⟨a, ha, y, hy, hxy⟩ => hn ⟨a, y, ha, hy, hxy⟩⟩ with
  | ⟨x0, hx0, xmin⟩ =>
    have hmem : ∀ t, In M t x0 → ∃ a, Ord M a ∧ ∃ y, Vl M a y ∧ In M t y := fun t ht =>
      CP.dne K _ (fun hnt => xmin t ht hnt)
    -- least levels of the members
    let L : (Nat → M.D) → Prop := fun u => ∃ y, Vl M (u 0) y ∧ In M (u 1) y
    have hL : Def M L := def_congr M (fun _ => Iff.rfl) (def_ex M (def_and M (def_Vl M 1 0) (def_mem M 2 0)))
    let Least : (Nat → M.D) → Prop := fun u => Ord M (u 1) ∧ (∃ y, Vl M (u 1) y ∧ In M (u 0) y) ∧
      ∀ b, Ord M b → (∃ y, Vl M b y ∧ In M (u 0) y) → In M (u 1) b ∨ Ceq M.R (u 1) b
    have hLeast : Def M Least := def_and M (def_Ord M 1) (def_and M
      (def_congr M (fun _ => Iff.rfl) (def_ex M (def_and M (def_Vl M 2 0) (def_mem M 1 0))))
      (def_congr M (fun _ => Iff.rfl) (def_all M (def_imp M (def_Ord M 0)
        (def_imp M (def_ex M (def_and M (def_Vl M 1 0) (def_mem M 2 0)))
          (def_or M (def_mem M 2 0) (def_ceq M 2 0)))))))
    have least_ex : ∀ t, In M t x0 → ∃ a, Least (ext (ext (fun _ => M.d0) a) t) := fun t ht =>
      match ord_least M K hL (ext (fun _ => M.d0) t) (match hmem t ht with
        | ⟨a, ha, y, hy, hty⟩ => ⟨a, ha, y, hy, hty⟩) with
      | ⟨a, ha, ⟨y, hy, hty⟩, amin⟩ => ⟨a, ha, ⟨y, hy, hty⟩, fun b hb hb' => amin b hb hb'⟩
    match repl M hLeast (fun _ => M.d0) x0 (fun t _ a a' ⟨ha, h1, m1⟩ ⟨ha', h2, m2⟩ =>
        match m1 a' ha' h2, m2 a ha h1 with
        | .inr e, _ => e
        | .inl _, .inr e => ceq_symm M.R e
        | .inl h, .inl h' => (not_mem_self M a' (ha'.1 a a' h h')).elim) with
    | ⟨A, hA⟩ =>
      have hAord : ∀ a, In M a A → Ord M a := fun a haA => match (hA a).1 haA with
        | ⟨_, _, ho, _, _⟩ => ho
      match union_ex M A with
      | ⟨U, hU⟩ =>
        have hUo : Ord M U := ord_union M hAord hU
        match vl_exists M K hUo, succ_exists M U with
        | ⟨yU, hyU⟩, ⟨s, hs⟩ =>
          have hso : Ord M s := ord_succ M hUo hs
          match vl_exists M K hso with
          | ⟨ys, hys⟩ =>
            have sub : ∀ t, In M t x0 → In M t yU := fun t ht => match least_ex t ht with
              | ⟨a, ha, ⟨y, hy, hty⟩, amin'⟩ =>
                have haA : In M a A := (hA a).2 ⟨t, ht, ha, ⟨y, hy, hty⟩, amin'⟩
                vl_mono' M K hUo ha hyU hy (fun s' hs' => (hU s').2 ⟨a, haA, hs'⟩) t hty
            exact hx0 ⟨s, hso, ys, hys, (vl_mem M K hys x0).2 ⟨U, (hs U).2 (.inr (ceq_refl M.R U)), yU, hyU, sub⟩⟩

end IZ

end Found

#print axioms Found.IZ.def_GV
#print axioms Found.IZ.stepV
#print axioms Found.IZ.def_Vl
#print axioms Found.IZ.vl_mem
#print axioms Found.IZ.vl_trans
#print axioms Found.IZ.vl_sub
#print axioms Found.IZ.vl_mono'
#print axioms Found.IZ.vl_cover
#print axioms Found.IZ.val_in_uu
#print axioms Found.IZ.vl_resp
#print axioms Found.IZ.vl_exists
#print axioms Found.IZ.vl_uniq
#print axioms Found.IZ.vl_mono
#print axioms Found.IZ.vl_mem_of
