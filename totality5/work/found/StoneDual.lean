/-
  T191 line. found/StoneDual — Stone duality, algebra side, in the classical
  point.  For a Boolean algebra B, Spec B = prime filters with the basic
  opens rep a (found/Stone).
  * compactness: every cover of Spec B by basic opens has a finite subcover;
  * Hausdorff: distinct prime filters are separated by some rep a / rep ¬a;
  * B ≅ Clopen(Spec B): every clopen set is rep a for some a (and rep is
    injective up to ≤, Stone.rep_inj);
  * space side: a Stone space X, given by a Boolean algebra of clopens
    val : B → (X → Prop) (a lattice map that reflects ⊥), separating points
    and compact in the finite-intersection form, is homeomorphic on points
    to Spec B: x ↦ {a | x ∈ val a} is a prime filter, injective up to
    pointwise equality, and every prime filter arises;
  * functor: a lattice map f : B → B' gives Spec B' → Spec B (preimage),
    continuous: the preimage of rep a is rep (f a).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Stone

namespace Found

namespace StoneD

open CP PF Stone

variable (K : Classical') (H : HA.{0}) (hbool : ∀ a, H.le H.top (H.join a (HA.neg H a)))

abbrev Spec : Type := {P : H.car → Prop // PFilt H P}

theorem mL_mem (P : Spec H) : (l : List H.car) → (∀ x, x ∈ l → P.val x) → P.val (mL H l)
  | [], _ => P.property.top
  | x :: l, h => P.property.meet _ _ (h x (.head _)) (mL_mem P l (fun y m => h y (.tail _ m)))

theorem mL_mem' (P : Spec H) (l : List H.car) (h : ∀ x, x ∈ l → P.val x) : P.val (mL H l) :=
  mL_mem H P l h

/-- choose, for each element of a list of negations of covers, the cover -/
theorem pick (C : H.car → Prop) : (l : List H.car) → (∀ x, x ∈ l → ∃ c, C c ∧ x = HA.neg H c) →
    ∃ cs : List H.car, (∀ c, c ∈ cs → C c) ∧ ∀ x, x ∈ l → ∃ c, c ∈ cs ∧ x = HA.neg H c
  | [], _ => ⟨[], ⟨fun _ m => (by cases m), fun _ m => (by cases m)⟩⟩
  | x :: l, h => match h x (.head _), pick C l (fun y m => h y (.tail _ m)) with
    | ⟨c, hc, ex⟩, ⟨cs, hcs, hl⟩ => ⟨c :: cs, fun d m => by
        cases m with
        | head => exact hc
        | tail _ m => exact hcs d m,
      fun y m => by
        cases m with
        | head => exact ⟨c, .head _, ex⟩
        | tail _ m => match hl y m with
          | ⟨d, hd, ed⟩ => exact ⟨d, .tail _ hd, ed⟩⟩

include K hbool in
/-- compactness of Spec B -/
theorem compact (C : H.car → Prop) (cover : ∀ P : Spec H, ∃ c, C c ∧ rep H c P) :
    ∃ cs : List H.car, (∀ c, c ∈ cs → C c) ∧ ∀ P : Spec H, ∃ c, c ∈ cs ∧ rep H c P := by
  let N : H.car → Prop := fun x => ∃ c, C c ∧ x = HA.neg H c
  have hG : Gen H N H.bot := dne K _ (fun hB => by
    let P : H.car → Prop := F K H N H.bot
    have hP : PFilt H P := ⟨fun _ _ hle h => gen_up H h hle, fun _ _ h1 h2 => gen_meet H h1 h2, gen_top H _,
      fun hb => F_avoids K H _ _ hB hb, fun x y hj => F_prime K H _ _ hB x y hj⟩
    match cover ⟨P, hP⟩ with
    | ⟨c, hc, hr⟩ =>
      have hn : P (HA.neg H c) := gen_of H (Or.inl ⟨c, hc, rfl⟩)
      exact F_avoids K H _ _ hB (gen_up H (gen_meet H hr hn) (HA.meet_neg H c)))
  match hG with
  | ⟨l, hl, hle⟩ => match pick H C l hl with
    | ⟨cs, hcs, hx⟩ => exact ⟨cs, hcs, fun P => dne K _ (fun hn => by
        have all : ∀ x, x ∈ l → P.val x := fun x m => match hx x m with
          | ⟨c, mc, ex⟩ => ex ▸ (rep_neg H hbool c P).mpr (fun hr => hn ⟨c, mc, hr⟩)
        exact P.property.nobot (P.property.up _ _ hle (mL_mem H P l all)))⟩

include K hbool in
/-- Hausdorff: distinct prime filters are separated by a basic clopen -/
theorem separated (P Q : Spec H) (h : ¬ ∀ a, P.val a ↔ Q.val a) :
    ∃ a, rep H a P ∧ rep H (HA.neg H a) Q := by
  refine dne K _ (fun hn => h (fun a => ⟨fun hp => dne K _ (fun hq => hn ⟨a, hp, (rep_neg H hbool a Q).mpr hq⟩),
    fun hq => dne K _ (fun hp => hn ⟨HA.neg H a, (rep_neg H hbool a P).mpr hp, ?_⟩)⟩))
  exact (rep_neg H hbool _ Q).mpr (fun hnq => (rep_neg H hbool a Q).mp hnq hq)

def Open (U : Spec H → Prop) : Prop := ∀ P, U P → ∃ c, rep H c P ∧ ∀ Q, rep H c Q → U Q

/-- the join of the members of a list on the U side -/
def jU (U : Spec H → Prop) : List H.car → H.car
  | [] => H.bot
  | c :: cs => match CP.dec K (∀ Q, rep H c Q → U Q) with
    | true => H.join c (jU U cs)
    | false => jU U cs

theorem jU_sound (U : Spec H → Prop) (P : Spec H) : (cs : List H.car) → rep H (jU K H U cs) P → U P
  | [], h => (rep_bot H P h).elim
  | c :: cs, h => by
    unfold jU at h
    cases hd : CP.dec K (∀ Q, rep H c Q → U Q) with
    | true =>
      rw [hd] at h
      exact ((rep_join H _ _ P).mp h).elim (fun hc => (CP.dec_spec K _).mp hd P hc) (jU_sound U P cs)
    | false =>
      rw [hd] at h
      exact jU_sound U P cs h

theorem jU_complete (U : Spec H → Prop) (P : Spec H) (hP : U P) : (cs : List H.car) →
    (∀ c, c ∈ cs → (∀ Q, rep H c Q → U Q) ∨ (∀ Q, rep H c Q → ¬ U Q)) →
    (∃ c, c ∈ cs ∧ rep H c P) → rep H (jU K H U cs) P
  | [], _, ⟨_, m, _⟩ => nomatch m
  | c :: cs, hc, ⟨d, md, hd⟩ => by
    unfold jU
    cases hdc : CP.dec K (∀ Q, rep H c Q → U Q) with
    | true =>
      show rep H (H.join c (jU K H U cs)) P
      cases md with
      | head => exact (rep_join H _ _ P).mpr (Or.inl hd)
      | tail _ m => exact (rep_join H _ _ P).mpr (Or.inr (jU_complete U P hP cs (fun e me => hc e (.tail _ me)) ⟨d, m, hd⟩))
    | false =>
      show rep H (jU K H U cs) P
      cases md with
      | head =>
        exact ((hc c (.head _)).elim (fun hu => absurd ((CP.dec_spec K _).mpr hu) (fun e => Bool.noConfusion (e.symm.trans hdc)))
          (fun hnu => (hnu P hd hP).elim))
      | tail _ m => exact jU_complete U P hP cs (fun e me => hc e (.tail _ me)) ⟨d, m, hd⟩

include K hbool in
/-- every clopen subset of Spec B is a basic clopen rep a -/
theorem clopen_rep (U : Spec H → Prop) (ho : Open H U) (hc : Open H (fun P => ¬ U P)) :
    ∃ a, ∀ P, rep H a P ↔ U P := by
  let C : H.car → Prop := fun c => (∀ Q, rep H c Q → U Q) ∨ (∀ Q, rep H c Q → ¬ U Q)
  have cover : ∀ P : Spec H, ∃ c, C c ∧ rep H c P := fun P => (K.lem (U P)).elim
    (fun hu => match ho P hu with | ⟨c, hr, hs⟩ => ⟨c, Or.inl hs, hr⟩)
    (fun hu => match hc P hu with | ⟨c, hr, hs⟩ => ⟨c, Or.inr hs, hr⟩)
  match compact K H hbool C cover with
  | ⟨cs, hcs, hall⟩ => exact ⟨jU K H U cs, fun P => ⟨jU_sound K H U P cs,
      fun hP => jU_complete K H U P hP cs hcs (hall P)⟩⟩

/-! ## space side -/

structure StoneSp (X : Type) where
  val : H.car → X → Prop
  v_top : ∀ x, val H.top x
  v_bot : ∀ x, ¬ val H.bot x
  v_meet : ∀ a b x, val (H.meet a b) x ↔ val a x ∧ val b x
  v_join : ∀ a b x, val (H.join a b) x ↔ val a x ∨ val b x
  v_mono : ∀ a b x, H.le a b → val a x → val b x
  v_reflect : ∀ a, (∀ x, ¬ val a x) → H.le a H.bot
  separate : ∀ x y, (∀ a, val a x ↔ val a y) → x = y
  compact : ∀ P : H.car → Prop, (∀ l : List H.car, (∀ a, a ∈ l → P a) → ∃ x, val (mL H l) x) →
    ∃ x, ∀ a, P a → val a x

variable {H}

def pt {X : Type} (S : StoneSp H X) (x : X) : Spec H :=
  ⟨fun a => S.val a x, ⟨fun a b h hx => S.v_mono a b x h hx, fun a b ha hb => (S.v_meet a b x).mpr ⟨ha, hb⟩,
    S.v_top x, S.v_bot x, fun a b h => (S.v_join a b x).mp h⟩⟩

theorem pt_inj {X : Type} (S : StoneSp H X) (x y : X) (h : ∀ a, (pt S x).val a ↔ (pt S y).val a) : x = y :=
  S.separate x y h

theorem v_mL {X : Type} (S : StoneSp H X) (x : X) : (l : List H.car) → (∀ a, a ∈ l → S.val a x) → S.val (mL H l) x
  | [], _ => S.v_top x
  | a :: l, h => (S.v_meet _ _ x).mpr ⟨h a (.head _), v_mL S x l (fun b m => h b (.tail _ m))⟩

include K hbool in
/-- every prime filter is the filter of some point -/
theorem pt_surj {X : Type} (S : StoneSp H X) (P : Spec H) : ∃ x, ∀ a, (pt S x).val a ↔ P.val a := by
  have fip : ∀ l : List H.car, (∀ a, a ∈ l → P.val a) → ∃ x, S.val (mL H l) x := fun l hl =>
    dne K _ (fun hn => P.property.nobot (P.property.up _ _
      (S.v_reflect _ (fun x hx => hn ⟨x, hx⟩)) (mL_mem H P l hl)))
  match S.compact P.val fip with
  | ⟨x, hx⟩ => exact ⟨x, fun a => ⟨fun hv => dne K _ (fun hna => by
      have hneg : P.val (HA.neg H a) := (rep_neg H hbool a P).mpr hna
      have := (S.v_meet _ _ x).mpr ⟨hv, hx _ hneg⟩
      exact S.v_bot x (S.v_mono _ _ x (HA.meet_neg H a) this)), hx a⟩⟩

/-! ## morphisms -/

structure LatHom (H' : HA.{0}) where
  f : H.car → H'.car
  f_mono : ∀ a b, H.le a b → H'.le (f a) (f b)
  f_top : H'.le H'.top (f H.top)
  f_bot : H'.le (f H.bot) H'.bot
  f_meet : ∀ a b, H'.le (H'.meet (f a) (f b)) (f (H.meet a b))
  f_join : ∀ a b, H'.le (f (H.join a b)) (H'.join (f a) (f b))

def spec_map {H' : HA.{0}} (φ : LatHom (H := H) H') (P : Spec H') : Spec H :=
  ⟨fun a => P.val (φ.f a), ⟨fun a b h hp => P.property.up _ _ (φ.f_mono a b h) hp,
    fun a b ha hb => P.property.up _ _ (φ.f_meet a b) (P.property.meet _ _ ha hb),
    P.property.up _ _ φ.f_top P.property.top,
    fun hb => P.property.nobot (P.property.up _ _ φ.f_bot hb),
    fun a b h => P.property.prime _ _ (P.property.up _ _ (φ.f_join a b) h)⟩⟩

theorem spec_map_cont {H' : HA.{0}} (φ : LatHom (H := H) H') (a : H.car) (P : Spec H') :
    rep H a (spec_map φ P) ↔ rep H' (φ.f a) P := Iff.rfl

end StoneD

end Found

#print axioms Found.StoneD.compact
#print axioms Found.StoneD.separated
#print axioms Found.StoneD.jU_sound
#print axioms Found.StoneD.jU_complete
#print axioms Found.StoneD.clopen_rep
#print axioms Found.StoneD.pt_inj
#print axioms Found.StoneD.pt_surj
#print axioms Found.StoneD.spec_map
#print axioms Found.StoneD.spec_map_cont
#print axioms Found.StoneD.mL_mem
#print axioms Found.StoneD.mL_mem'
#print axioms Found.StoneD.pick
#print axioms Found.StoneD.v_mL
