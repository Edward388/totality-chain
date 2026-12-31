/-
  T167, Ackermann set theory, part 3. found/AckD — the class structure over
  an arbitrary model D of ZF:
  * classes are the elements of D, membership is D's, sets are the members
    of a set Y of D (later a reflecting level V_α);
  * on L0 formulas it is D; relativised to the sets it is truth relativised
    to Y;
  * formulas of the class language translate into L0 formulas with Y as an
    extra variable; hence class comprehension (separation in D);
  * extensionality, heredity (Y a level), comprehension and class
    foundation hold.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.IZ10
import found.Ack2

namespace Found

namespace AKD

open FO FOCT NBGc RF IZ AK

variable (M : IZ.ZM)

/-- the class structure: 0 = membership, 1 = membership in Y -/
def RAD (Y : M.D) : Nat → List M.D → Prop
  | 0, [] => False
  | 0, [_] => False
  | 0, [a, b] => In M a b
  | 0, _ :: _ :: _ :: _ => False
  | 1, [] => False
  | 1, [a] => In M a Y
  | 1, _ :: _ :: _ => False
  | _ + 2, _ => False

variable (Y : M.D)

theorem satD_L0 : (φ : Fm) → L0 φ → ∀ v, (Sat (RAD M Y) φ v ↔ Sat M.R φ v)
  | .atom _ _, hl, v => match hl with
    | ⟨e0, a, b, e⟩ => by subst e0; subst e; exact Iff.rfl
  | .bot, _, _ => Iff.rfl
  | .conj a b, hl, v => ⟨fun s => ⟨(satD_L0 a hl.1 v).1 s.1, (satD_L0 b hl.2 v).1 s.2⟩,
      fun s => ⟨(satD_L0 a hl.1 v).2 s.1, (satD_L0 b hl.2 v).2 s.2⟩⟩
  | .disj a b, hl, v => ⟨fun s => s.elim (fun x => Or.inl ((satD_L0 a hl.1 v).1 x)) (fun y => Or.inr ((satD_L0 b hl.2 v).1 y)),
      fun s => s.elim (fun x => Or.inl ((satD_L0 a hl.1 v).2 x)) (fun y => Or.inr ((satD_L0 b hl.2 v).2 y))⟩
  | .imp a b, hl, v => ⟨fun s x => (satD_L0 b hl.2 v).1 (s ((satD_L0 a hl.1 v).2 x)),
      fun s x => (satD_L0 b hl.2 v).2 (s ((satD_L0 a hl.1 v).1 x))⟩
  | .all a, hl, v => ⟨fun s d => (satD_L0 a hl (ext v d)).1 (s d), fun s d => (satD_L0 a hl (ext v d)).2 (s d)⟩
  | .ex a, hl, v => ⟨fun ⟨d, s⟩ => ⟨d, (satD_L0 a hl (ext v d)).1 s⟩, fun ⟨d, s⟩ => ⟨d, (satD_L0 a hl (ext v d)).2 s⟩⟩

theorem satD_rel : (φ : Fm) → L0 φ → ∀ v, (Sat (RAD M Y) (relE φ) v ↔ SatG M.R (fun x => In M x Y) φ v)
  | .atom _ _, hl, v => match hl with
    | ⟨e0, a, b, e⟩ => by subst e0; subst e; exact Iff.rfl
  | .bot, _, _ => Iff.rfl
  | .conj a b, hl, v => ⟨fun s => ⟨(satD_rel a hl.1 v).1 s.1, (satD_rel b hl.2 v).1 s.2⟩,
      fun s => ⟨(satD_rel a hl.1 v).2 s.1, (satD_rel b hl.2 v).2 s.2⟩⟩
  | .disj a b, hl, v => ⟨fun s => s.elim (fun x => Or.inl ((satD_rel a hl.1 v).1 x)) (fun y => Or.inr ((satD_rel b hl.2 v).1 y)),
      fun s => s.elim (fun x => Or.inl ((satD_rel a hl.1 v).2 x)) (fun y => Or.inr ((satD_rel b hl.2 v).2 y))⟩
  | .imp a b, hl, v => ⟨fun s x => (satD_rel b hl.2 v).1 (s ((satD_rel a hl.1 v).2 x)),
      fun s x => (satD_rel b hl.2 v).2 (s ((satD_rel a hl.1 v).1 x))⟩
  | .all a, hl, v => ⟨fun s d hd => (satD_rel a hl (ext v d)).1 (s d hd), fun s d hd => (satD_rel a hl (ext v d)).2 (s d hd)⟩
  | .ex a, hl, v => ⟨fun ⟨d, hd, s⟩ => ⟨d, hd, (satD_rel a hl (ext v d)).1 s⟩,
      fun ⟨d, hd, s⟩ => ⟨d, hd, (satD_rel a hl (ext v d)).2 s⟩⟩

/-! ## translating the class language into L0 (Y as variable p) -/

def trA : Fm → Nat → Fm
  | .atom 0 [], _ => .bot
  | .atom 0 [_], _ => .bot
  | .atom 0 [a, b], _ => m a b
  | .atom 0 (_ :: _ :: _ :: _), _ => .bot
  | .atom 1 [], _ => .bot
  | .atom 1 [i], p => m i p
  | .atom 1 (_ :: _ :: _), _ => .bot
  | .atom (_ + 2) _, _ => .bot
  | .bot, _ => .bot
  | .conj a b, p => .conj (trA a p) (trA b p)
  | .disj a b, p => .disj (trA a p) (trA b p)
  | .imp a b, p => .imp (trA a p) (trA b p)
  | .all a, p => .all (trA a (p + 1))
  | .ex a, p => .ex (trA a (p + 1))

theorem l0_trA : (ψ : Fm) → (p : Nat) → L0 (trA ψ p)
  | .atom 0 [], _ => trivial
  | .atom 0 [_], _ => trivial
  | .atom 0 [a, b], _ => l0_m a b
  | .atom 0 (_ :: _ :: _ :: _), _ => trivial
  | .atom 1 [], _ => trivial
  | .atom 1 [i], p => l0_m i p
  | .atom 1 (_ :: _ :: _), _ => trivial
  | .atom (_ + 2) _, _ => trivial
  | .bot, _ => trivial
  | .conj a b, p => ⟨l0_trA a p, l0_trA b p⟩
  | .disj a b, p => ⟨l0_trA a p, l0_trA b p⟩
  | .imp a b, p => ⟨l0_trA a p, l0_trA b p⟩
  | .all a, p => l0_trA a (p + 1)
  | .ex a, p => l0_trA a (p + 1)

theorem sat_trA : (ψ : Fm) → (p : Nat) → ∀ v : Nat → M.D, v p = Y → (Sat (RAD M Y) ψ v ↔ Sat M.R (trA ψ p) v)
  | .atom 0 [], _, _, _ => Iff.rfl
  | .atom 0 [_], _, _, _ => Iff.rfl
  | .atom 0 [_, _], _, _, _ => Iff.rfl
  | .atom 0 (_ :: _ :: _ :: _), _, _, _ => Iff.rfl
  | .atom 1 [], _, _, _ => Iff.rfl
  | .atom 1 [i], p, v, hp => by
    show In M (v i) Y ↔ In M (v i) (v p)
    rw [hp]
  | .atom 1 (_ :: _ :: _), _, _, _ => Iff.rfl
  | .atom (_ + 2) _, _, _, _ => Iff.rfl
  | .bot, _, _, _ => Iff.rfl
  | .conj a b, p, v, hp => ⟨fun s => ⟨(sat_trA a p v hp).1 s.1, (sat_trA b p v hp).1 s.2⟩,
      fun s => ⟨(sat_trA a p v hp).2 s.1, (sat_trA b p v hp).2 s.2⟩⟩
  | .disj a b, p, v, hp => ⟨fun s => s.elim (fun x => Or.inl ((sat_trA a p v hp).1 x)) (fun y => Or.inr ((sat_trA b p v hp).1 y)),
      fun s => s.elim (fun x => Or.inl ((sat_trA a p v hp).2 x)) (fun y => Or.inr ((sat_trA b p v hp).2 y))⟩
  | .imp a b, p, v, hp => ⟨fun s x => (sat_trA b p v hp).1 (s ((sat_trA a p v hp).2 x)),
      fun s x => (sat_trA b p v hp).2 (s ((sat_trA a p v hp).1 x))⟩
  | .all a, p, v, hp => ⟨fun s d => (sat_trA a (p + 1) (ext v d) hp).1 (s d),
      fun s d => (sat_trA a (p + 1) (ext v d) hp).2 (s d)⟩
  | .ex a, p, v, hp => ⟨fun ⟨d, s⟩ => ⟨d, (sat_trA a (p + 1) (ext v d) hp).1 s⟩,
      fun ⟨d, s⟩ => ⟨d, (sat_trA a (p + 1) (ext v d) hp).2 s⟩⟩

/-! ## the axioms other than the schema -/

theorem ext_AD (v : Nat → M.D) : Sat (RAD M Y) extAx v := fun X Y' h Z hm =>
  IZ.extD M X Y' Z (fun u => ⟨(h u).1, (h u).2⟩) hm

theorem her1_AD (K : CP.Classical') {α : M.D} (hα : Ord M α) (hY : Vl M α Y) (v : Nat → M.D) :
    Sat (RAD M Y) her1 v := fun x y hy hxy => vl_trans M K hα hY y x hy hxy

theorem her2_AD (K : CP.Classical') {α : M.D} (hY : Vl M α Y) (v : Nat → M.D) : Sat (RAD M Y) her2 v :=
  fun _ _ hy hsub => vl_sub M K hY hy hsub

theorem comp_AD (ψ : Fm) (v : Nat → M.D) : Sat (RAD M Y) (compA ψ) v :=
  let p := bound ψ + 1
  let v' := upd M v (bound ψ) Y
  have hp : ∀ x, ext v' x p = Y := fun _ => upd_eq M v (bound ψ) Y
  have agree : ∀ x, Sat (RAD M Y) ψ (ext v x) ↔ Sat (RAD M Y) ψ (ext v' x) := fun x =>
    have h : ∀ n, n < bound ψ → ext v x n = ext v' x n := fun n hn => match n with
      | 0 => rfl
      | _ + 1 => (upd_ne M v Y (Nat.ne_of_lt (Nat.lt_of_succ_lt hn))).symm
    ⟨sat_agreeU _ ψ _ (fv_bound ψ) h, sat_agreeU _ ψ _ (fv_bound ψ) (fun n hn => (h n hn).symm)⟩
  match IZ.sep M (P := fun u => Sat M.R (trA ψ p) u) ⟨trA ψ p, l0_trA ψ p, fun _ => Iff.rfl⟩ v' Y with
  | ⟨Yc, hYc⟩ => ⟨Yc, fun x =>
    have e : Sat (RAD M Y) (ren σc ψ) (ext (ext v Yc) x) ↔ Sat (RAD M Y) ψ (ext v x) :=
      (sat_ren _ ψ σc _).trans (sat_ext _ ψ (fun n => match n with
        | 0 => rfl
        | _ + 1 => rfl))
    have e2 : Sat (RAD M Y) ψ (ext v x) ↔ Sat M.R (trA ψ p) (ext v' x) :=
      (agree x).trans (sat_trA M Y ψ p (ext v' x) (hp x))
    ⟨fun hm => match (hYc x).1 hm with
      | ⟨h1, h2⟩ => ⟨h1, e.2 (e2.2 h2)⟩,
     fun ⟨h1, h2⟩ => (hYc x).2 ⟨h1, e2.1 (e.1 h2)⟩⟩⟩

theorem found_AD (v : Nat → M.D) : Sat (RAD M Y) cfoundAx v := fun X ⟨x0, hx0, hm0⟩ =>
  let par : Nat → M.D := fun n => match n with
    | 0 => Y
    | _ + 1 => X
  match IZ.found M (P := fun u => In M (u 0) (u 1) ∧ In M (u 0) (u 2))
      (def_and M (def_mem M 0 1) (def_mem M 0 2)) par ⟨x0, hx0, hm0⟩ with
  | ⟨x, ⟨h1, h2⟩, hmin⟩ => ⟨x, h1, h2, fun y hy hyx hyX => hmin y hyx ⟨hy, hyX⟩⟩

/-! ## Ackermann's schema in a reflecting level -/

theorem ack_AD (hEY : ∃ e, In M e Y) (htr : ∀ x y, In M y Y → In M x y → In M x Y) {ψ : Fm} {k : Nat}
    (hl : L0 ψ) (hf : FV (k + 1) ψ)
    (r1 : ∀ v : Nat → M.D, (∀ n, In M (v n) Y) → (SatG M.R (fun x => In M x Y) (thetaA ψ) v ↔ Sat M.R (thetaA ψ) v))
    (r2 : ∀ v : Nat → M.D, (∀ n, In M (v n) Y) → (SatG M.R (fun x => In M x Y) (ren σc ψ) v ↔ Sat M.R (ren σc ψ) v))
    (v : Nat → M.D) : Sat (RAD M Y) (ackAx ψ k) v :=
  match hEY with
  | ⟨e0, he0⟩ => guard_intro (RAD M Y) k _ v (fun hg hall => by
    let v' : Nat → M.D := mixk M k v (fun _ => e0)
    have hv' : ∀ n, In M (v' n) Y := fun n => (Nat.lt_or_ge n k).elim
      (fun h => by show In M (mixk M k v (fun _ => e0) n) Y; rw [mixk_lt M k v _ h]; exact hg n h)
      (fun h => by show In M (mixk M k v (fun _ => e0) n) Y; rw [mixk_ge M k v _ h]; exact he0)
    have hag : ∀ n, n < k → v n = v' n := fun n hn => (mixk_lt M k v (fun _ => e0) hn).symm
    have psi_iff : ∀ x, Sat (RAD M Y) ψ (ext v x) ↔ Sat M.R ψ (ext v' x) := fun x =>
      (satD_L0 M Y ψ hl _).trans
        ⟨sat_agreeU M.R ψ (k + 1) hf (ext_agreeU hag x),
         sat_agreeU M.R ψ (k + 1) hf (ext_agreeU (fun n hn => (hag n hn).symm) x)⟩
    have ren_iff : ∀ {D : Type} (R : Nat → List D → Prop) (w : Nat → D) (y x : D),
        Sat R (ren σc ψ) (ext (ext w y) x) ↔ Sat R ψ (ext w x) := fun R w y x =>
      (sat_ren R ψ σc _).trans (sat_ext R ψ (fun n => match n with
        | 0 => rfl
        | _ + 1 => rfl))
    have inY : ∀ x, Sat M.R ψ (ext v' x) → In M x Y := fun x h => hall x ((psi_iff x).2 h)
    match IZ.sep M (P := fun u => Sat M.R ψ u) ⟨ψ, hl, fun _ => Iff.rfl⟩ v' Y with
    | ⟨y0, hy0⟩ =>
      have thV : Sat M.R (thetaA ψ) v' := ⟨y0, fun x =>
        ⟨fun hm => (ren_iff M.R v' _ x).2 ((hy0 x).1 hm).2,
         fun h => (hy0 x).2 ⟨inY x ((ren_iff M.R v' _ x).1 h), (ren_iff M.R v' _ x).1 h⟩⟩⟩
      match (r1 v' hv').2 thV with
      | ⟨y, hy, hyx⟩ =>
        have key : ∀ x, In M x Y → (In M x y ↔ Sat M.R ψ (ext v' x)) := fun x hx =>
          have rr : SatG M.R (fun x => In M x Y) (ren σc ψ) (ext (ext v' y) x) ↔ Sat M.R ψ (ext v' x) :=
            (r2 _ (CG_ext (fun x => In M x Y) (CG_ext (fun x => In M x Y) hv' hy) hx)).trans (ren_iff M.R v' y x)
          ⟨fun hm => rr.1 ((hyx x hx).1 hm), fun h => (hyx x hx).2 (rr.2 h)⟩
        exact ⟨y, hy, fun x =>
          ⟨fun hm => (ren_iff (RAD M Y) v y x).2 ((psi_iff x).2 ((key x (htr x y hy hm)).1 hm)),
           fun h =>
            have h' := (ren_iff (RAD M Y) v y x).1 h
            (key x (hall x h')).2 ((psi_iff x).1 h')⟩⟩)

/-- Ackermann's set theory A* is conservative over ZF -/
theorem ack_zf (K : CP.Classical') {φ : Fm} (hl : L0 φ) (hf : FV 0 φ) (h : PC Ack [] (relE φ)) :
    PC (ZF B0) [] φ :=
  completenessT (ZF B0) K (fun D R v hM _ =>
    let M : IZ.ZM := ⟨D, R, hM, v 0⟩
    match h with
    | ⟨Δ, cΔ, d⟩ => match AK.extract Δ cΔ with
      | ⟨L, hL, hΔ⟩ =>
        match reflection_D M K (φ :: rlist L) (fun ψ m => by
            cases m with
            | head => exact hl
            | tail _ m' => exact rlist_l0 L hL ψ m') with
        | ⟨α, Y, hαo, hY, hEY, hR⟩ =>
          have htr : ∀ x y, In M y Y → In M x y → In M x Y := fun x y hy hxy => vl_trans M K hαo hY y x hy hxy
          have hb : ∀ b, AckIn L b → ∀ w, Sat (RAD M Y) b w := fun b hb w => match hb with
            | .inl e => by rw [e]; exact ext_AD M Y w
            | .inr (.inl e) => by rw [e]; exact her1_AD M Y K hαo hY w
            | .inr (.inr (.inl e)) => by rw [e]; exact her2_AD M Y K hY w
            | .inr (.inr (.inr (.inl ⟨ψ, e⟩))) => by rw [e]; exact comp_AD M Y ψ w
            | .inr (.inr (.inr (.inr (.inl e)))) => by rw [e]; exact found_AD M Y w
            | .inr (.inr (.inr (.inr (.inr ⟨ψ, k, m, h1, h2, e⟩)))) => by
              rw [e]
              exact ack_AD M Y hEY htr h1 h2 (hR _ (.tail _ (rlist_mem m).1)) (hR _ (.tail _ (rlist_mem m).2)) w
          have hmod : ∀ δ, δ ∈ Δ → ∀ w, Sat (RAD M Y) δ w := fun δ m w => match hΔ δ m with
            | ⟨j, a, ha, e⟩ => by
              rw [e]
              exact clo_sat _ (fun w' => match ha with
                | .inl ⟨b, eb⟩ => by rw [eb]; exact K.lem (Sat (RAD M Y) b w')
                | .inr ⟨b, σ, hbb, eb⟩ => by rw [eb]; exact (sat_ren _ b σ w').2 (hb b hbb _)) j w
          match hEY with
          | ⟨e0, he0⟩ =>
            let w0 : Nat → D := fun _ => e0
            have s : Sat (RAD M Y) (relE φ) w0 := sound (RAD M Y) d w0 (fun γ m =>
              (mem_app_inv' Δ [] m).elim (fun mΔ => hmod γ mΔ w0) (fun m' => nomatch m'))
            have s2 : Sat R φ w0 := (hR φ (.head _) w0 (fun _ => he0)).1 ((satD_rel M Y φ hl w0).1 s)
            sat_agreeU R φ 0 hf (fun n hn => absurd hn (Nat.not_lt_zero n)) s2)

end AKD

end Found

#print axioms Found.AKD.satD_L0
#print axioms Found.AKD.satD_rel
#print axioms Found.AKD.sat_trA
#print axioms Found.AKD.ext_AD
#print axioms Found.AKD.her1_AD
#print axioms Found.AKD.her2_AD
#print axioms Found.AKD.comp_AD
#print axioms Found.AKD.found_AD
#print axioms Found.AKD.ack_AD
#print axioms Found.AKD.ack_zf
#print axioms Found.AKD.l0_trA
