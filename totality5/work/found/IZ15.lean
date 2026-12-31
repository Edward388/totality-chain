/-
  T165 (general), part G5a. found/IZ15 — definable interpretations inside a
  model of ZF (shared tool): a structure on the model's sets given by
  definable predicates E₀(x, y), E₁(x) and a definable domain C(x), all
  with parameters. Satisfaction of any formula (atoms 0 and 1) in it,
  with quantifiers bounded to C, is definable (with the parameters taken
  from any offset of the valuation); the structure on the subtype of C
  satisfies the same formulas.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.IZ14
import found.IZ10

namespace Found

namespace IZ

open FO FOCT NBGc

section G

variable {D : Type}

/-- the relation of an interpretation -/
def RI (E0 : D → D → Prop) (E1 : D → Prop) : Nat → List D → Prop
  | 0, [] => False
  | 0, [_] => False
  | 0, [a, b] => E0 a b
  | 0, _ :: _ :: _ :: _ => False
  | 1, [] => False
  | 1, [a] => E1 a
  | 1, _ :: _ :: _ => False
  | _ + 2, _ => False

theorem satG_ext (R : Nat → List D → Prop) (C : D → Prop) : (φ : Fm) → {v w : Nat → D} → (∀ n, v n = w n) →
    (SatG R C φ v ↔ SatG R C φ w)
  | .atom r l, _, _, h => by
    show R r (mapD _ l) ↔ R r (mapD _ l)
    rw [mapD_ext h l]
  | .bot, _, _, _ => Iff.rfl
  | .conj a b, _, _, h => ⟨fun ⟨x, y⟩ => ⟨(satG_ext R C a h).1 x, (satG_ext R C b h).1 y⟩,
      fun ⟨x, y⟩ => ⟨(satG_ext R C a h).2 x, (satG_ext R C b h).2 y⟩⟩
  | .disj a b, _, _, h => ⟨fun x => x.elim (fun x => Or.inl ((satG_ext R C a h).1 x)) (fun y => Or.inr ((satG_ext R C b h).1 y)),
      fun x => x.elim (fun x => Or.inl ((satG_ext R C a h).2 x)) (fun y => Or.inr ((satG_ext R C b h).2 y))⟩
  | .imp a b, _, _, h => ⟨fun f x => (satG_ext R C b h).1 (f ((satG_ext R C a h).2 x)),
      fun f x => (satG_ext R C b h).2 (f ((satG_ext R C a h).1 x))⟩
  | .all a, _, _, h => ⟨fun f d hd => (satG_ext R C a (ext_ext h d)).1 (f d hd),
      fun f d hd => (satG_ext R C a (ext_ext h d)).2 (f d hd)⟩
  | .ex a, _, _, h => ⟨fun ⟨d, hd, x⟩ => ⟨d, hd, (satG_ext R C a (ext_ext h d)).1 x⟩,
      fun ⟨d, hd, x⟩ => ⟨d, hd, (satG_ext R C a (ext_ext h d)).2 x⟩⟩

/-! ## the structure on the subtype -/

def mapV {C : D → Prop} : List {x // C x} → List D
  | [] => []
  | a :: l => a.1 :: mapV l

theorem mapV_mapD {C : D → Prop} (w : Nat → {x // C x}) : (l : List Nat) →
    mapV (mapD w l) = mapD (fun n => (w n).1) l
  | [] => rfl
  | a :: l => by
    show (w a).1 :: mapV (mapD w l) = (w a).1 :: mapD (fun n => (w n).1) l
    rw [mapV_mapD w l]

def Rsub (R : Nat → List D → Prop) (C : D → Prop) : Nat → List {x // C x} → Prop := fun r l => R r (mapV l)

theorem sat_sub (R : Nat → List D → Prop) (C : D → Prop) : (φ : Fm) → (w : Nat → {x // C x}) →
    (Sat (Rsub R C) φ w ↔ SatG R C φ (fun n => (w n).1))
  | .atom r l, w => by
    show R r (mapV (mapD w l)) ↔ R r (mapD _ l)
    rw [mapV_mapD w l]
  | .bot, _ => Iff.rfl
  | .conj a b, w => ⟨fun ⟨x, y⟩ => ⟨(sat_sub R C a w).1 x, (sat_sub R C b w).1 y⟩,
      fun ⟨x, y⟩ => ⟨(sat_sub R C a w).2 x, (sat_sub R C b w).2 y⟩⟩
  | .disj a b, w => ⟨fun x => x.elim (fun x => Or.inl ((sat_sub R C a w).1 x)) (fun y => Or.inr ((sat_sub R C b w).1 y)),
      fun x => x.elim (fun x => Or.inl ((sat_sub R C a w).2 x)) (fun y => Or.inr ((sat_sub R C b w).2 y))⟩
  | .imp a b, w => ⟨fun f x => (sat_sub R C b w).1 (f ((sat_sub R C a w).2 x)),
      fun f x => (sat_sub R C b w).2 (f ((sat_sub R C a w).1 x))⟩
  | .all a, w =>
    have e : ∀ d : {x // C x}, ∀ n, (ext w d n).1 = ext (fun n => (w n).1) d.1 n := fun _ n => match n with
      | 0 => rfl
      | _ + 1 => rfl
    ⟨fun f x hx => (satG_ext R C a (e ⟨x, hx⟩)).1 ((sat_sub R C a (ext w ⟨x, hx⟩)).1 (f ⟨x, hx⟩)),
     fun f d => (sat_sub R C a (ext w d)).2 ((satG_ext R C a (e d)).2 (f d.1 d.2))⟩
  | .ex a, w =>
    have e : ∀ d : {x // C x}, ∀ n, (ext w d n).1 = ext (fun n => (w n).1) d.1 n := fun _ n => match n with
      | 0 => rfl
      | _ + 1 => rfl
    ⟨fun ⟨d, x⟩ => ⟨d.1, d.2, (satG_ext R C a (e d)).1 ((sat_sub R C a (ext w d)).1 x)⟩,
     fun ⟨x, hx, s⟩ => ⟨⟨x, hx⟩, (sat_sub R C a (ext w ⟨x, hx⟩)).2 ((satG_ext R C a (e ⟨x, hx⟩)).2 s)⟩⟩

end G

/-! ## definability -/

variable (M : ZM)

def upS (σ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => σ n + 1

section I

variable (E0 : (Nat → M.D) → M.D → M.D → Prop) (E1 : (Nat → M.D) → M.D → Prop) (C : (Nat → M.D) → M.D → Prop)
  (h0 : ∀ a b k, Def M (fun u => E0 (fun n => u (n + k)) (u a) (u b)))
  (h1 : ∀ a k, Def M (fun u => E1 (fun n => u (n + k)) (u a)))
  (hC : ∀ a k, Def M (fun u => C (fun n => u (n + k)) (u a)))

include h0 h1 hC in
/-- satisfaction in a definable interpretation is definable -/
theorem def_interp : (φ : Fm) → (σ : Nat → Nat) → (k : Nat) →
    Def M (fun u => SatG (RI (E0 (fun n => u (n + k))) (E1 (fun n => u (n + k)))) (C (fun n => u (n + k))) φ
      (fun n => u (σ n)))
  | .atom 0 [], _, _ => def_congr M (fun _ => Iff.rfl) (def_false M)
  | .atom 0 [_], _, _ => def_congr M (fun _ => Iff.rfl) (def_false M)
  | .atom 0 [a, b], σ, k => def_congr M (fun _ => Iff.rfl) (h0 (σ a) (σ b) k)
  | .atom 0 (_ :: _ :: _ :: _), _, _ => def_congr M (fun _ => Iff.rfl) (def_false M)
  | .atom 1 [], _, _ => def_congr M (fun _ => Iff.rfl) (def_false M)
  | .atom 1 [a], σ, k => def_congr M (fun _ => Iff.rfl) (h1 (σ a) k)
  | .atom 1 (_ :: _ :: _), _, _ => def_congr M (fun _ => Iff.rfl) (def_false M)
  | .atom (_ + 2) _, _, _ => def_congr M (fun _ => Iff.rfl) (def_false M)
  | .bot, _, _ => def_congr M (fun _ => Iff.rfl) (def_false M)
  | .conj a b, σ, k => def_and M (def_interp a σ k) (def_interp b σ k)
  | .disj a b, σ, k => def_or M (def_interp a σ k) (def_interp b σ k)
  | .imp a b, σ, k => def_imp M (def_interp a σ k) (def_interp b σ k)
  | .all a, σ, k => def_congr M (P := fun u => ∀ d, C (fun n => u (n + k)) d →
        SatG (RI (E0 (fun n => u (n + k))) (E1 (fun n => u (n + k)))) (C (fun n => u (n + k))) a
          (fun n => ext u d (upS σ n))) (fun u => ⟨fun f d hd => (satG_ext _ _ a (v := fun n => ext u d (upS σ n)) (w := ext (fun n => u (σ n)) d) (fun n => match n with
        | 0 => rfl
        | _ + 1 => rfl)).1 (f d hd),
      fun f d hd => (satG_ext _ _ a (v := fun n => ext u d (upS σ n)) (w := ext (fun n => u (σ n)) d) (fun n => match n with
        | 0 => rfl
        | _ + 1 => rfl)).2 (f d hd)⟩)
      (def_all M (def_imp M (hC 0 (k + 1)) (def_interp a (upS σ) (k + 1))))
  | .ex a, σ, k => def_congr M (P := fun u => ∃ d, C (fun n => u (n + k)) d ∧
        SatG (RI (E0 (fun n => u (n + k))) (E1 (fun n => u (n + k)))) (C (fun n => u (n + k))) a
          (fun n => ext u d (upS σ n))) (fun u => ⟨fun ⟨d, hd, f⟩ => ⟨d, hd, (satG_ext _ _ a (v := fun n => ext u d (upS σ n)) (w := ext (fun n => u (σ n)) d) (fun n => match n with
        | 0 => rfl
        | _ + 1 => rfl)).1 f⟩,
      fun ⟨d, hd, f⟩ => ⟨d, hd, (satG_ext _ _ a (v := fun n => ext u d (upS σ n)) (w := ext (fun n => u (σ n)) d) (fun n => match n with
        | 0 => rfl
        | _ + 1 => rfl)).2 f⟩⟩)
      (def_ex M (def_and M (hC 0 (k + 1)) (def_interp a (upS σ) (k + 1))))

end I

end IZ

end Found

#print axioms Found.IZ.satG_ext
#print axioms Found.IZ.sat_sub
#print axioms Found.IZ.def_interp
#print axioms Found.IZ.mapV_mapD
