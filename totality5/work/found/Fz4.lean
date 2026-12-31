/-
  T89 (Friedman), part 9. found/Fz4 — Friedman's translation φ ↦ φ⋆:
  * uniform definability (one L0 formula for all models of ZF∖Ext) for
    coextension, the codes, bisimulation sets, ∼ and ∈⋆;
  * φ⋆ replaces every atom x ∈ y by the uniform formula of x ∈⋆ y;
  * in every model, φ⋆ holds exactly when φ holds in the structure (D, ∈⋆),
    and truth in (D, ∈⋆) respects ∼.

  Lean 4 core only, hand-written proofs, no axioms (the choice of the uniform
  formula uses the classical point K).
-/
import found.Fz3

namespace Found

namespace FZ

open FO FOCT NBGc DN

/-- uniformly definable predicates -/
def UDef (P : (M : EM) → (Nat → M.D) → Prop) : Prop := ∃ φ, L0 φ ∧ ∀ (M : EM) v, Sat M.R φ v ↔ P M v

theorem udef_mem (i j : Nat) : UDef (fun M v => In M (v i) (v j)) := ⟨m i j, l0_m i j, fun _ _ => Iff.rfl⟩

theorem udef_congr {P Q : (M : EM) → (Nat → M.D) → Prop} (h : ∀ M v, P M v ↔ Q M v) (hP : UDef P) : UDef Q :=
  match hP with
  | ⟨φ, hl, e⟩ => ⟨φ, hl, fun M v => (e M v).trans (h M v)⟩

theorem udef_and {P Q : (M : EM) → (Nat → M.D) → Prop} (hP : UDef P) (hQ : UDef Q) : UDef (fun M v => P M v ∧ Q M v) :=
  match hP, hQ with
  | ⟨φ, l1, e1⟩, ⟨ψ, l2, e2⟩ => ⟨.conj φ ψ, ⟨l1, l2⟩, fun M v =>
    ⟨fun ⟨a, b⟩ => ⟨(e1 M v).1 a, (e2 M v).1 b⟩, fun ⟨a, b⟩ => ⟨(e1 M v).2 a, (e2 M v).2 b⟩⟩⟩

theorem udef_or {P Q : (M : EM) → (Nat → M.D) → Prop} (hP : UDef P) (hQ : UDef Q) : UDef (fun M v => P M v ∨ Q M v) :=
  match hP, hQ with
  | ⟨φ, l1, e1⟩, ⟨ψ, l2, e2⟩ => ⟨.disj φ ψ, ⟨l1, l2⟩, fun M v =>
    ⟨fun h => h.elim (fun a => .inl ((e1 M v).1 a)) (fun b => .inr ((e2 M v).1 b)),
     fun h => h.elim (fun a => .inl ((e1 M v).2 a)) (fun b => .inr ((e2 M v).2 b))⟩⟩

theorem udef_imp {P Q : (M : EM) → (Nat → M.D) → Prop} (hP : UDef P) (hQ : UDef Q) : UDef (fun M v => P M v → Q M v) :=
  match hP, hQ with
  | ⟨φ, l1, e1⟩, ⟨ψ, l2, e2⟩ => ⟨.imp φ ψ, ⟨l1, l2⟩, fun M v =>
    ⟨fun h a => (e2 M v).1 (h ((e1 M v).2 a)), fun h a => (e2 M v).2 (h ((e1 M v).1 a))⟩⟩

theorem udef_iff {P Q : (M : EM) → (Nat → M.D) → Prop} (hP : UDef P) (hQ : UDef Q) : UDef (fun M v => P M v ↔ Q M v) :=
  udef_congr (fun _ _ => ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun h => ⟨h.1, h.2⟩⟩) (udef_and (udef_imp hP hQ) (udef_imp hQ hP))

theorem udef_all {P : (M : EM) → (Nat → M.D) → Prop} (hP : UDef P) : UDef (fun M v => ∀ d, P M (ext v d)) :=
  match hP with
  | ⟨φ, l, e⟩ => ⟨.all φ, l, fun M v => ⟨fun h d => (e M (ext v d)).1 (h d), fun h d => (e M (ext v d)).2 (h d)⟩⟩

theorem udef_ex {P : (M : EM) → (Nat → M.D) → Prop} (hP : UDef P) : UDef (fun M v => ∃ d, P M (ext v d)) :=
  match hP with
  | ⟨φ, l, e⟩ => ⟨.ex φ, l, fun M v => ⟨fun ⟨d, h⟩ => ⟨d, (e M (ext v d)).1 h⟩, fun ⟨d, h⟩ => ⟨d, (e M (ext v d)).2 h⟩⟩⟩

theorem udef_co (i j : Nat) : UDef (fun M v => Co M (v i) (v j)) :=
  udef_congr (fun _ _ => Iff.rfl) (udef_all (udef_iff (udef_mem 0 (i + 1)) (udef_mem 0 (j + 1))))

theorem udef_sing (i j : Nat) : UDef (fun M v => Sing M (v i) (v j)) :=
  udef_and (udef_congr (fun _ _ => Iff.rfl) (udef_all (udef_imp (udef_mem 0 (i + 1)) (udef_co 0 (j + 1)))))
    (udef_congr (fun _ _ => Iff.rfl) (udef_ex (udef_and (udef_mem 0 (i + 1)) (udef_co 0 (j + 1)))))

theorem udef_dbl (i j k : Nat) : UDef (fun M v => Dbl M (v i) (v j) (v k)) :=
  udef_and (udef_congr (fun _ _ => Iff.rfl) (udef_all (udef_imp (udef_mem 0 (i + 1))
      (udef_or (udef_co 0 (j + 1)) (udef_co 0 (k + 1))))))
    (udef_and (udef_congr (fun _ _ => Iff.rfl) (udef_ex (udef_and (udef_mem 0 (i + 1)) (udef_co 0 (j + 1)))))
      (udef_congr (fun _ _ => Iff.rfl) (udef_ex (udef_and (udef_mem 0 (i + 1)) (udef_co 0 (k + 1))))))

theorem udef_opc (i j k : Nat) : UDef (fun M v => OPc M (v i) (v j) (v k)) :=
  udef_and (udef_congr (fun _ _ => Iff.rfl) (udef_all (udef_imp (udef_mem 0 (i + 1))
      (udef_or (udef_sing 0 (j + 1)) (udef_dbl 0 (j + 1) (k + 1))))))
    (udef_and (udef_congr (fun _ _ => Iff.rfl) (udef_ex (udef_and (udef_mem 0 (i + 1)) (udef_sing 0 (j + 1)))))
      (udef_congr (fun _ _ => Iff.rfl) (udef_ex (udef_and (udef_mem 0 (i + 1)) (udef_dbl 0 (j + 1) (k + 1))))))

theorem udef_rel (i j k : Nat) : UDef (fun M v => RelE M (v i) (v j) (v k)) :=
  udef_congr (fun _ _ => Iff.rfl) (udef_ex (udef_and (udef_mem 0 (i + 1)) (udef_opc 0 (j + 1) (k + 1))))

theorem udef_bis (i : Nat) : UDef (fun M v => Bis M (v i)) :=
  udef_congr (fun _ _ => Iff.rfl) (udef_all (udef_imp (udef_mem 0 (i + 1)) (udef_all (udef_all (udef_imp (udef_opc 2 1 0)
    (udef_and
      (udef_all (udef_imp (udef_mem 0 2) (udef_congr (fun _ _ => Iff.rfl) (udef_ex (udef_and (udef_mem 0 2) (udef_rel (i + 5) 1 0))))))
      (udef_all (udef_imp (udef_mem 0 1) (udef_congr (fun _ _ => Iff.rfl) (udef_ex (udef_and (udef_mem 0 3) (udef_rel (i + 5) 0 1))))))))))))

theorem udef_sim (i j : Nat) : UDef (fun M v => Sim M (v i) (v j)) :=
  udef_congr (fun _ _ => Iff.rfl) (udef_ex (udef_and (udef_bis 0) (udef_rel 0 (i + 1) (j + 1))))

theorem udef_memS : UDef (fun M v => MemS M (v 0) (v 1)) :=
  udef_congr (fun _ _ => Iff.rfl) (udef_ex (udef_and (udef_mem 0 2) (udef_sim 1 0)))

/-! ## the translation -/

/-- the chosen uniform formula for x ∈⋆ y (x = variable 0, y = variable 1) -/
def memSF (K : CP.Classical') : Fm :=
  K.ch (fun φ => L0 φ ∧ ∀ (M : EM) v, Sat M.R φ v ↔ MemS M (v 0) (v 1)) udef_memS

theorem memSF_spec (K : CP.Classical') : L0 (memSF K) ∧ ∀ (M : EM) v, Sat M.R (memSF K) v ↔ MemS M (v 0) (v 1) :=
  K.ch_spec (fun φ => L0 φ ∧ ∀ (M : EM) v, Sat M.R φ v ↔ MemS M (v 0) (v 1)) udef_memS

def hdN : List Nat → Nat
  | [] => 0
  | a :: _ => a

def tlN : List Nat → List Nat
  | [] => []
  | _ :: l => l

def atomσ (l : List Nat) : Nat → Nat
  | 0 => hdN l
  | 1 => hdN (tlN l)
  | _ + 2 => 0

def star (K : CP.Classical') : Fm → Fm
  | .atom _ l => ren (atomσ l) (memSF K)
  | .bot => .bot
  | .conj a b => .conj (star K a) (star K b)
  | .disj a b => .disj (star K a) (star K b)
  | .imp a b => .imp (star K a) (star K b)
  | .all a => .all (star K a)
  | .ex a => .ex (star K a)

theorem l0_star (K : CP.Classical') : (φ : Fm) → L0 (star K φ)
  | .atom _ l => l0_ren (atomσ l) _ (memSF_spec K).1
  | .bot => trivial
  | .conj a b => ⟨l0_star K a, l0_star K b⟩
  | .disj a b => ⟨l0_star K a, l0_star K b⟩
  | .imp a b => ⟨l0_star K a, l0_star K b⟩
  | .all a => l0_star K a
  | .ex a => l0_star K a

variable (M : EM)

def hdD : List M.D → M.D
  | [] => M.d0
  | a :: _ => a

def tlD : List M.D → List M.D
  | [] => []
  | _ :: l => l

/-- the structure (D, ∈⋆) -/
def Rs (_ : Nat) (l : List M.D) : Prop := MemS M (hdD M l) (hdD M (tlD M l))

theorem star_sat (K : CP.Classical') : (φ : Fm) → L0 φ → ∀ v : Nat → M.D, Sat M.R (star K φ) v ↔ Sat (Rs M) φ v
  | .atom _ l, h, v => match h with
    | ⟨_, a, b, e⟩ => by
      subst e
      exact ((sat_ren M.R _ _ v).trans ((memSF_spec K).2 M _))
  | .bot, _, _ => Iff.rfl
  | .conj a b, h, v => ⟨fun ⟨x, y⟩ => ⟨(star_sat K a h.1 v).1 x, (star_sat K b h.2 v).1 y⟩,
      fun ⟨x, y⟩ => ⟨(star_sat K a h.1 v).2 x, (star_sat K b h.2 v).2 y⟩⟩
  | .disj a b, h, v => ⟨fun o => o.elim (fun x => .inl ((star_sat K a h.1 v).1 x)) (fun y => .inr ((star_sat K b h.2 v).1 y)),
      fun o => o.elim (fun x => .inl ((star_sat K a h.1 v).2 x)) (fun y => .inr ((star_sat K b h.2 v).2 y))⟩
  | .imp a b, h, v => ⟨fun f x => (star_sat K b h.2 v).1 (f ((star_sat K a h.1 v).2 x)),
      fun f x => (star_sat K b h.2 v).2 (f ((star_sat K a h.1 v).1 x))⟩
  | .all a, h, v => ⟨fun f d => (star_sat K a h (ext v d)).1 (f d), fun f d => (star_sat K a h (ext v d)).2 (f d)⟩
  | .ex a, h, v => ⟨fun ⟨d, x⟩ => ⟨d, (star_sat K a h (ext v d)).1 x⟩, fun ⟨d, x⟩ => ⟨d, (star_sat K a h (ext v d)).2 x⟩⟩

/-- truth in (D, ∈⋆) respects ∼ -/
theorem sat_sim : (φ : Fm) → L0 φ → ∀ {v w : Nat → M.D}, (∀ n, Sim M (v n) (w n)) → Sat (Rs M) φ v → Sat (Rs M) φ w
  | .atom _ l, h, v, w, e, s => match h with
    | ⟨_, a, b, el⟩ => by
      subst el
      exact memS_r M (e b) (memS_l M (e a) s)
  | .bot, _, _, _, _, s => s
  | .conj a b, h, _, _, e, s => ⟨sat_sim a h.1 e s.1, sat_sim b h.2 e s.2⟩
  | .disj a b, h, _, _, e, s => s.elim (fun x => .inl (sat_sim a h.1 e x)) (fun y => .inr (sat_sim b h.2 e y))
  | .imp a b, h, _, _, e, s => fun x => sat_sim b h.2 e (s (sat_sim a h.1 (fun n => sim_symm M (e n)) x))
  | .all a, h, _, _, e, s => fun d => sat_sim a h (fun n => match n with
      | 0 => sim_refl M d
      | k + 1 => e k) (s d)
  | .ex a, h, _, _, e, s => match s with
    | ⟨d, x⟩ => ⟨d, sat_sim a h (fun n => match n with
      | 0 => sim_refl M d
      | k + 1 => e k) x⟩

end FZ

end Found

#print axioms Found.FZ.udef_memS
#print axioms Found.FZ.memSF_spec
#print axioms Found.FZ.l0_star
#print axioms Found.FZ.star_sat
#print axioms Found.FZ.sat_sim
#print axioms Found.FZ.udef_mem
#print axioms Found.FZ.udef_congr
#print axioms Found.FZ.udef_and
#print axioms Found.FZ.udef_or
#print axioms Found.FZ.udef_imp
#print axioms Found.FZ.udef_iff
#print axioms Found.FZ.udef_all
#print axioms Found.FZ.udef_ex
#print axioms Found.FZ.udef_co
#print axioms Found.FZ.udef_sing
#print axioms Found.FZ.udef_dbl
#print axioms Found.FZ.udef_opc
#print axioms Found.FZ.udef_rel
#print axioms Found.FZ.udef_bis
#print axioms Found.FZ.udef_sim
