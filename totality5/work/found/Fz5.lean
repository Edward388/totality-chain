/-
  T89 (Friedman), part 10. found/Fz5 — in every model of ZF∖Ext the
  structure (D, ∈⋆) is a model of ZF(B0): extensionality, pairing, union,
  power set (from weak power set), infinity (from the successor form),
  replacement (collection + separation, for the ⋆-translated formula) and
  foundation (∈-induction, classically).

  Lean 4 core only, hand-written proofs, no axioms (classical logic only as
  the parameter K).
-/
import found.Fz4

namespace Found

namespace FZ

open FO FOCT NBGc DN

variable (M : EM)

theorem eqF_sim {v : Nat → M.D} {i j : Nat} : Sat (Rs M) (EqF i j) v ↔ Sim M (v i) (v j) :=
  ⟨fun h => memS_ext M (fun z => ⟨(h z).1, (h z).2⟩),
   fun h _ => ⟨fun hz => memS_r M h hz, fun hz => memS_r M (sim_symm M h) hz⟩⟩

theorem pair_s (a b : M.D) : ∃ c, ∀ u, MemS M u c ↔ Sim M u a ∨ Sim M u b :=
  match pairE M a b with
  | ⟨c0, ha, hb⟩ =>
  match sepE M (P := fun v => Sim M (v 0) (v 1) ∨ Sim M (v 0) (v 2)) (def_or M (def_sim M 0 1) (def_sim M 0 2))
      (fun n => match n with | 0 => a | _ => b) c0 with
  | ⟨c, hc⟩ => ⟨c, fun _ => ⟨fun ⟨w, hw, s⟩ => ((hc w).1 hw).2.elim (fun e => .inl (sim_trans M s e))
        (fun e => .inr (sim_trans M s e)),
      fun h => h.elim (fun e => ⟨a, (hc a).2 ⟨ha, .inl (sim_refl M a)⟩, e⟩)
        (fun e => ⟨b, (hc b).2 ⟨hb, .inr (sim_refl M b)⟩, e⟩)⟩⟩

theorem union_s (a : M.D) : ∃ c, ∀ u, MemS M u c ↔ ∃ y, MemS M y a ∧ MemS M u y :=
  match unionE M a with
  | ⟨U, hU⟩ =>
  match sepE M (P := fun v => ∃ y, In M y (v 1) ∧ In M (v 0) y)
      (def_congr M (fun _ => Iff.rfl) (def_ex M (def_and M (def_mem M 0 2) (def_mem M 1 0)))) (fun _ => a) U with
  | ⟨c, hc⟩ => ⟨c, fun _ => ⟨fun ⟨w, hw, s⟩ => match ((hc w).1 hw).2 with
        | ⟨y, hy, hwy⟩ => ⟨y, memS_of_mem M hy, w, hwy, s⟩,
      fun ⟨_, hya, huy⟩ => match hya with
        | ⟨y0, hy0, ey⟩ => match memS_r M ey huy with
          | ⟨w, hw, s⟩ => ⟨w, (hc w).2 ⟨hU y0 hy0 w hw, y0, hy0, hw⟩, s⟩⟩⟩

theorem power_s (a : M.D) : ∃ c, ∀ u, MemS M u c ↔ ∀ z, MemS M z u → MemS M z a :=
  match wpowE M a with
  | ⟨b, hb⟩ =>
  match sepE M (P := fun v => ∀ z, MemS M z (v 0) → MemS M z (v 1))
      (def_congr M (fun _ => Iff.rfl) (def_all M (def_imp M (def_memS M 0 1) (def_memS M 0 2)))) (fun _ => a) b with
  | ⟨c, hc⟩ => ⟨c, fun u => ⟨fun ⟨y, hy, s⟩ z hz => ((hc y).1 hy).2 z (memS_r M s hz),
      fun hsub =>
        match sepE M (P := fun v => MemS M (v 0) (v 1)) (def_memS M 0 1) (fun _ => u) a with
        | ⟨x, hx⟩ => match hb x with
          | ⟨y, hyb, hy⟩ =>
            have ysub : ∀ z, MemS M z y → MemS M z a := fun _ ⟨w, hw, s⟩ =>
              ⟨w, ((hy w).1 hw).1, s⟩
            have e : Sim M u y := memS_ext M (fun z => ⟨fun hz => match hsub z hz with
                | ⟨w, hw, s⟩ => ⟨w, (hy w).2 ⟨hw, (hx w).2 ⟨hw, memS_l M s hz⟩⟩, s⟩,
              fun ⟨w, hw, s⟩ => memS_l M (sim_symm M s) ((hx w).1 ((hy w).1 hw).2).2⟩)
            ⟨y, (hc y).2 ⟨hyb, ysub⟩, e⟩⟩⟩

theorem inf_s : ∃ w, (∃ e, MemS M e w ∧ ∀ s, MemS M s e → False) ∧
    ∀ x, MemS M x w → ∃ y, MemS M y w ∧ ∀ s, MemS M s y ↔ MemS M s x ∨ Sim M s x :=
  match infE M with
  | ⟨w, ⟨e, he, hne⟩, hs⟩ => ⟨w, ⟨e, memS_of_mem M he, fun _ ⟨t, ht, _⟩ => hne t ht⟩, fun _ ⟨x0, hx0, ex⟩ =>
    match hs x0 hx0 with
    | ⟨y, hy, hxy, hsub, hback⟩ => ⟨y, memS_of_mem M hy, fun _ =>
      ⟨fun ⟨t, ht, st⟩ => (hback t ht).elim (fun htx => .inl (memS_r M (sim_symm M ex) ⟨t, htx, st⟩))
          (fun c => .inr (sim_trans M st (sim_trans M (sim_of_co M c) (sim_symm M ex)))),
       fun h => h.elim (fun hs' => match memS_r M ex hs' with
          | ⟨t, ht, st⟩ => ⟨t, hsub t ht, st⟩)
         (fun e' => ⟨x0, hxy, sim_trans M e' ex⟩)⟩⟩⟩

/-! ## the schemes -/

theorem defθ (K : CP.Classical') {θ : Fm} (hl : L0 θ) (σ : Nat → Nat) :
    Def M (fun u => Sat (Rs M) θ (fun n => u (σ n))) :=
  ⟨ren σ (star K θ), l0_ren σ _ (l0_star K θ), fun u => (sat_ren M.R _ σ u).trans (star_sat M K θ hl _)⟩

def sw : Nat → Nat
  | 0 => 1
  | 1 => 0
  | n + 2 => n + 2

def σq : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => n + 3

theorem repl_s (K : CP.Classical') {θ : Fm} (hl : L0 θ) (pF : Nat → M.D) (x : M.D)
    (pre : ∀ w, MemS M w x → ∀ z z', Sat (Rs M) θ (ext (ext pF z) w) → Sat (Rs M) θ (ext (ext pF z') w) → Sim M z z') :
    ∃ y, ∀ z, MemS M z y ↔ ∃ w, MemS M w x ∧ Sat (Rs M) θ (ext (ext pF z) w) := by
  have pc : ∀ w z, Sat (Rs M) θ (fun n => ext (ext pF w) z (sw n)) ↔ Sat (Rs M) θ (ext (ext pF z) w) := fun _ _ =>
    sat_ext (Rs M) θ (fun n => match n with
      | 0 => rfl
      | 1 => rfl
      | _ + 2 => rfl)
  match collE M (defθ M K hl sw) pF x with
  | ⟨b, hb⟩ =>
  have hQ : Def M (fun u => ∃ w, In M w (u 1) ∧ Sat (Rs M) θ (fun n => ext u w (σq n))) :=
    def_congr M (fun _ => Iff.rfl) (def_ex M (def_and M (def_mem M 0 2) (defθ M K hl σq)))
  have qc : ∀ z w, Sat (Rs M) θ (fun n => ext (ext (ext pF x) z) w (σq n)) ↔ Sat (Rs M) θ (ext (ext pF z) w) :=
    fun _ _ => sat_ext (Rs M) θ (fun n => match n with
      | 0 => rfl
      | 1 => rfl
      | _ + 2 => rfl)
  match sepE M hQ (ext pF x) b with
  | ⟨y, hy⟩ =>
  refine ⟨y, fun z => ⟨fun ⟨z0, hz0, s⟩ => ?_, fun ⟨w, hw, ht⟩ => ?_⟩⟩
  · match ((hy z0).1 hz0).2 with
    | ⟨w, hwx, ht⟩ =>
      exact ⟨w, memS_of_mem M hwx, sat_sim M θ hl (v := ext (ext pF z0) w) (fun n => match n with
        | 0 => sim_refl M w
        | 1 => sim_symm M s
        | _ + 2 => sim_refl M _) ((qc z0 w).1 ht)⟩
  · match hw with
    | ⟨w0, hw0, ew⟩ =>
      have ht0 : Sat (Rs M) θ (ext (ext pF z) w0) := sat_sim M θ hl (v := ext (ext pF z) w) (fun n => match n with
        | 0 => ew
        | _ + 1 => sim_refl M _) ht
      match hb w0 hw0 ⟨z, (pc w0 z).2 ht0⟩ with
      | ⟨z1, hz1, ht1⟩ =>
        have ht1' := (pc w0 z1).1 ht1
        exact ⟨z1, (hy z1).2 ⟨hz1, w0, hw0, (qc z1 w0).2 ht1'⟩, pre w0 (memS_of_mem M hw0) z z1 ht0 ht1'⟩

def σid (n : Nat) : Nat := n

theorem σid_eq (v : Nat → M.D) (n : Nat) : v (σid n) = v n := rfl

theorem found_s (K : CP.Classical') {θ : Fm} (hl : L0 θ) (pF : Nat → M.D) (hx : ∃ x, Sat (Rs M) θ (ext pF x)) :
    ∃ x, Sat (Rs M) θ (ext pF x) ∧ ∀ y, MemS M y x → ¬ Sat (Rs M) θ (ext pF y) := by
  refine (K.lem (∃ x, Sat (Rs M) θ (ext pF x) ∧ ∀ y, MemS M y x → ¬ Sat (Rs M) θ (ext pF y))).elim (fun h => h)
    (fun hno => ?_)
  have hP : Def M (fun u => ¬ Sat (Rs M) θ (fun n => u (σid n))) := def_not M (defθ M K hl σid)
  have all : ∀ x, ¬ Sat (Rs M) θ (fun n => ext pF x (σid n)) := indE M hP pF (fun x ih ht =>
    hno ⟨x, (sat_ext (Rs M) θ (fun _ => rfl)).1 ht, fun y ⟨y0, hy0, ey⟩ hty =>
      ih y0 hy0 ((sat_ext (Rs M) θ (fun _ => rfl)).1
        (sat_sim M θ hl (v := ext pF y) (fun n => match n with
          | 0 => ey
          | _ + 1 => sim_refl M _) hty))⟩)
  match hx with
  | ⟨x, h⟩ => exact ((all x) ((sat_ext (Rs M) θ (fun _ => rfl)).1 h)).elim

end FZ

end Found

#print axioms Found.FZ.eqF_sim
#print axioms Found.FZ.pair_s
#print axioms Found.FZ.union_s
#print axioms Found.FZ.power_s
#print axioms Found.FZ.inf_s
#print axioms Found.FZ.defθ
#print axioms Found.FZ.repl_s
#print axioms Found.FZ.found_s
#print axioms Found.FZ.σid_eq
