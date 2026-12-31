/-
  T89 (Friedman), part 8. found/Fz3 — Friedman's ∼ in a model of ZF without
  extensionality: x ∼ y when some set E of pair codes is a bisimulation
  relating x and y. ∼ is definable, satisfies the extensionality principle
  (sets whose members match up to ∼ are ∼), hence by ∈-induction it is an
  equivalence and contains coextension; x ∈⋆ y (x ∼ some member of y)
  respects ∼ on both sides and is extensional.

  Lean 4 core only, hand-written proofs, no axioms (classical logic only as
  the parameter K).
-/
import found.Fz2

namespace Found

namespace FZ

open FO FOCT NBGc DN

variable (M : EM)

def RelE (E u v : M.D) : Prop := ∃ p, In M p E ∧ OPc M p u v

def Bis (E : M.D) : Prop := ∀ p, In M p E → ∀ u v, OPc M p u v →
  (∀ u', In M u' u → ∃ v', In M v' v ∧ RelE M E u' v') ∧ (∀ v', In M v' v → ∃ u', In M u' u ∧ RelE M E u' v')

def Sim (x y : M.D) : Prop := ∃ E, Bis M E ∧ RelE M E x y

theorem def_rel (i j k : Nat) : Def M (fun v => RelE M (v i) (v j) (v k)) :=
  def_congr M (fun _ => Iff.rfl) (def_ex M (def_and M (def_mem M 0 (i + 1)) (def_opc M 0 (j + 1) (k + 1))))

theorem def_bis (i : Nat) : Def M (fun v => Bis M (v i)) :=
  def_congr M (fun _ => Iff.rfl) (def_all M (def_imp M (def_mem M 0 (i + 1)) (def_all M (def_all M (def_imp M (def_opc M 2 1 0)
    (def_and M
      (def_all M (def_imp M (def_mem M 0 2) (def_congr M (fun _ => Iff.rfl) (def_ex M (def_and M (def_mem M 0 2) (def_rel M (i + 5) 1 0))))))
      (def_all M (def_imp M (def_mem M 0 1) (def_congr M (fun _ => Iff.rfl) (def_ex M (def_and M (def_mem M 0 3) (def_rel M (i + 5) 0 1))))))))))))

theorem def_sim (i j : Nat) : Def M (fun v => Sim M (v i) (v j)) :=
  def_congr M (fun _ => Iff.rfl) (def_ex M (def_and M (def_bis M 0) (def_rel M 0 (i + 1) (j + 1))))

theorem sim_l {x y u : M.D} (h : Sim M x y) (hu : In M u x) : ∃ v, In M v y ∧ Sim M u v :=
  match h with
  | ⟨E, hE, p, hp, op⟩ => match (hE p hp x y op).1 u hu with
    | ⟨v, hv, r⟩ => ⟨v, hv, E, hE, r⟩

theorem sim_r {x y v : M.D} (h : Sim M x y) (hv : In M v y) : ∃ u, In M u x ∧ Sim M u v :=
  match h with
  | ⟨E, hE, p, hp, op⟩ => match (hE p hp x y op).2 v hv with
    | ⟨u, hu, r⟩ => ⟨u, hu, E, hE, r⟩

/-- a transitive set containing x -/
theorem tsup1 (x : M.D) : ∃ t, Trans M t ∧ In M x t :=
  match pairE M x x with
  | ⟨c, hc, _⟩ => match tsup M c with
    | ⟨t, ht, sub⟩ => ⟨t, ht, sub x hc⟩

/-- extensionality for ∼ -/
theorem sim_ext {x y : M.D} (h1 : ∀ u, In M u x → ∃ v, In M v y ∧ Sim M u v)
    (h2 : ∀ v, In M v y → ∃ u, In M u x ∧ Sim M u v) : Sim M x y := by
  match tsup1 M x, tsup1 M y with
  | ⟨A, hA, hxA⟩, ⟨B, hB, hyB⟩ =>
  match prod_codes M A B with
  | ⟨C, hC1, hC2⟩ =>
  match sepE M (P := fun v => ∃ u w, OPc M (v 0) u w ∧ (Sim M u w ∨ (Co M u (v 1) ∧ Co M w (v 2))))
      (def_congr M (fun _ => Iff.rfl) (def_ex M (def_ex M (def_and M (def_opc M 2 1 0)
        (def_or M (def_sim M 1 0) (def_and M (def_co M 1 3) (def_co M 0 4)))))))
      (fun n => match n with | 0 => x | _ => y) C with
  | ⟨E, hE⟩ =>
  have inE : ∀ u w, In M u A → In M w B → (Sim M u w ∨ (Co M u x ∧ Co M w y)) → RelE M E u w := fun u w hu hw c =>
    match hC1 u hu w hw with
    | ⟨p, hp, op⟩ => ⟨p, (hE p).2 ⟨hp, u, w, op, c⟩, op⟩
  refine ⟨E, fun p hp u v op => ?_, inE x y hxA hyB (.inr ⟨co_refl M x, co_refl M y⟩)⟩
  match (hE p).1 hp with
  | ⟨hpC, u0, v0, op0, c⟩ =>
  match hC2 p hpC with
  | ⟨a, b, ha, hb, opab⟩ =>
  have e0 := opc_inj M op0 op
  have eab := opc_inj M opab op
  have uA : ∀ u', In M u' u → In M u' A := fun u' h => hA a ha u' ((eab.1 u').2 h)
  have vB : ∀ v', In M v' v → In M v' B := fun v' h => hB b hb v' ((eab.2 v').2 h)
  match c with
  | .inl s =>
    exact ⟨fun u' hu' => match sim_l M s ((e0.1 u').2 hu') with
        | ⟨v', hv', s'⟩ => ⟨v', (e0.2 v').1 hv', inE u' v' (uA u' hu') (vB v' ((e0.2 v').1 hv')) (.inl s')⟩,
      fun v' hv' => match sim_r M s ((e0.2 v').2 hv') with
        | ⟨u', hu', s'⟩ => ⟨u', (e0.1 u').1 hu', inE u' v' (uA u' ((e0.1 u').1 hu')) (vB v' hv') (.inl s')⟩⟩
  | .inr ⟨cx, cy⟩ =>
    exact ⟨fun u' hu' => match h1 u' ((cx u').1 ((e0.1 u').2 hu')) with
        | ⟨v', hv', s'⟩ => have hv'' : In M v' v := (e0.2 v').1 ((cy v').2 hv')
          ⟨v', hv'', inE u' v' (uA u' hu') (vB v' hv'') (.inl s')⟩,
      fun v' hv' => match h2 v' ((cy v').1 ((e0.2 v').2 hv')) with
        | ⟨u', hu', s'⟩ => have hu'' : In M u' u := (e0.1 u').1 ((cx u').2 hu')
          ⟨u', hu'', inE u' v' (uA u' hu'') (vB v' hv') (.inl s')⟩⟩

theorem sim_refl (x : M.D) : Sim M x x :=
  indE M (P := fun v => Sim M (v 0) (v 0)) (def_sim M 0 0) (fun _ => M.d0)
    (fun _ ih => sim_ext M (fun u hu => ⟨u, hu, ih u hu⟩) (fun u hu => ⟨u, hu, ih u hu⟩)) x

theorem sim_symm {x y : M.D} (h : Sim M x y) : Sim M y x :=
  indE M (P := fun v => ∀ y, Sim M (v 0) y → Sim M y (v 0))
    (def_congr M (fun _ => Iff.rfl) (def_all M (def_imp M (def_sim M 1 0) (def_sim M 0 1)))) (fun _ => M.d0)
    (fun _ ih _ h => sim_ext M
      (fun v hv => match sim_r M h hv with | ⟨u, hu, s⟩ => ⟨u, hu, ih u hu v s⟩)
      (fun u hu => match sim_l M h hu with | ⟨v, hv, s⟩ => ⟨v, hv, ih u hu v s⟩)) x y h

theorem sim_trans {x y z : M.D} (h1 : Sim M x y) (h2 : Sim M y z) : Sim M x z :=
  indE M (P := fun v => ∀ y z, Sim M (v 0) y → Sim M y z → Sim M (v 0) z)
    (def_congr M (fun _ => Iff.rfl) (def_all M (def_all M (def_imp M (def_sim M 2 1) (def_imp M (def_sim M 1 0) (def_sim M 2 0))))))
    (fun _ => M.d0)
    (fun _ ih _ _ h1 h2 => sim_ext M
      (fun u hu => match sim_l M h1 hu with
        | ⟨v, hv, s1⟩ => match sim_l M h2 hv with
          | ⟨w, hw, s2⟩ => ⟨w, hw, ih u hu v w s1 s2⟩)
      (fun w hw => match sim_r M h2 hw with
        | ⟨v, hv, s2⟩ => match sim_r M h1 hv with
          | ⟨u, hu, s1⟩ => ⟨u, hu, ih u hu v w s1 s2⟩)) x y z h1 h2

theorem sim_of_co {x y : M.D} (h : Co M x y) : Sim M x y :=
  sim_ext M (fun u hu => ⟨u, (h u).1 hu, sim_refl M u⟩) (fun u hu => ⟨u, (h u).2 hu, sim_refl M u⟩)

/-! ## the new membership -/

def MemS (x y : M.D) : Prop := ∃ v, In M v y ∧ Sim M x v

theorem def_memS (i j : Nat) : Def M (fun v => MemS M (v i) (v j)) :=
  def_congr M (fun _ => Iff.rfl) (def_ex M (def_and M (def_mem M 0 (j + 1)) (def_sim M (i + 1) 0)))

theorem memS_l {x x' y : M.D} (e : Sim M x x') (h : MemS M x y) : MemS M x' y :=
  match h with
  | ⟨v, hv, s⟩ => ⟨v, hv, sim_trans M (sim_symm M e) s⟩

theorem memS_r {x y y' : M.D} (e : Sim M y y') (h : MemS M x y) : MemS M x y' :=
  match h with
  | ⟨_, hv, s⟩ => match sim_l M e hv with
    | ⟨v', hv', s'⟩ => ⟨v', hv', sim_trans M s s'⟩

theorem memS_of_mem {x y : M.D} (h : In M x y) : MemS M x y := ⟨x, h, sim_refl M x⟩

theorem memS_ext {x y : M.D} (h : ∀ z, MemS M z x ↔ MemS M z y) : Sim M x y :=
  sim_ext M (fun u hu => match (h u).1 (memS_of_mem M hu) with | ⟨v, hv, s⟩ => ⟨v, hv, s⟩)
    (fun v hv => match (h v).2 (memS_of_mem M hv) with | ⟨u, hu, s⟩ => ⟨u, hu, sim_symm M s⟩)

end FZ

end Found

#print axioms Found.FZ.def_sim
#print axioms Found.FZ.sim_ext
#print axioms Found.FZ.sim_refl
#print axioms Found.FZ.sim_symm
#print axioms Found.FZ.sim_trans
#print axioms Found.FZ.sim_of_co
#print axioms Found.FZ.memS_l
#print axioms Found.FZ.memS_r
#print axioms Found.FZ.memS_ext
#print axioms Found.FZ.def_rel
#print axioms Found.FZ.def_bis
#print axioms Found.FZ.sim_l
#print axioms Found.FZ.sim_r
#print axioms Found.FZ.tsup1
#print axioms Found.FZ.def_memS
#print axioms Found.FZ.memS_of_mem
