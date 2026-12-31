/-
  Shared tool: Aczel's universe V.{0} is a model of ZFC (universe-hierarchy
  point, classical point with choice). found/ZFV — every axiom of ZF(B1)
  (found/NbgZ5, NbgZ6: Leibniz extensionality, pairing, union, power set,
  infinity, choice, the replacement scheme and the foundation scheme) is
  true in V.{0} under every valuation.

  Lean 4 core only, hand-written proofs, no axioms.
  Classical point: K (Type) and K1 (choice on Type 1, extensional), as
  parameters.
  CIC dependence: impredicative Prop (power sets).
-/
import found.Refl3
import found.NbgZ6

namespace Found

namespace RF

open WF FO FOCT NBGc

section Z


theorem ceqC_iff {u a : V.{0}} : (∀ s, (Mem s u → Mem s a) ∧ (Mem s a → Mem s u)) ↔ Eq' u a :=
  ⟨fun h => extensionality u a (fun s => ⟨(h s).1, (h s).2⟩),
   fun e _ => ⟨fun m => mem_resp_right m e, fun m => mem_resp_right m (eq_symm _ _ e)⟩⟩

theorem extAx_V (v : Nat → V.{0}) : Sat RV extAx v := fun X Y h _ hm =>
  mem_resp_left (extensionality X Y (fun z => ⟨(h z).1, (h z).2⟩)) hm

theorem pairAx_V (v : Nat → V.{0}) : Sat RV pairAx v := fun a b =>
  ⟨IZF.pair a b, fun u =>
    ⟨fun hm => ((IZF.pair_spec a b u).1 hm).elim (fun e => .inl (ceqC_iff.2 e)) (fun e => .inr (ceqC_iff.2 e)),
     fun h => (IZF.pair_spec a b u).2 (h.elim (fun e => .inl (ceqC_iff.1 e)) (fun e => .inr (ceqC_iff.1 e)))⟩⟩

theorem unionAx_V (v : Nat → V.{0}) : Sat RV unionAx v := fun a =>
  ⟨IZF.union a, fun u =>
    ⟨fun hm => match (IZF.union_spec a u).1 hm with
      | ⟨t, h1, h2⟩ => ⟨t, h1, h2⟩,
     fun ⟨t, h1, h2⟩ => (IZF.union_spec a u).2 ⟨t, h1, h2⟩⟩⟩

theorem powerAx_V (v : Nat → V.{0}) : Sat RV powerAx v := fun a =>
  ⟨IZF.power a, fun u => ⟨fun hm t ht => (IZF.power_spec a u).1 hm t ht, fun h => (IZF.power_spec a u).2 h⟩⟩

theorem succ_mem (x s : V.{0}) : Mem s (IZF.succ x) ↔ Mem s x ∨ Eq' s x :=
  match x with
  | .sup _ _ => ⟨fun ⟨o, e⟩ => match o, e with
      | none, e => .inr e
      | some i, e => .inl ⟨i, e⟩,
     fun h => h.elim (fun ⟨i, e⟩ => ⟨some i, e⟩) (fun e => ⟨none, e⟩)⟩

theorem infAx_V (v : Nat → V.{0}) : Sat RV infAx v :=
  ⟨IZF.omega.{0}, ⟨IZF.empty.{0}, IZF.infinity.{0, 0}.1, fun s hs => IZF.empty_spec s hs⟩, fun x hx =>
    ⟨IZF.succ x, IZF.infinity.{0, 0}.2 x hx, fun s =>
      ⟨fun hm => ((succ_mem x s).1 hm).elim .inl (fun e => .inr (ceqC_iff.2 e)),
       fun h => (succ_mem x s).2 (h.elim .inl (fun e => .inr (ceqC_iff.1 e)))⟩⟩⟩

theorem acAx_V (K1 : Classical1) (v : Nat → V.{0}) : Sat RV acAx v := fun a hne hdis =>
  match a with
  | .sup I f =>
    have ex : ∀ i, ∃ t, Mem t (f i) := fun i => hne (f i) ⟨i, eq_refl _⟩
    let u : I → V.{0} := fun i => K1.ch1 (fun t => Mem t (f i)) (ex i)
    have hu : ∀ i, Mem (u i) (f i) := fun i => K1.ch1_spec (fun t => Mem t (f i)) (ex i)
    ⟨.sup I u, fun x ⟨i, e⟩ =>
      ⟨u i, mem_resp_right (hu i) (eq_symm _ _ e), ⟨i, eq_refl _⟩, fun s hsx ⟨i', es⟩ =>
        have hsi' : Mem s (f i') := mem_resp_left (eq_symm _ _ es) (hu i')
        have hsi : Mem s (f i) := mem_resp_right hsx e
        match hdis (f i) (f i') ⟨i, eq_refl _⟩ ⟨i', eq_refl _⟩ with
        | .inl hc =>
          have ee : u i = u i' := K1.ch1_ext _ _ (ex i) (ex i') (fun t => ⟨fun m => (hc t).1 m, fun m => (hc t).2 m⟩)
          by
            show ∀ w, (Mem w s → Mem w (u i)) ∧ (Mem w (u i) → Mem w s)
            rw [ee]
            exact ceqC_iff.2 es
        | .inr hn => (hn ⟨s, hsi, hsi'⟩).elim⟩⟩

theorem ext_eq0' (v : Nat → V.{0}) {x y : V.{0}} (e : Eq' x y) : ∀ n, Eq' (ext v x n) (ext v y n)
  | 0 => e
  | _ + 1 => eq_refl _

theorem foundZ_V (K : CP.Classical') {θ : Fm} (hl : L0 θ) (v : Nat → V.{0}) : Sat RV (foundZ θ) v := fun ⟨x0, h0⟩ =>
  have e : ∀ x y, Sat RV (ren (up Nat.succ) θ) (ext (ext v x) y) ↔ Sat RV θ (ext v y) := fun _ _ =>
    (sat_ren RV θ _ _).trans (sat_ext RV θ (fun n => match n with
      | 0 => rfl
      | _ + 1 => rfl))
  CP.dne K _ (fun hno =>
    have all_out : ∀ x, ¬ Sat RV θ (ext v x) := mem_induction (fun x => ¬ Sat RV θ (ext v x))
      (fun _ _ e' h hy => h (sat_eqV θ hl (ext_eq0' v (eq_symm _ _ e')) hy))
      (fun x ih hx => hno ⟨x, hx, fun y hy hty => ih y hy ((e x y).1 hty)⟩)
    all_out x0 h0)

theorem replZ_V (K1 : Classical1) {θ : Fm} (hl : L0 θ) (pF : Nat → V.{0}) : Sat RV (replZ θ) pF := fun x hpre =>
  let Θ : V.{0} → V.{0} → Prop := fun w z => Sat RV θ (ext (ext pF z) w)
  have hΘ : ∀ w w' z z', Eq' w w' → Eq' z z' → Θ w z → Θ w' z' := fun w w' z z' ew ez h =>
    sat_eqV θ hl (v := ext (ext pF z) w) (w := ext (ext pF z') w') (fun n => match n with
      | 0 => ew
      | 1 => ez
      | _ + 2 => eq_refl _) h
  have eA : ∀ w z z', Sat RV (ren (r3 2 1) θ) (ext (ext (ext (ext pF x) w) z) z') ↔ Θ w z :=
    fun _ _ _ => (sat_ren RV θ _ _).trans (sat_ext RV θ (fun n => match n with
      | 0 => rfl
      | 1 => rfl
      | _ + 2 => rfl))
  have eB : ∀ w z z', Sat RV (ren (r3 2 0) θ) (ext (ext (ext (ext pF x) w) z) z') ↔ Θ w z' :=
    fun _ _ _ => (sat_ren RV θ _ _).trans (sat_ext RV θ (fun n => match n with
      | 0 => rfl
      | 1 => rfl
      | _ + 2 => rfl))
  have eC : ∀ y z w, Sat RV (ren (r3 0 1) θ) (ext (ext (ext (ext pF x) y) z) w) ↔ Θ w z :=
    fun _ _ _ => (sat_ren RV θ _ _).trans (sat_ext RV θ (fun n => match n with
      | 0 => rfl
      | 1 => rfl
      | _ + 2 => rfl))
  have fn : ∀ w, Mem w x → ∀ z z', Θ w z → Θ w z' → Eq' z z' := fun w hw z z' h1 h2 =>
    ceqC_iff.1 (hpre w hw z z' ⟨(eA w z z').2 h1, (eB w z z').2 h2⟩)
  match x with
  | .sup I g =>
    let J := {i : I // ∃ z, Θ (g i) z}
    let img : J → V.{0} := fun p => K1.ch1 (fun z => Θ (g p.1) z) p.2
    have himg : ∀ p : J, Θ (g p.1) (img p) := fun p => K1.ch1_spec (fun z => Θ (g p.1) z) p.2
    ⟨.sup J img, fun z =>
      ⟨fun ⟨p, e⟩ => ⟨g p.1, ⟨p.1, eq_refl _⟩, (eC _ z (g p.1)).2 (hΘ _ _ _ _ (eq_refl _) (eq_symm _ _ e) (himg p))⟩,
       fun ⟨w, ⟨i, ew⟩, ht⟩ =>
        have h1 : Θ (g i) z := hΘ _ _ _ _ ew (eq_refl _) ((eC _ z w).1 ht)
        let p : J := ⟨i, z, h1⟩
        ⟨p, fn (g i) ⟨i, eq_refl _⟩ z (img p) h1 (himg p)⟩⟩⟩

/-- V.{0} is a model of ZFC -/
theorem zfc_V (K : CP.Classical') (K1 : Classical1) : ∀ φ, ZF B1 φ → ∀ v : Nat → V.{0}, Sat RV φ v := fun φ h v =>
  match h with
  | .inl e => by rw [e]; exact extAx_V v
  | .inr (.inl hb) => match hb with
    | .inl (.inl e) => by rw [e]; exact pairAx_V v
    | .inl (.inr (.inl e)) => by rw [e]; exact unionAx_V v
    | .inl (.inr (.inr (.inl e))) => by rw [e]; exact powerAx_V v
    | .inl (.inr (.inr (.inr e))) => by rw [e]; exact infAx_V v
    | .inr e => by rw [e]; exact acAx_V K1 v
  | .inr (.inr (.inl ⟨θ, hl, e⟩)) => by rw [e]; exact replZ_V K1 hl v
  | .inr (.inr (.inr ⟨θ, hl, e⟩)) => by rw [e]; exact foundZ_V K hl v

end Z

end RF

end Found

#print axioms Found.RF.ceqC_iff
#print axioms Found.RF.acAx_V
#print axioms Found.RF.foundZ_V
#print axioms Found.RF.replZ_V
#print axioms Found.RF.zfc_V
#print axioms Found.RF.extAx_V
#print axioms Found.RF.pairAx_V
#print axioms Found.RF.unionAx_V
#print axioms Found.RF.powerAx_V
#print axioms Found.RF.succ_mem
#print axioms Found.RF.infAx_V
#print axioms Found.RF.ext_eq0'
