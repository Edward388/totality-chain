/-
  T165 (general), part G6b. found/IZ19 — transfer and standardization in
  the internal ultrapower inside a model of ZFC:
  * transfer: standard parameters are a.e. constants; Łoś at constants turns
    "θ for all standard x" into "θ for all x in Y", and Łoś pointwise gives
    θ for every x;
  * standardization: for a standard x ≈ const x₀, the set
    y₀ = {z₀ ∈ x₀ | the ultrapower satisfies Φ at const z₀} exists by
    separation (ultrapower satisfaction is definable), and const y₀ works.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.IZ18
import found.Ist1

namespace Found

namespace IZ

open FO FOCT NBGc RF AK

variable (M : ZM)

/-! ## generic lemmas -/

theorem satG_ren {D : Type} (R : Nat → List D → Prop) (C : D → Prop) : (φ : Fm) → (ρ : Nat → Nat) → (v : Nat → D) →
    (SatG R C (ren ρ φ) v ↔ SatG R C φ (fun n => v (ρ n)))
  | .atom r l, ρ, v => by
    show R r (mapD v (mapL ρ l)) ↔ R r (mapD _ l)
    rw [mapD_mapL]
  | .bot, _, _ => Iff.rfl
  | .conj a b, ρ, v => ⟨fun ⟨x, y⟩ => ⟨(satG_ren R C a ρ v).1 x, (satG_ren R C b ρ v).1 y⟩,
      fun ⟨x, y⟩ => ⟨(satG_ren R C a ρ v).2 x, (satG_ren R C b ρ v).2 y⟩⟩
  | .disj a b, ρ, v => ⟨fun x => x.elim (fun x => Or.inl ((satG_ren R C a ρ v).1 x)) (fun y => Or.inr ((satG_ren R C b ρ v).1 y)),
      fun x => x.elim (fun x => Or.inl ((satG_ren R C a ρ v).2 x)) (fun y => Or.inr ((satG_ren R C b ρ v).2 y))⟩
  | .imp a b, ρ, v => ⟨fun f x => (satG_ren R C b ρ v).1 (f ((satG_ren R C a ρ v).2 x)),
      fun f x => (satG_ren R C b ρ v).2 (f ((satG_ren R C a ρ v).1 x))⟩
  | .all a, ρ, v => ⟨fun f d hd => (satG_ext R C a (ext_up v ρ d)).1 ((satG_ren R C a (up ρ) (ext v d)).1 (f d hd)),
      fun f d hd => (satG_ren R C a (up ρ) (ext v d)).2 ((satG_ext R C a (ext_up v ρ d)).2 (f d hd))⟩
  | .ex a, ρ, v => ⟨fun ⟨d, hd, x⟩ => ⟨d, hd, (satG_ext R C a (ext_up v ρ d)).1 ((satG_ren R C a (up ρ) (ext v d)).1 x)⟩,
      fun ⟨d, hd, x⟩ => ⟨d, hd, (satG_ren R C a (up ρ) (ext v d)).2 ((satG_ext R C a (ext_up v ρ d)).2 x)⟩⟩

theorem guard_introG {D : Type} (R : Nat → List D → Prop) (C : D → Prop) : (k : Nat) → (φ : Fm) → (v : Nat → D) →
    ((∀ i, i < k → R 1 [v i]) → SatG R C φ v) → SatG R C (guardImp k φ) v
  | 0, _, _, h => h (fun i hi => absurd hi (Nat.not_lt_zero i))
  | k + 1, φ, v, h => guard_introG R C k (.imp (Mv k) φ) v (fun hk hkk => h (fun i hi =>
      (Nat.lt_or_ge i k).elim (hk i) (fun hge => by
        have e : i = k := Nat.le_antisymm (Nat.le_of_lt_succ hi) hge
        rw [e]
        exact hkk)))

/-! ## the setting -/

structure UP where
  I : M.D
  Y : M.D
  U : M.D
  F0 : M.D
  hU : PF M I F0 U
  hIU : In M I U
  hult : ∀ S C, SubS M S I → (∀ t, In M t C ↔ In M t I ∧ ¬ In M t S) → In M S U ∨ In M C U
  hY : ∃ y, In M y Y
  hsub : ∀ x z, In M z Y → SubS M x z → In M x Y

variable {M} (P : UP M)

def SS (φ : Fm) (fs : Nat → M.D) : Prop := SatG (RSt M P.U P.Y) (FnY M P.I P.Y) φ fs

/-- c is the constant function with value a -/
def IsC (c a : M.D) : Prop := FnY M P.I P.Y c ∧ ∀ i, In M i P.I → InG M c i a

theorem isC_ex {a : M.D} (ha : In M a P.Y) : ∃ c, IsC P c a :=
  match const_ex M P.I P.Y ha with
  | ⟨c, h1, h2⟩ => ⟨c, h1, h2⟩

theorem isC_val {c a b i : M.D} (hc : IsC P c a) (hi : In M i P.I) (h : InG M c i b) : Ceq M.R b a :=
  hc.1.2 i b a hi h (hc.2 i hi)

theorem aeu_const {p : Prop} : AEU M P.U (fun _ => p) ↔ p :=
  ⟨fun ⟨A, hA, h⟩ => match P.hU.2.2.2.2 A hA with
    | ⟨i, hi⟩ => h i hi, fun h => ⟨P.I, P.hIU, fun _ _ => h⟩⟩

theorem eu_const {c c' a b : M.D} (hc : IsC P c a) (hc' : IsC P c' b) : EU M P.U c c' ↔ In M a b :=
  ⟨fun ⟨A, hA, h⟩ => match P.hU.2.2.2.2 A hA with
    | ⟨i, hi⟩ => h i hi a b (hc.2 i (P.hU.1 A hA i hi)) (hc'.2 i (P.hU.1 A hA i hi)),
   fun h => ⟨P.I, P.hIU, fun _ hi _ _ ha hb =>
     mem_ceq_r M (ceq_symm M.R (isC_val P hc' hi hb)) (mem_ceq_l M (ceq_symm M.R (isC_val P hc hi ha)) h)⟩⟩

theorem stu_const {c a : M.D} (hc : IsC P c a) (ha : In M a P.Y) : STU M P.U P.Y c :=
  ⟨a, ha, P.I, P.hIU, fun _ hi _ hb => isC_val P hc hi hb⟩

theorem sim_C {f c a : M.D} (hc : IsC P c a)
    (h : AEU M P.U (fun i => ∀ b, InG M f i b → Ceq M.R b a)) : Sim M P.U f c :=
  aeu_mono M P.hU h (fun _ hi p b _ hb hb' => ceq_trans M.R (p b hb) (ceq_symm M.R (isC_val P hc hi hb')))

theorem std_sim {f : M.D} (h : STU M P.U P.Y f) :
    ∃ a c, In M a P.Y ∧ IsC P c a ∧ Sim M P.U f c :=
  match h with
  | ⟨a, ha, hA⟩ => match isC_ex P ha with
    | ⟨c, hc⟩ => ⟨a, c, ha, hc, sim_C P hc hA⟩

theorem sim_trans {f g h : M.D} (hg : FnY M P.I P.Y g) (e1 : Sim M P.U f g) (e2 : Sim M P.U g h) : Sim M P.U f h :=
  aeu_mono M P.hU (aeu_and M P.hU e1 e2) (fun i hi ⟨p, q⟩ a c ha hc => match hg.1 i hi with
    | ⟨b, _, hb⟩ => ceq_trans M.R (p a b ha hb) (q b c hb hc))

theorem ss_resp {φ : Fm} {fs gs : Nat → M.D} (hf : ∀ n, FnY M P.I P.Y (fs n)) (hg : ∀ n, FnY M P.I P.Y (gs n))
    (e : ∀ n, Sim M P.U (fs n) (gs n)) : SS P φ fs ↔ SS P φ gs :=
  ⟨satS_resp M P.hU P.hIU φ fs gs hf hg e, satS_resp M P.hU P.hIU φ gs fs hg hf (fun n => sim_symm M P.hU (e n))⟩

theorem fnY_ext {fs : Nat → M.D} (hf : ∀ n, FnY M P.I P.Y (fs n)) {d : M.D} (hd : FnY M P.I P.Y d) :
    ∀ n, FnY M P.I P.Y (ext fs d n)
  | 0 => hd
  | n + 1 => hf n

theorem sim_ext {fs gs : Nat → M.D} (e : ∀ n, Sim M P.U (fs n) (gs n)) {d : M.D} (hd : FnY M P.I P.Y d) :
    ∀ n, Sim M P.U (ext fs d n) (ext gs d n)
  | 0 => sim_refl M P.hIU hd
  | n + 1 => e n

/-! ## transfer -/

theorem trans_S (K : CP.Classical') (hac : ACsem M) {θ : Fm} {k : Nat} (hl : L0 θ) (hf : FV (k + 1) θ)
    (fs : Nat → M.D) (hfs : ∀ n, FnY M P.I P.Y (fs n)) : SS P (IST.transAx θ k) fs :=
  guard_introG _ _ k _ fs (fun hg hyp x hx => by
    let Pn : Nat → M.D → Prop := fun n y => In M y P.Y ∧ (n < k → AEU M P.U (fun i => ∀ a, InG M (fs n) i a → Ceq M.R a y))
    have exn : ∀ n, ∃ y, Pn n y := fun n => (Nat.lt_or_ge n k).elim
      (fun h => match hg n h with
        | ⟨y, hy, hA⟩ => ⟨y, hy, fun _ => hA⟩)
      (fun h => match P.hY with
        | ⟨y, hy⟩ => ⟨y, hy, fun h' => absurd h' (Nat.not_lt_of_le h)⟩)
    let yv : Nat → M.D := fun n => K.ch (Pn n) (exn n)
    have hyv : ∀ n, Pn n (yv n) := fun n => K.ch_spec (Pn n) (exn n)
    let cs : Nat → M.D := fun n => K.ch (fun c => IsC P c (yv n)) (isC_ex P (hyv n).1)
    have hcs : ∀ n, IsC P (cs n) (yv n) := fun n => K.ch_spec (fun c => IsC P c (yv n)) (isC_ex P (hyv n).1)
    let ws : Nat → M.D := mixk M k cs fs
    have hws : ∀ n, FnY M P.I P.Y (ws n) := fun n => (Nat.lt_or_ge n k).elim
      (fun h => by show FnY M P.I P.Y (mixk M k cs fs n); rw [mixk_lt M k cs fs h]; exact (hcs n).1)
      (fun h => by show FnY M P.I P.Y (mixk M k cs fs n); rw [mixk_ge M k cs fs h]; exact hfs n)
    have sw : ∀ n, Sim M P.U (fs n) (ws n) := fun n => (Nat.lt_or_ge n k).elim
      (fun h => by
        show Sim M P.U (fs n) (mixk M k cs fs n)
        rw [mixk_lt M k cs fs h]
        exact sim_C P (hcs n) ((hyv n).2 h))
      (fun h => by
        show Sim M P.U (fs n) (mixk M k cs fs n)
        rw [mixk_ge M k cs fs h]
        exact sim_refl M P.hIU (hfs n))
    have agr : ∀ d, ∀ n, n < k + 1 → ext ws d n = ext cs d n := fun d n hn => match n with
      | 0 => rfl
      | n + 1 => mixk_lt M k cs fs (Nat.lt_of_succ_lt_succ hn)
    have E : ∀ d, FnY M P.I P.Y d → (SS P θ (ext fs d) ↔ SS P θ (ext cs d)) := fun d hd =>
      (ss_resp P (fnY_ext P hfs hd) (fnY_ext P hws hd) (sim_ext P sw hd)).trans
        ⟨satG_agree _ _ θ (k + 1) hf (agr d), satG_agree _ _ θ (k + 1) hf (fun n hn => (agr d n hn).symm)⟩
    have hcsF : ∀ n, FnY M P.I P.Y (cs n) := fun n => (hcs n).1
    have allY : ∀ x0, In M x0 P.Y → SatG M.R (YC M P.Y) θ (ext yv x0) := fun x0 hx0 =>
      match isC_ex P hx0 with
      | ⟨c0, hc0⟩ => (losC M P.hU P.hIU K hac P.hult P.hY θ hl (ext cs c0) (ext yv x0) (fnY_ext P hcsF hc0.1)
          (fun n i hi => match n with
            | 0 => hc0.2 i hi
            | n + 1 => (hcs n).2 i hi)).1 ((E c0 hc0.1).1 (hyp c0 hc0.1 (stu_const P hc0 hx0)))
    exact (E x hx).2 ((los M K hac P.hU P.hult P.hY θ hl (ext cs x) (fnY_ext P hcsF hx)).2 ⟨P.I, P.hIU, fun i hi =>
      have exv : ∃ a, In M a P.Y ∧ InG M x i a := hx.1 i hi
      let xi := K.ch (fun a => In M a P.Y ∧ InG M x i a) exv
      have hxi := K.ch_spec (fun a => In M a P.Y ∧ InG M x i a) exv
      (pt_val M (τ := vecI3 M i P.I P.Y) hi θ hl (ext cs x) (fnY_ext P hcsF hx) (ext yv xi) (fun n => match n with
        | 0 => hxi.2
        | n + 1 => (hcs n).2 i hi)).2 (allY xi hxi.1)⟩))

/-! ## standardization -/

theorem simCC {c c' a : M.D} (hc : IsC P c a) (hc' : IsC P c' a) : Sim M P.U c c' :=
  ⟨P.I, P.hIU, fun _ hi _ _ hb hb' => ceq_trans M.R (isC_val P hc hi hb) (ceq_symm M.R (isC_val P hc' hi hb'))⟩

def σ5 : Nat → Nat
  | 0 => 0
  | m + 1 => m + 5

def vUIY (U I Y : M.D) (fs : Nat → M.D) : Nat → M.D
  | 0 => U
  | 1 => I
  | 2 => Y
  | n + 3 => fs n

theorem std_S (Φ : Fm) (k : Nat) (fs : Nat → M.D) (hfs : ∀ n, FnY M P.I P.Y (fs n)) :
    SS P (IST.stdAx Φ k) fs :=
  guard_introG _ _ k _ fs (fun _ x hx hstx => by
    let Q : (Nat → M.D) → Prop := fun u => ∀ g, FnY M (u 2) (u 3) g → (∀ i, In M i (u 2) → InG M g i (u 0)) →
      SatG (RSt M (u 1) (u 3)) (FnY M (u 2) (u 3)) Φ (ext (fun n => u (n + 4)) g)
    have hX : Def M (fun u => SatG (RSt M (u 2) (u 4)) (FnY M (u 3) (u 4)) Φ (ext (fun n => u (n + 5)) (u 0))) :=
      def_congr M (fun u => satG_ext _ _ Φ (v := fun n => u (σ5 n)) (w := ext (fun n => u (n + 5)) (u 0))
          (fun n => match n with
            | 0 => rfl
            | _ + 1 => rfl))
        (def_SatS M Φ σ5 2)
    have hQ : Def M Q := def_congr M (fun _ => Iff.rfl) (def_all M (def_imp M (def_FnY M 3 4 0)
      (def_imp M (def_all M (def_imp M (def_mem M 0 4) (def_InG M 1 0 2))) hX)))
    match std_sim P hstx with
    | ⟨x0, cx, hx0, hcx, sx⟩ =>
    match sep M hQ (vUIY P.U P.I P.Y fs) x0 with
    | ⟨y0, hy0⟩ =>
    have hy0Y : In M y0 P.Y := P.hsub y0 x0 hx0 (fun t ht => ((hy0 t).1 ht).1)
    match isC_ex P hy0Y with
    | ⟨cy, hcy⟩ =>
    exact ⟨cy, hcy.1, stu_const P hcy hy0Y, fun z hz hstz =>
      match std_sim P hstz with
      | ⟨z0, cz, _, hcz, sz⟩ =>
        have e1 : EU M P.U z cy ↔ In M z0 y0 :=
          ⟨fun h => (eu_const P hcz hcy).1 (eu_resp M P.hU hz hcy.1 sz (sim_refl M P.hIU hcy.1) h),
           fun h => eu_resp M P.hU hcz.1 hcy.1 (sim_symm M P.hU sz) (sim_refl M P.hIU hcy.1) ((eu_const P hcz hcy).2 h)⟩
        have e2 : EU M P.U z x ↔ In M z0 x0 :=
          ⟨fun h => (eu_const P hcz hcx).1 (eu_resp M P.hU hz hx sz sx h),
           fun h => eu_resp M P.hU hcz.1 hcx.1 (sim_symm M P.hU sz) (sim_symm M P.hU sx) ((eu_const P hcz hcx).2 h)⟩
        have e3 : (∀ g, FnY M P.I P.Y g → (∀ i, In M i P.I → InG M g i z0) → SS P Φ (ext fs g)) ↔ SS P Φ (ext fs z) :=
          ⟨fun h => (ss_resp P (fnY_ext P hfs hcz.1) (fnY_ext P hfs hz) (fun n => match n with
              | 0 => sim_symm M P.hU sz
              | n + 1 => sim_refl M P.hIU (hfs n))).1 (h cz hcz.1 hcz.2),
           fun h g hg hgi => (ss_resp P (fnY_ext P hfs hz) (fnY_ext P hfs hg) (fun n => match n with
              | 0 => sim_trans P hcz.1 sz (simCC P hcz ⟨hg, hgi⟩)
              | n + 1 => sim_refl M P.hIU (hfs n))).1 h⟩
        have e4 : SatG (RSt M P.U P.Y) (FnY M P.I P.Y) (ren IST.ρ2 Φ) (ext (ext (ext fs x) cy) z) ↔ SS P Φ (ext fs z) :=
          (satG_ren _ _ Φ IST.ρ2 _).trans (satG_ext _ _ Φ (fun n => match n with
            | 0 => rfl
            | _ + 1 => rfl))
        ⟨fun h => match (hy0 z0).1 (e1.1 h) with
          | ⟨h1, h2⟩ => ⟨e2.2 h1, e4.2 (e3.1 h2)⟩,
         fun ⟨h1, h2⟩ => e1.2 ((hy0 z0).2 ⟨e2.1 h1, e3.2 (e4.1 h2)⟩)⟩⟩)

end IZ

end Found

#print axioms Found.IZ.satG_ren
#print axioms Found.IZ.guard_introG
#print axioms Found.IZ.ss_resp
#print axioms Found.IZ.trans_S
#print axioms Found.IZ.std_S
#print axioms Found.IZ.isC_ex
#print axioms Found.IZ.isC_val
#print axioms Found.IZ.aeu_const
#print axioms Found.IZ.eu_const
#print axioms Found.IZ.stu_const
#print axioms Found.IZ.sim_C
#print axioms Found.IZ.std_sim
#print axioms Found.IZ.sim_trans
#print axioms Found.IZ.fnY_ext
#print axioms Found.IZ.sim_ext
#print axioms Found.IZ.simCC
