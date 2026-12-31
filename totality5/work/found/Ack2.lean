/-
  T167, Ackermann set theory, part 2. found/Ack2 — Ackermann's schema in a
  reflecting level, and the theorem in the universe-hierarchy point:
  * the formula θ_ψ = ∃y ∀x (x ∈ y ↔ ψ) and its free variables;
  * if V_α reflects θ_ψ and ψ (found/Refl3), Ackermann's schema for ψ holds
    in the class structure whose sets are V_α: the class {x | ψ} of sets
    is a set of V by separation, so θ_ψ holds in V and hence in V_α;
  * every derivation from A* uses finitely many instances of the schema;
    reflecting them (with the conclusion) gives a model of the instances
    used, so: if A* derives φ relativised to sets, φ is true in Aczel's
    universe V.{0} (for every sentence φ of set theory).

  Lean 4 core only, hand-written proofs, no axioms.
  Classical point: K (Type) and K1 (choice on Type 1), as parameters.
-/
import found.Ack1

namespace Found

namespace AK

open WF FO FOCT NBGc RF

/-! ## free variables of renamings -/

theorem allLt_ren {k k' : Nat} {ρ : Nat → Nat} (h : ∀ n, n < k → ρ n < k') : (l : List Nat) → AllLt k l →
    AllLt k' (mapL ρ l)
  | [], _ => trivial
  | _ :: l, hl => ⟨h _ hl.1, allLt_ren h l hl.2⟩

theorem up_lt {k k' : Nat} {ρ : Nat → Nat} (h : ∀ n, n < k → ρ n < k') : ∀ n, n < k + 1 → up ρ n < k' + 1
  | 0, _ => Nat.zero_lt_succ _
  | n + 1, hn => Nat.succ_lt_succ (h n (Nat.lt_of_succ_lt_succ hn))

theorem fv_ren : (φ : Fm) → {k k' : Nat} → {ρ : Nat → Nat} → (∀ n, n < k → ρ n < k') → FV k φ → FV k' (ren ρ φ)
  | .atom _ l, _, _, _, h, hf => allLt_ren h l hf
  | .bot, _, _, _, _, _ => trivial
  | .conj a b, _, _, _, h, hf => ⟨fv_ren a h hf.1, fv_ren b h hf.2⟩
  | .disj a b, _, _, _, h, hf => ⟨fv_ren a h hf.1, fv_ren b h hf.2⟩
  | .imp a b, _, _, _, h, hf => ⟨fv_ren a h hf.1, fv_ren b h hf.2⟩
  | .all a, _, _, _, h, hf => fv_ren a (up_lt h) hf
  | .ex a, _, _, _, h, hf => fv_ren a (up_lt h) hf

theorem σc_lt (k : Nat) : ∀ n, n < k + 1 → σc n < k + 2
  | 0, _ => Nat.zero_lt_succ _
  | _ + 1, hn => Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.lt_of_succ_lt_succ hn))

/-- θ_ψ = ∃y ∀x (x ∈ y ↔ ψ) -/
def thetaA (ψ : Fm) : Fm := .ex (.all (iffF (m 0 1) (ren σc ψ)))

theorem l0_thetaA {ψ : Fm} (h : L0 ψ) : L0 (thetaA ψ) := l0_iff (l0_m 0 1) (l0_ren σc ψ h)

/-! ## guards -/

theorem guard_intro {D : Type _} (R : Nat → List D → Prop) : (k : Nat) → (φ : Fm) → (v : Nat → D) →
    ((∀ i, i < k → R 1 [v i]) → Sat R φ v) → Sat R (guardImp k φ) v
  | 0, _, _, h => h (fun i hi => absurd hi (Nat.not_lt_zero i))
  | k + 1, φ, v, h => guard_intro R k (.imp (Mv k) φ) v (fun hk hkk => h (fun i hi =>
      (Nat.lt_or_ge i k).elim (hk i) (fun hge => by
        have e : i = k := Nat.le_antisymm (Nat.le_of_lt_succ hi) hge
        rw [e]
        exact hkk)))

/-! ## Ackermann's schema in a reflecting level -/

section Lev

variable (α : V.{0})

def SL : V.{0} → Prop := fun x => Mem x (Vlev α)

theorem SL_resp : ∀ x y, Eq' x y → SL α x → SL α y := fun _ _ e h => mem_resp_left e h

/-- α reflects a formula -/
def Refl (φ : Fm) : Prop := ∀ v : Nat → V.{0}, (∀ n, SL α (v n)) → (SatC (SL α) φ v ↔ Sat RV φ v)

theorem ack_A (hE : SL α vEmpty) {ψ : Fm} {k : Nat} (hl : L0 ψ) (hf : FV (k + 1) ψ)
    (r1 : Refl α (thetaA ψ)) (r2 : Refl α (ren σc ψ)) (v : Nat → V.{0}) : Sat (RA (SL α)) (ackAx ψ k) v :=
  guard_intro (RA (SL α)) k _ v (fun hg hall => by
    let v' : Nat → V.{0} := fun n => match Nat.decLt n k with
      | isTrue _ => v n
      | isFalse _ => vEmpty
    have hv' : ∀ n, SL α (v' n) := fun n => by
      show SL α (match Nat.decLt n k with
        | isTrue _ => v n
        | isFalse _ => vEmpty)
      match Nat.decLt n k with
      | isTrue hn => exact hg n hn
      | isFalse _ => exact hE
    have hag : ∀ n, n < k → v n = v' n := fun n hn => by
      show v n = (match Nat.decLt n k with
        | isTrue _ => v n
        | isFalse _ => vEmpty)
      match Nat.decLt n k with
      | isTrue _ => rfl
      | isFalse h' => exact absurd hn h'
    -- ψ under v and v'
    have psi_iff : ∀ x, Sat (RA (SL α)) ψ (ext v x) ↔ Sat RV ψ (ext v' x) := fun x =>
      (satA_L0 (SL α) ψ hl _).trans
        ⟨sat_agreeU RV ψ (k + 1) hf (ext_agreeU hag x),
         sat_agreeU RV ψ (k + 1) hf (ext_agreeU (fun n hn => (hag n hn).symm) x)⟩
    have ren_iff : ∀ {D : Type _} (R : Nat → List D → Prop) (w : Nat → D) (y x : D),
        Sat R (ren σc ψ) (ext (ext w y) x) ↔ Sat R ψ (ext w x) := fun R w y x =>
      (sat_ren R ψ σc _).trans (sat_ext R ψ (fun n => match n with
        | 0 => rfl
        | _ + 1 => rfl))
    -- in V, θ_ψ holds (with the parameters v')
    let P : V.{0} → Prop := fun x => Sat RV ψ (ext v' x)
    have hP : IZF.Resp P := fun _ _ e h => sat_eqV ψ hl (ext_eq0 v' e) h
    have inS : ∀ x, P x → SL α x := fun x h => hall x ((psi_iff x).2 h)
    have thV : Sat RV (thetaA ψ) v' := ⟨IZF.sep (Vlev α) P, fun x =>
      ⟨fun hm => (ren_iff RV v' _ x).2 ((IZF.sep_spec (Vlev α) P hP x).1 hm).2,
       fun h => (IZF.sep_spec (Vlev α) P hP x).2 ⟨inS x ((ren_iff RV v' _ x).1 h), (ren_iff RV v' _ x).1 h⟩⟩⟩
    -- so θ_ψ holds in V_α
    match (r1 v' hv').2 thV with
    | ⟨y, hy, hyx⟩ =>
      have key : ∀ x, SL α x → (Mem x y ↔ Sat RV ψ (ext v' x)) := fun x hx =>
        have rr : SatC (SL α) (ren σc ψ) (ext (ext v' y) x) ↔ Sat RV ψ (ext v' x) :=
          (r2 _ (C_ext (C_ext hv' hy) hx)).trans (ren_iff RV v' y x)
        ⟨fun hm => rr.1 ((hyx x hx).1 hm), fun h => (hyx x hx).2 (rr.2 h)⟩
      exact ⟨y, hy, fun x =>
        ⟨fun hm => (ren_iff (RA (SL α)) v y x).2 ((psi_iff x).2
            ((key x (trans_Vlev α y x hm hy)).1 hm)),
         fun h =>
          have h' := (ren_iff (RA (SL α)) v y x).1 h
          (key x (hall x h')).2 ((psi_iff x).1 h')⟩⟩)

end Lev

/-! ## finitely many instances, and the theorem -/

def gapp {α : Type} : List α → List α → List α
  | [], k => k
  | a :: l, k => a :: gapp l k

theorem mem_gapp_l {α : Type} {x : α} : {l : List α} → (k : List α) → x ∈ l → x ∈ gapp l k
  | _ :: _, _, .head _ => .head _
  | _ :: _, k, .tail _ m => .tail _ (mem_gapp_l k m)

theorem mem_gapp_r {α : Type} {x : α} : (l : List α) → {k : List α} → x ∈ k → x ∈ gapp l k
  | [], _, m => m
  | _ :: l, _, m => .tail _ (mem_gapp_r l m)

theorem mem_gapp_inv {α : Type} {x : α} : (l : List α) → {k : List α} → x ∈ gapp l k → x ∈ l ∨ x ∈ k
  | [], _, m => .inr m
  | _ :: l, _, m => by
    cases m with
    | head => exact .inl (.head _)
    | tail _ m' => exact (mem_gapp_inv l m').elim (fun h => .inl (.tail _ h)) .inr

/-- the axioms of A* with the schema restricted to the listed instances -/
def AckIn (L : List (Fm × Nat)) (b : Fm) : Prop :=
  b = extAx ∨ b = her1 ∨ b = her2 ∨ (∃ ψ, b = compA ψ) ∨ b = cfoundAx ∨
    (∃ ψ k, (ψ, k) ∈ L ∧ L0 ψ ∧ FV (k + 1) ψ ∧ b = ackAx ψ k)

theorem ackIn_mono {L L' : List (Fm × Nat)} (hs : ∀ p, p ∈ L → p ∈ L') {b : Fm} (h : AckIn L b) : AckIn L' b :=
  match h with
  | .inl e => .inl e
  | .inr (.inl e) => .inr (.inl e)
  | .inr (.inr (.inl e)) => .inr (.inr (.inl e))
  | .inr (.inr (.inr (.inl e))) => .inr (.inr (.inr (.inl e)))
  | .inr (.inr (.inr (.inr (.inl e)))) => .inr (.inr (.inr (.inr (.inl e))))
  | .inr (.inr (.inr (.inr (.inr ⟨ψ, k, m, h1, h2, e⟩)))) => .inr (.inr (.inr (.inr (.inr ⟨ψ, k, hs _ m, h1, h2, e⟩))))

def L0L (L : List (Fm × Nat)) : Prop := ∀ p, p ∈ L → L0 p.1

theorem ack_in {b : Fm} (h : Ack b) : ∃ L, L0L L ∧ AckIn L b := by
  cases h with
  | ext => exact ⟨[], (fun _ m => nomatch m), .inl rfl⟩
  | h1 => exact ⟨[], (fun _ m => nomatch m), .inr (.inl rfl)⟩
  | h2 => exact ⟨[], (fun _ m => nomatch m), .inr (.inr (.inl rfl))⟩
  | comp ψ => exact ⟨[], (fun _ m => nomatch m), .inr (.inr (.inr (.inl ⟨ψ, rfl⟩)))⟩
  | ack ψ k hl hf =>
    exact ⟨[(ψ, k)], fun p m => by cases m with
      | head => exact hl
      | tail _ m' => exact (nomatch m'), .inr (.inr (.inr (.inr (.inr ⟨ψ, k, .head _, hl, hf, rfl⟩))))⟩
  | found => exact ⟨[], (fun _ m => nomatch m), .inr (.inr (.inr (.inr (.inl rfl))))⟩

theorem extract : (Δ : List Fm) → CtxT Ack Δ → ∃ L, L0L L ∧ ∀ δ, δ ∈ Δ → InT (AckIn L) δ
  | [], _ => ⟨[], (fun _ m => nomatch m), fun _ m => nomatch m⟩
  | δ :: Δ, h =>
    match extract Δ (fun x m => h x (.tail _ m)), h δ (.head _) with
    | ⟨L1, h1, hΔ⟩, ⟨j, a, ha, e⟩ =>
      match ha with
      | .inl hl => ⟨L1, h1, fun x m => by
          cases m with
          | head => exact ⟨j, a, .inl hl, e⟩
          | tail _ m' => exact hΔ x m'⟩
      | .inr ⟨b, σ, hb, ea⟩ => match ack_in hb with
        | ⟨L2, h2, hin⟩ => ⟨gapp L2 L1, fun p m => (mem_gapp_inv L2 m).elim (h2 p) (h1 p), fun x m => by
            cases m with
            | head => exact ⟨j, a, .inr ⟨b, σ, ackIn_mono (fun _ m => mem_gapp_l L1 m) hin, ea⟩, e⟩
            | tail _ m' => exact match hΔ x m' with
              | ⟨j', a', ha', e'⟩ => ⟨j', a', ha'.elim .inl (fun ⟨b', σ', hb', ea'⟩ =>
                  .inr ⟨b', σ', ackIn_mono (fun _ m => mem_gapp_r L2 m) hb', ea'⟩), e'⟩⟩

/-- the formulas to reflect for the listed instances -/
def rlist : List (Fm × Nat) → List Fm
  | [] => []
  | p :: l => thetaA p.1 :: ren σc p.1 :: rlist l

theorem rlist_mem {ψ : Fm} {k : Nat} : {L : List (Fm × Nat)} → (ψ, k) ∈ L → thetaA ψ ∈ rlist L ∧ ren σc ψ ∈ rlist L
  | _ :: _, .head _ => ⟨.head _, .tail _ (.head _)⟩
  | _ :: _, .tail _ m => match rlist_mem m with | ⟨h1, h2⟩ => ⟨.tail _ (.tail _ h1), .tail _ (.tail _ h2)⟩

theorem rlist_l0 : (L : List (Fm × Nat)) → L0L L → ∀ φ, φ ∈ rlist L → L0 φ
  | [], _, _, m => nomatch m
  | p :: l, h, φ, m => by
    cases m with
    | head => exact l0_thetaA (h p (.head _))
    | tail _ m' =>
      cases m' with
      | head => exact l0_ren σc p.1 (h p (.head _))
      | tail _ m'' => exact rlist_l0 l (fun q mq => h q (.tail _ mq)) φ m''

theorem clo_sat {D : Type _} (R : Nat → List D → Prop) {a : Fm} (h : ∀ w, Sat R a w) :
    (j : Nat) → ∀ w, Sat R (clo j a) w
  | 0, w => h w
  | j + 1, w => fun d => clo_sat R h j (ext w d)

/-- Ackermann's A* proves only truths of Aczel's universe (universe-hierarchy point) -/
theorem ack_meta (K : CP.Classical') (K1 : Classical1) {φ : Fm} (hl : L0 φ) (hf : FV 0 φ)
    (h : PC Ack [] (relE φ)) (v : Nat → V.{0}) : Sat RV φ v :=
  match h with
  | ⟨Δ, cΔ, d⟩ => match extract Δ cΔ with
    | ⟨L, hL, hΔ⟩ =>
      match reflection K K1 (φ :: rlist L) (fun ψ m => by
          cases m with
          | head => exact hl
          | tail _ m' => exact rlist_l0 L hL ψ m') (sgl vEmpty) with
      | ⟨α, hsub, hR⟩ =>
        have hE : SL α vEmpty := hsub _ (mem_sgl_lev vEmpty)
        have hb : ∀ b, AckIn L b → ∀ w, Sat (RA (SL α)) b w := fun b hb w => match hb with
          | .inl e => by rw [e]; exact ext_A (SL α) w
          | .inr (.inl e) => by rw [e]; exact her1_A (SL α) α (fun _ => Iff.rfl) w
          | .inr (.inr (.inl e)) => by rw [e]; exact her2_A (SL α) α (fun _ => Iff.rfl) w
          | .inr (.inr (.inr (.inl ⟨ψ, e⟩))) => by
            rw [e]; exact comp_A (SL α) (SL_resp α) ψ w (Vlev α) (fun _ => Iff.rfl)
          | .inr (.inr (.inr (.inr (.inl e)))) => by rw [e]; exact found_A (SL α) (SL_resp α) K w
          | .inr (.inr (.inr (.inr (.inr ⟨ψ, k, m, h1, h2, e⟩)))) => by
            rw [e]
            exact ack_A α hE h1 h2 (hR _ (.tail _ (rlist_mem m).1)) (hR _ (.tail _ (rlist_mem m).2)) w
        have hmod : ∀ δ, δ ∈ Δ → ∀ w, Sat (RA (SL α)) δ w := fun δ m w => match hΔ δ m with
          | ⟨j, a, ha, e⟩ => by
            rw [e]
            exact clo_sat _ (fun w' => match ha with
              | .inl ⟨b, eb⟩ => by rw [eb]; exact K.lem (Sat (RA (SL α)) b w')
              | .inr ⟨b, σ, hbb, eb⟩ => by rw [eb]; exact (sat_ren _ b σ w').2 (hb b hbb _)) j w
        let w0 : Nat → V.{0} := fun _ => vEmpty
        have s : Sat (RA (SL α)) (relE φ) w0 := sound (RA (SL α)) d w0 (fun γ m =>
          (mem_app_inv' Δ [] m).elim (fun mΔ => hmod γ mΔ w0) (fun m' => nomatch m'))
        have s2 : Sat RV φ w0 := (hR φ (.head _) w0 (fun _ => hE)).1 ((satA_rel (SL α) φ hl w0).1 s)
        sat_agreeU RV φ 0 hf (fun n hn => absurd hn (Nat.not_lt_zero n)) s2

end AK

end Found

#print axioms Found.AK.fv_ren
#print axioms Found.AK.l0_thetaA
#print axioms Found.AK.guard_intro
#print axioms Found.AK.ack_A
#print axioms Found.AK.extract
#print axioms Found.AK.ack_meta
#print axioms Found.AK.allLt_ren
#print axioms Found.AK.up_lt
#print axioms Found.AK.σc_lt
#print axioms Found.AK.SL_resp
#print axioms Found.AK.mem_gapp_l
#print axioms Found.AK.mem_gapp_r
#print axioms Found.AK.mem_gapp_inv
#print axioms Found.AK.ackIn_mono
#print axioms Found.AK.ack_in
#print axioms Found.AK.rlist_mem
#print axioms Found.AK.rlist_l0
#print axioms Found.AK.clo_sat
