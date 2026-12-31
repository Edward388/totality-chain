/-
  T165, IST, part 5. found/Ist5 — IST in the universe-hierarchy point:
  * the reflecting level α = top (found/Refl3) contains every finite set of
    its members and every subset of its members;
  * a derivation from IST uses finitely many internal (ZFC) axioms; the
    level reflecting them, FinF and the conclusion gives, through the
    ultrapower by a fine ultrafilter, a model of every IST axiom used;
  * theorem: if IST proves an internal sentence φ, then φ is true in Aczel's
    universe V.{0}.

  Lean 4 core only, hand-written proofs, no axioms.
  Classical point: K (Type) and K1 (choice on Type 1), as parameters.
-/
import found.Ist4

namespace Found

namespace IST

open WF FO FOCT NBGc RF AK

/-! ## the reflecting level -/

section T

variable (K : CP.Classical') (K1 : Classical1) (Ψ : List Fm) (β0 : V.{0})

theorem top_mem (x : V.{0}) : Mem x (Vlev (top K K1 Ψ β0)) ↔ ∃ n, Subs x (Vlev (stages K K1 Ψ β0 n)) :=
  mem_Vlev Nat _ x

/-- finitely many members of the top level lie in a common stage -/
theorem common_list (l : List (Ix (top K K1 Ψ β0))) :
    ∃ M, ∀ j, j ∈ l → Mem (hh (top K K1 Ψ β0) j) (Vlev (stages K K1 Ψ β0 M)) := by
  induction l with
  | nil => exact ⟨0, fun _ m => nomatch m⟩
  | cons j l ih =>
    match ih, (top_mem K K1 Ψ β0 _).1 ⟨j, eq_refl _⟩ with
    | ⟨M, hM⟩, ⟨m, hm⟩ =>
      exact ⟨M + (m + 1), fun j' mj => by
        cases mj with
        | head =>
          rw [Nat.add_comm M (m + 1)]
          exact stage_mono K K1 Ψ β0 (m + 1) M _ (stage_up K K1 Ψ β0 m hm)
        | tail _ m' => exact stage_mono K K1 Ψ β0 M (m + 1) _ (hM j' m')⟩

def setOf {α : V.{0}} (l : List (Ix α)) : V.{0} := .sup {j : Ix α // j ∈ l} (fun p => hh α p.1)

theorem top_fin (l : List (Ix (top K K1 Ψ β0))) :
    ∃ b, ∀ s, Mem s (hh (top K K1 Ψ β0) b) ↔ ∃ j, j ∈ l ∧ Eq' s (hh (top K K1 Ψ β0) j) :=
  match common_list K K1 Ψ β0 l with
  | ⟨M, hM⟩ =>
    have hin : Mem (setOf l) (Vlev (top K K1 Ψ β0)) :=
      to_top K K1 Ψ β0 (M + 1) _ (stage_up K K1 Ψ β0 M (fun s (hs : Mem s (setOf l)) => match hs with
        | ⟨(p : {j : Ix (top K K1 Ψ β0) // j ∈ l}), e⟩ => mem_resp_left (eq_symm _ _ e) (hM p.1 p.2)))
    match hin with
    | ⟨b, eb⟩ => ⟨b, fun s =>
      ⟨fun h => match (mem_resp_right h (eq_symm _ _ eb) : Mem s (setOf l)) with
        | ⟨(p : {j : Ix (top K K1 Ψ β0) // j ∈ l}), e⟩ => ⟨p.1, p.2, e⟩,
       fun ⟨j, m, e⟩ => mem_resp_right (show Mem s (setOf l) from ⟨(⟨j, m⟩ : {j : Ix (top K K1 Ψ β0) // j ∈ l}), e⟩) eb⟩⟩

theorem lev_sub : (α : V.{0}) → ∀ x y, Mem y (Vlev α) → Subs x y → Mem x (Vlev α)
  | .sup I f, x, y, hy, hs => match (mem_Vlev I f y).1 hy with
    | ⟨i, hi⟩ => (mem_Vlev I f x).2 ⟨i, fun z hz => hi z (hs z hz)⟩

theorem top_refl {Φ : List Fm} (hΦ : ∀ φ, φ ∈ Φ → L0 φ) {φ : Fm} (hφ : φ ∈ Φ) :
    Refl (top K K1 (qbL Φ) β0) φ := fun v hv =>
  tv K _ φ (wit_of _ φ (fun ψ m => top_wit K K1 (qbL Φ) β0 (mem_qbL hφ m) (qb_l0 φ (hΦ φ hφ) ψ m))) v hv

end T

/-! ## the internal axioms are L0 -/

theorem l0_replZ {θ : Fm} (h : L0 θ) : L0 (replZ θ) :=
  ⟨⟨l0_m _ _, ⟨l0_ren _ θ h, l0_ren _ θ h⟩, l0_iff (l0_m _ _) (l0_m _ _)⟩,
   l0_iff (l0_m _ _) ⟨l0_m _ _, l0_ren _ θ h⟩⟩

theorem l0_foundZ {θ : Fm} (h : L0 θ) : L0 (foundZ θ) :=
  ⟨h, h, l0_m _ _, l0_ren _ θ h, trivial⟩

theorem zf_l0 {b : Fm} (h : ZF B1 b) : L0 b :=
  match h with
  | .inl e => by rw [e]; exact l0B_ok extAx rfl
  | .inr (.inl hb) => (base_B1 b hb).1
  | .inr (.inr (.inl ⟨θ, hl, e⟩)) => by rw [e]; exact l0_replZ hl
  | .inr (.inr (.inr ⟨θ, hl, e⟩)) => by rw [e]; exact l0_foundZ hl

/-! ## finitely many internal axioms -/

def IstIn (L : List Fm) (b : Fm) : Prop :=
  (ZF B1 b ∧ b ∈ L) ∨ (∃ θ k, L0 θ ∧ FV (k + 1) θ ∧ b = transAx θ k) ∨
    (∃ B k, L0 B ∧ FV (k + 2) B ∧ b = idealAx B k) ∨ (∃ Φ k, FV (k + 1) Φ ∧ b = stdAx Φ k)

theorem istIn_mono {L L' : List Fm} (hs : ∀ x, x ∈ L → x ∈ L') {b : Fm} (h : IstIn L b) : IstIn L' b :=
  match h with
  | .inl ⟨h1, h2⟩ => .inl ⟨h1, hs _ h2⟩
  | .inr r => .inr r

theorem ist_in {b : Fm} (h : Ist b) : ∃ L, (∀ x, x ∈ L → ZF B1 x) ∧ IstIn L b := by
  cases h with
  | zf hz => exact ⟨[_], (fun x m => by
      cases m with
      | head => exact hz
      | tail _ m' => exact nomatch m'), .inl ⟨hz, .head _⟩⟩
  | tr θ k hl hf => exact ⟨[], (fun _ m => nomatch m), .inr (.inl ⟨θ, k, hl, hf, rfl⟩)⟩
  | id B k hl hf => exact ⟨[], (fun _ m => nomatch m), .inr (.inr (.inl ⟨B, k, hl, hf, rfl⟩))⟩
  | std Φ k hf => exact ⟨[], (fun _ m => nomatch m), .inr (.inr (.inr ⟨Φ, k, hf, rfl⟩))⟩

theorem extractI : (Δ : List Fm) → CtxT Ist Δ → ∃ L, (∀ x, x ∈ L → ZF B1 x) ∧ ∀ δ, δ ∈ Δ → InT (IstIn L) δ
  | [], _ => ⟨[], (fun _ m => nomatch m), (fun _ m => nomatch m)⟩
  | δ :: Δ, h =>
    match extractI Δ (fun x m => h x (.tail _ m)), h δ (.head _) with
    | ⟨L1, h1, hΔ⟩, ⟨j, a, ha, e⟩ =>
      match ha with
      | .inl hl => ⟨L1, h1, fun x m => by
          cases m with
          | head => exact ⟨j, a, .inl hl, e⟩
          | tail _ m' => exact hΔ x m'⟩
      | .inr ⟨b, σ, hb, ea⟩ => match ist_in hb with
        | ⟨L2, h2, hin⟩ => ⟨gapp L2 L1, fun p m => (mem_gapp_inv L2 m).elim (h2 p) (h1 p), fun x m => by
            cases m with
            | head => exact ⟨j, a, .inr ⟨b, σ, istIn_mono (fun _ m => mem_gapp_l L1 m) hin, ea⟩, e⟩
            | tail _ m' => exact match hΔ x m' with
              | ⟨j', a', ha', e'⟩ => ⟨j', a', ha'.elim .inl (fun ⟨b', σ', hb', ea'⟩ =>
                  .inr ⟨b', σ', istIn_mono (fun _ m => mem_gapp_r L2 m) hb', ea'⟩), e'⟩⟩

/-- IST proves only truths of Aczel's universe (universe-hierarchy point) -/
theorem ist_meta (K : CP.Classical') (K1 : Classical1) {φ : Fm} (hl : L0 φ) (hf : FV 0 φ)
    (h : PC Ist [] φ) (v : Nat → V.{0}) : Sat RV φ v :=
  match h with
  | ⟨Δ, cΔ, d⟩ => match extractI Δ cΔ with
    | ⟨L, hL, hΔ⟩ =>
      have hΦ : ∀ ψ, ψ ∈ φ :: FinF :: L → L0 ψ := fun ψ m => by
        cases m with
        | head => exact hl
        | tail _ m' =>
          cases m' with
          | head => exact l0_FinF
          | tail _ m'' => exact zf_l0 (hL ψ m'')
      let α := top K K1 (qbL (φ :: FinF :: L)) (sgl vEmpty)
      have hE : Mem vEmpty (Vlev α) := to_top K K1 (qbL (φ :: FinF :: L)) (sgl vEmpty) 0 _ (mem_sgl_lev vEmpty)
      let e0 : Ix α := K.ch (fun j => Eq' vEmpty (hh α j)) hE
      have hb : ∀ b, IstIn L b → ∀ w, Sat (RIST α K) b w := fun b hb w => match hb with
        | .inl ⟨hz, m⟩ => internal_U α K e0 (zf_l0 hz) (top_refl K K1 (sgl vEmpty) hΦ (.tail _ (.tail _ m)))
            (RF.zfc_V K K1 b hz) w
        | .inr (.inl ⟨θ, k, h1, h2, e⟩) => by rw [e]; exact trans_U α K e0 h1 h2 w
        | .inr (.inr (.inl ⟨B, k, h1, h2, e⟩)) => by
          rw [e]
          exact ideal_U α K e0 h1 h2 (top_fin K K1 (qbL (φ :: FinF :: L)) (sgl vEmpty))
            (top_refl K K1 (sgl vEmpty) hΦ (.tail _ (.head _))) w
        | .inr (.inr (.inr ⟨Φ', k, _, e⟩)) => by rw [e]; exact std_U α K (lev_sub α) w
      have hmod : ∀ δ, δ ∈ Δ → ∀ w, Sat (RIST α K) δ w := fun δ m w => match hΔ δ m with
        | ⟨j, a, ha, e⟩ => by
          rw [e]
          exact clo_sat _ (fun w' => match ha with
            | .inl ⟨b, eb⟩ => by rw [eb]; exact K.lem (Sat (RIST α K) b w')
            | .inr ⟨b, σ, hbb, eb⟩ => by rw [eb]; exact (sat_ren _ b σ w').2 (hb b hbb _)) j w
      let w0 : Nat → Xe α := fun _ _ => e0
      have s : Sat (RIST α K) φ w0 := sound (RIST α K) d w0 (fun γ m =>
        (mem_app_inv' Δ [] m).elim (fun mΔ => hmod γ mΔ w0) (fun m' => nomatch m'))
      have s1 : Sat (RI α) φ (fun _ => e0) := (los_const α K e0 φ hl (fun _ => e0)).1 s
      have s2 := (top_refl K K1 (sgl vEmpty) hΦ (.head _) _ (fun _ => ⟨e0, eq_refl _⟩)).1 ((satI_iff α φ hl _).1 s1)
      sat_agreeU RV φ 0 hf (fun n hn => absurd hn (Nat.not_lt_zero n)) s2

end IST

end Found

#print axioms Found.IST.common_list
#print axioms Found.IST.top_fin
#print axioms Found.IST.lev_sub
#print axioms Found.IST.top_refl
#print axioms Found.IST.zf_l0
#print axioms Found.IST.extractI
#print axioms Found.IST.ist_meta
#print axioms Found.IST.top_mem
#print axioms Found.IST.l0_replZ
#print axioms Found.IST.l0_foundZ
#print axioms Found.IST.istIn_mono
#print axioms Found.IST.ist_in
