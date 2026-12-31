/-
  T165 (general), part G7. found/IZ21 — Nelson's IST is conservative over
  ZFC: if IST proves an internal sentence φ, then ZFC proves φ.
  In any model of ZFC: reflect φ, FinF, the closure formula below and the
  finitely many internal axioms used to a level Y = V_α (found/IZ10);
  I = finite members of Y, an ultrafilter U ⊇ the fine base (found/IZ13,
  IZ14); the functions I → Y modulo U (found/IZ17–20) satisfy every IST
  axiom used, hence φ; by Łoś and reflection φ holds in the model;
  completeness (found/FOClassicalT) gives a ZFC proof.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.IZ20
import found.Ist5

namespace Found

namespace IZ

open FO FOCT NBGc RF AK

theorem zf01 {φ : Fm} (h : ZF B0 φ) : ZF B1 φ :=
  match h with
  | .inl e => .inl e
  | .inr (.inl hb) => .inr (.inl (.inl hb))
  | .inr (.inr r) => .inr (.inr r)

/-- ∀a ∀b ∃d (a ⊆ d ∧ b ∈ d) -/
def adjF : Fm := .all (.all (.ex (.conj (.all (.imp (m 0 3) (m 0 1))) (m 1 0))))

theorem l0_adjF : L0 adjF := ⟨fun_l0, l0_m 1 0⟩
where fun_l0 : L0 (.all (.imp (m 0 3) (m 0 1))) := ⟨l0_m 0 3, l0_m 0 1⟩

def ZMof {D : Type} (R : Nat → List D → Prop) (hM : ModT (ZF B1) R) (d : D) : ZM :=
  ⟨D, R, fun φ h => hM φ (zf01 h), d⟩

theorem ist_zfc (K : CP.Classical') {φ : Fm} (hl : L0 φ) (hf : FV 0 φ) (h : PC IST.Ist [] φ) :
    PC (ZF B1) [] φ :=
  completenessT (ZF B1) K (fun D R v hM _ => by
    let M : ZM := ZMof R hM (v 0)
    have hac : ACsem M := ac_sem M (hM acAx (.inr (.inl (.inr rfl))))
    match h with
    | ⟨Δ, cΔ, d⟩ =>
    match IST.extractI Δ cΔ with
    | ⟨L, hL, hΔ⟩ =>
    have hΦ : ∀ ψ, ψ ∈ φ :: IST.FinF :: adjF :: L → L0 ψ := fun ψ m => by
      cases m with
      | head => exact hl
      | tail _ m' =>
        cases m' with
        | head => exact IST.l0_FinF
        | tail _ m'' =>
          cases m'' with
          | head => exact l0_adjF
          | tail _ m3 => exact IST.zf_l0 (hL ψ m3)
    match reflection_D M K (φ :: IST.FinF :: adjF :: L) hΦ with
    | ⟨α, Y, hαo, hYv, hEY, hR⟩ =>
    have htr : ∀ x y, In M y Y → In M x y → In M x Y := fun x y hy hxy => vl_trans M K hαo hYv y x hy hxy
    have hsub : ∀ x z, In M z Y → SubS M x z → In M x Y := fun _ _ hz hs => vl_sub M K hYv hz hs
    match hEY with
    | ⟨e0, he0⟩ =>
    have hE : ∃ e, In M e Y ∧ ∀ s, ¬ In M s e := match sep M (def_false M) (fun _ => e0) e0 with
      | ⟨e, he⟩ => ⟨e, hsub e e0 he0 (fun s hs => ((he s).1 hs).1), fun s hs => ((he s).1 hs).2⟩
    have hadj : ∀ a b, In M a Y → In M b Y → ∃ d, In M d Y ∧ SubS M a d ∧ In M b d := fun a b ha hb =>
      have s1 : Sat M.R adjF (fun _ => e0) := fun a' b' => match adj_exists M a' b' with
        | ⟨c, hc⟩ => ⟨c, fun s hs => (hc s).2 (.inl hs), (hc b').2 (.inr (ceq_refl M.R b'))⟩
      have s2 := (hR adjF (.tail _ (.tail _ (.head _))) (fun _ => e0) (fun _ => he0)).2 s1
      match s2 a ha b hb with
      | ⟨d, hd, hsd, hbd⟩ => ⟨d, hd, fun s hs => hsd s (htr s a ha hs) hs, hbd⟩
    have hA : ∀ u t, In M u Y → In M t Y → ∃ c, In M c Y ∧ ∀ s, In M s c ↔ In M s u ∨ Ceq M.R s t :=
      fun u t hu ht => match hadj u t hu ht, adj_exists M u t with
        | ⟨d, hd, hud, htd⟩, ⟨c, hc⟩ => ⟨c, hsub c d hd (fun s hs => ((hc s).1 hs).elim (hud s)
            (fun e => mem_ceq_l M (ceq_symm M.R e) htd)), hc⟩
    match sep M (def_FinD M 0) (fun _ => e0) Y with
    | ⟨I, hI⟩ =>
    match power_ex M I with
    | ⟨PI, hPI⟩ =>
    match sep M (P := fun u => ∃ F, In M F (u 1) ∧ ∀ i, In M i (u 0) ↔ In M i (u 1) ∧ SubS M F i)
        (def_ex M (def_and M (def_mem M 0 2) (def_all M (def_iff M (def_mem M 0 2)
          (def_and M (def_mem M 0 3) (def_SubS M 1 0)))))) (fun _ => I) PI with
    | ⟨F0, hF0'⟩ =>
    have hF0 : ∀ A, In M A F0 ↔ SubS M A I ∧ ∃ F, In M F I ∧ ∀ i, In M i A ↔ In M i I ∧ SubS M F i := fun A =>
      (hF0' A).trans ⟨fun ⟨h1, h2⟩ => ⟨(hPI A).1 h1, h2⟩, fun ⟨h1, h2⟩ => ⟨(hPI A).2 h1, h2⟩⟩
    have hbase := fine_base M htr hE hA hI hF0
    match ultra_ext M K hac hbase with
    | ⟨U, hPF, hult⟩ =>
    have hIU : In M I U := match hbase.2.1 with
      | ⟨A0, hA0⟩ => hPF.2.2.2.1 A0 I (hPF.2.1 A0 hA0) (fun _ h => h) (hbase.1 A0 hA0)
    let P : UP M := ⟨I, Y, U, F0, hPF, hIU, hult, ⟨e0, he0⟩, hsub⟩
    have hfine : ∀ y, In M y Y → AEU M U (fun i => In M y i) := fun y hy =>
      match sep M (def_mem M 1 0) (fun _ => y) I with
      | ⟨A, hAs⟩ => ⟨A, fine_mem M hE hA hI hF0 hPF hy hAs, fun i hi => ((hAs i).1 hi).2⟩
    have hRF : ∀ w : Nat → M.D, (∀ n, In M (w n) Y) → (SatG M.R (YC M Y) IST.FinF w ↔ Sat M.R IST.FinF w) :=
      fun w hw => hR IST.FinF (.tail _ (.head _)) w hw
    have hI' : ∀ i, In M i I → In M i Y ∧ FinD M i := fun i hi => (hI i).1 hi
    -- the ultrapower structure
    let C : M.D → Prop := FnY M I Y
    let Rst := Rsub (RSt M U Y) C
    have vals : ∀ (fs : Nat → M.D), (∀ n, C (fs n)) → ∀ i, In M i I →
        ∃ vv : Nat → M.D, (∀ n, In M (vv n) Y) ∧ ∀ n, InG M (fs n) i (vv n) := fun fs hfs i hi =>
      ⟨fun n => K.ch (fun a => In M a Y ∧ InG M (fs n) i a) ((hfs n).1 i hi),
       fun n => (K.ch_spec (fun a => In M a Y ∧ InG M (fs n) i a) ((hfs n).1 i hi)).1,
       fun n => (K.ch_spec (fun a => In M a Y ∧ InG M (fs n) i a) ((hfs n).1 i hi)).2⟩
    have hb : ∀ b, IST.IstIn L b → ∀ w : Nat → {x // C x}, Sat Rst b w := fun b hb w =>
      have hfs : ∀ n, C ((fun n => (w n).1) n) := fun n => (w n).2
      (sat_sub _ C b w).2 (match hb with
        | .inl ⟨hz, m⟩ =>
          (los M K hac hPF hult ⟨e0, he0⟩ b (IST.zf_l0 hz) _ hfs).2 ⟨I, hIU, fun i hi =>
            match vals _ hfs i hi with
            | ⟨vv, hvY, hvv⟩ => (pt_val M (τ := vecI3 M i I Y) hi b (IST.zf_l0 hz) _ hfs vv hvv).2
                ((hR b (.tail _ (.tail _ (.tail _ m))) vv hvY).2 (hM b hz vv))⟩
        | .inr (.inl ⟨θ, k, h1, h2, e⟩) => by rw [e]; exact trans_S P K hac h1 h2 _ hfs
        | .inr (.inr (.inl ⟨B, k, h1, h2, e⟩)) => by rw [e]; exact ideal_S P K hac hRF hfine htr hI' h1 h2 _ hfs
        | .inr (.inr (.inr ⟨Φ', k, _, e⟩)) => by rw [e]; exact std_S P Φ' k _ hfs)
    have hmod : ∀ δ, δ ∈ Δ → ∀ w, Sat Rst δ w := fun δ m w => match hΔ δ m with
      | ⟨j, a, ha, e⟩ => by
        rw [e]
        exact clo_sat _ (fun w' => match ha with
          | .inl ⟨b, eb⟩ => by rw [eb]; exact K.lem (Sat Rst b w')
          | .inr ⟨b, σ, hbb, eb⟩ => by rw [eb]; exact (sat_ren _ b σ w').2 (hb b hbb _)) j w
    match isC_ex P he0 with
    | ⟨c0, hc0⟩ =>
    let w0 : Nat → {x // C x} := fun _ => ⟨c0, hc0.1⟩
    have s : Sat Rst φ w0 := sound Rst d w0 (fun γ m =>
      (mem_app_inv' Δ [] m).elim (fun mΔ => hmod γ mΔ w0) (fun m' => nomatch m'))
    have s1 : SatG M.R (YC M Y) φ (fun _ => e0) :=
      (losC M hPF hIU K hac hult ⟨e0, he0⟩ φ hl (fun _ => c0) (fun _ => e0) (fun _ => hc0.1)
        (fun _ i hi => hc0.2 i hi)).1 ((sat_sub _ C φ w0).1 s)
    have s2 : Sat M.R φ (fun _ => e0) := (hR φ (.head _) (fun _ => e0) (fun _ => he0)).1 s1
    exact sat_agreeU R φ 0 hf (fun n hn => absurd hn (Nat.not_lt_zero n)) s2)

end IZ

end Found

#print axioms Found.IZ.zf01
#print axioms Found.IZ.ist_zfc
#print axioms Found.IZ.l0_adjF
