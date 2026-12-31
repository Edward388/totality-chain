/-
  T165, IST, part 4. found/Ist4 — the axioms of IST in the ultrapower:
  * standard parameters may be replaced by constants;
  * internal axioms true in V_α are true in the ultrapower (Łoś);
  * transfer: Łoś on constants;
  * standardization: the external collection {z ∈ x | Φ(z)} of standard
    elements is a subset of a member of V_α, hence a member (fullness of
    the universe point);
  * idealization: (→) by fineness of the ultrafilter, choosing for every
    finite list a witness in V_α; (←) members of a standard finite set are
    standard (finitely many candidates, ultrafilter).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Ist3

namespace Found

namespace IST

open WF FO FOCT NBGc RF AK

section B

variable (α : V.{0}) (K : CP.Classical') (e0 : Ix α)

/-- constants for standard parameters -/
def cst (w : Nat → Xe α) (k : Nat) (hg : ∀ i, i < k → Std α K (w i)) (n : Nat) : Ix α :=
  match Nat.decLt n k with
  | isTrue h => K.ch (fun a => Sim α K (w n) (fun _ => a)) (hg n h)
  | isFalse _ => e0

theorem cst_sim (w : Nat → Xe α) (k : Nat) (hg : ∀ i, i < k → Std α K (w i)) :
    ∀ n, n < k → Sim α K (w n) (fun _ => cst α K e0 w k hg n) := fun n hn => by
  show Sim α K (w n) (fun _ => (match Nat.decLt n k with
    | isTrue h => K.ch (fun a => Sim α K (w n) (fun _ => a)) (hg n h)
    | isFalse _ => e0))
  match Nat.decLt n k with
  | isTrue h => exact K.ch_spec (fun a => Sim α K (w n) (fun _ => a)) (hg n h)
  | isFalse h' => exact absurd hn h'

/-- the valuation with constants below k -/
def wmix (w : Nat → Xe α) (k : Nat) (c : Nat → Ix α) (n : Nat) : Xe α :=
  match Nat.decLt n k with
  | isTrue _ => fun _ => c n
  | isFalse _ => w n

theorem wmix_sim (w : Nat → Xe α) (k : Nat) (c : Nat → Ix α) (hc : ∀ n, n < k → Sim α K (w n) (fun _ => c n)) :
    ∀ n, Sim α K (w n) (wmix α w k c n) := fun n => by
  show Sim α K (w n) (match Nat.decLt n k with
    | isTrue _ => fun _ => c n
    | isFalse _ => w n)
  match Nat.decLt n k with
  | isTrue h => exact hc n h
  | isFalse _ => exact sim_refl α K _

theorem wmix_agree (w : Nat → Xe α) (k : Nat) (c : Nat → Ix α) :
    ∀ n, n < k → wmix α w k c n = fun _ => c n := fun n hn => by
  show (match Nat.decLt n k with
    | isTrue _ => fun _ => c n
    | isFalse _ => w n) = fun _ => c n
  match Nat.decLt n k with
  | isTrue _ => rfl
  | isFalse h' => exact absurd hn h'

/-! ## internal axioms -/

include e0 in
theorem internal_U {φ : Fm} (hl : L0 φ) (hR : Refl α φ) (hV : ∀ v : Nat → V.{0}, Sat RV φ v) (w : Nat → Xe α) :
    Sat (RIST α K) φ w :=
  (los_U α K e0 φ hl w).2 ((UF α K).up (fun i _ => (satI_iff α φ hl _).2
    ((hR _ (fun n => ⟨w n i, eq_refl _⟩)).2 (hV _))) (UF α K).univ)

/-! ## constants and the index structure -/

theorem ext_const (c : Nat → Ix α) (b : Ix α) :
    ∀ n, ext (fun n (_ : List (Ix α)) => c n) (fun _ => b) n = fun _ => ext c b n
  | 0 => rfl
  | _ + 1 => rfl

theorem ext_at' (w : Nat → Xe α) (x : Xe α) (i : List (Ix α)) :
    ∀ n, (fun n => ext w x n i) n = ext (fun n => w n i) (x i) n
  | 0 => rfl
  | _ + 1 => rfl

/-- a standard-parameter formula: valuations below the parameters may be mixed -/
theorem sat_mix {φ : Fm} {k : Nat} (hf : FV (k + 1) φ) (w : Nat → Xe α) (c : Nat → Ix α)
    (hc : ∀ n, n < k → Sim α K (w n) (fun _ => c n)) (x : Xe α) :
    Sat (RIST α K) φ (ext w x) ↔ Sat (RIST α K) φ (ext (fun n _ => c n) x) :=
  have h1 : ∀ n, Sim α K (ext w x n) (ext (wmix α w k c) x n) := ext_sim α K (wmix_sim α K w k c hc) x
  have h2 : ∀ n, n < k + 1 → ext (wmix α w k c) x n = ext (fun n _ => c n) x n :=
    ext_agreeU (wmix_agree α w k c) x
  ⟨fun s => sat_agreeU (RIST α K) φ (k + 1) hf h2 (satU_resp α K φ h1 s),
   fun s => satU_resp α K φ (fun n => sim_symm α K (h1 n))
    (sat_agreeU (RIST α K) φ (k + 1) hf (fun n hn => (h2 n hn).symm) s)⟩

/-! ## transfer -/

include e0 in
theorem trans_U {θ : Fm} {k : Nat} (hl : L0 θ) (hf : FV (k + 1) θ) (w : Nat → Xe α) :
    Sat (RIST α K) (transAx θ k) w :=
  guard_intro (RIST α K) k _ w (fun hg hyp x =>
    let c := cst α K e0 w k hg
    have hc := cst_sim α K e0 w k hg
    have hb : ∀ b : Ix α, Sat (RI α) θ (ext c b) := fun b =>
      have s1 : Sat (RIST α K) θ (ext w (fun _ => b)) := hyp _ (std_const α K b)
      have s2 := (sat_mix α K hf w c hc _).1 s1
      (los_const α K e0 θ hl (ext c b)).1 ((sat_ext _ θ (ext_const α c b)).1 s2)
    (sat_mix α K hf w c hc x).2 ((los_U α K e0 θ hl _).2 ((UF α K).up (fun i _ =>
      (sat_ext (RI α) θ (ext_at' α (fun n _ => c n) x i)).2 (hb (x i))) (UF α K).univ)))

/-! ## standardization -/

theorem sim_const {a b : Ix α} : Sim α K (fun _ => a) (fun _ => b) ↔ Eq' (hh α a) (hh α b) := mem_const α K _

theorem ext_sim0 (w : Nat → Xe α) {x y : Xe α} (h : Sim α K x y) : ∀ n, Sim α K (ext w x n) (ext w y n)
  | 0 => h
  | _ + 1 => sim_refl α K _

theorem mem_std {z x : Xe α} {e a : Ix α} (hz : Sim α K z (fun _ => e)) (hx : Sim α K x (fun _ => a)) :
    RIST α K 0 [z, x] ↔ Mem (hh α e) (hh α a) :=
  ⟨fun h => (mem_const α K _).1 (RIST_resp α K 0 [z, x] [fun _ => e, fun _ => a] ⟨hz, hx, trivial⟩ h),
   fun h => RIST_resp α K 0 [fun _ => e, fun _ => a] [z, x] ⟨sim_symm α K hz, sim_symm α K hx, trivial⟩
     ((mem_const α K _).2 h)⟩

theorem std_U {Φ : Fm} {k : Nat} (hsub : ∀ x y, Mem y (Vlev α) → Subs x y → Mem x (Vlev α))
    (w : Nat → Xe α) : Sat (RIST α K) (stdAx Φ k) w :=
  guard_intro (RIST α K) k _ w (fun _ x hx => match hx with
    | ⟨a, ha⟩ =>
      have eΦ : ∀ y z, Sat (RIST α K) (ren ρ2 Φ) (ext (ext (ext w x) y) z) ↔ Sat (RIST α K) Φ (ext w z) :=
        fun _ _ => (sat_ren _ Φ ρ2 _).trans (sat_ext _ Φ (fun n => match n with
          | 0 => rfl
          | _ + 1 => rfl))
      let P : V.{0} → Prop := fun t => ∃ e : Ix α, Eq' t (hh α e) ∧ Sat (RIST α K) Φ (ext w (fun _ => e))
      have hP : IZF.Resp P := fun _ _ et ⟨e, he, s⟩ => ⟨e, eq_trans _ _ _ (eq_symm _ _ et) he, s⟩
      have hy0 : Mem (IZF.sep (hh α a) P) (Vlev α) :=
        hsub _ (hh α a) ⟨a, eq_refl _⟩ (fun s hs => ((IZF.sep_spec (hh α a) P hP s).1 hs).1)
      match hy0 with
      | ⟨b, eb⟩ =>
        have Pe : ∀ e : Ix α, P (hh α e) ↔ Sat (RIST α K) Φ (ext w (fun _ => e)) := fun e =>
          ⟨fun ⟨_, ee, s⟩ => satU_resp α K Φ (ext_sim0 α K w ((sim_const α K).2 (eq_symm _ _ ee))) s,
           fun s => ⟨e, eq_refl _, s⟩⟩
        ⟨fun _ => b, std_const α K b, fun z hz => match hz with
          | ⟨e, he⟩ =>
            have Φz : Sat (RIST α K) Φ (ext w z) ↔ Sat (RIST α K) Φ (ext w (fun _ => e)) :=
              ⟨satU_resp α K Φ (ext_sim0 α K w he), satU_resp α K Φ (ext_sim0 α K w (sim_symm α K he))⟩
            have my : RIST α K 0 [z, fun _ => b] ↔ Mem (hh α e) (hh α b) := mem_std α K he (sim_refl α K _)
            have mx : RIST α K 0 [z, x] ↔ Mem (hh α e) (hh α a) := mem_std α K he ha
            have key : Mem (hh α e) (hh α b) ↔ Mem (hh α e) (hh α a) ∧ Sat (RIST α K) Φ (ext w (fun _ => e)) :=
              ⟨fun h => match (IZF.sep_spec (hh α a) P hP _).1 (mem_resp_right h (eq_symm _ _ eb)) with
                | ⟨h1, h2⟩ => ⟨h1, (Pe e).1 h2⟩,
               fun ⟨h1, h2⟩ => mem_resp_right ((IZF.sep_spec (hh α a) P hP _).2 ⟨h1, (Pe e).2 h2⟩) eb⟩
            ⟨fun h => match key.1 (my.1 h) with
              | ⟨h1, h2⟩ => ⟨mx.2 h1, (eΦ _ z).2 (Φz.2 h2)⟩,
             fun ⟨h1, h2⟩ => my.2 (key.2 ⟨mx.1 h1, Φz.1 ((eΦ _ z).1 h2)⟩)⟩⟩)

/-! ## idealization -/

def mapH : List (Ix α) → List V.{0}
  | [] => []
  | j :: l => hh α j :: mapH l

theorem mem_mapH {t : V.{0}} : (l : List (Ix α)) → (t ∈ mapH α l ↔ ∃ j, j ∈ l ∧ t = hh α j)
  | [] => ⟨(fun m => nomatch m), (fun ⟨_, m, _⟩ => nomatch m)⟩
  | j :: l => ⟨fun m => by
      cases m with
      | head => exact ⟨j, .head _, rfl⟩
      | tail _ m' => exact match (mem_mapH l).1 m' with | ⟨j', h, e⟩ => ⟨j', .tail _ h, e⟩,
    fun ⟨j', h, e⟩ => by
      cases h with
      | head => rw [e]; exact .head _
      | tail _ m' => exact .tail _ ((mem_mapH l).2 ⟨j', m', e⟩)⟩

theorem funion {Q : V.{0} → List (Ix α) → Prop} : (L : List V.{0}) →
    (UF α K).mem (fun i => ∃ t, t ∈ L ∧ Q t i) → ∃ t, t ∈ L ∧ (UF α K).mem (Q t)
  | [], h => ((UF α K).proper ((UF α K).up (fun _ ⟨_, m, _⟩ => nomatch m) h)).elim
  | t :: L, h => ((UF α K).ultra (Q t)).elim (fun ht => ⟨t, .head _, ht⟩) (fun hn =>
      match funion L ((UF α K).up (fun _ hh' => match hh'.2 with
        | ⟨t', m, q⟩ => by
          cases m with
          | head => exact (hh'.1 q).elim
          | tail _ m' => exact ⟨t', m', q⟩) ((UF α K).inter hn h)) with
      | ⟨t', m, q⟩ => ⟨t', .tail _ m, q⟩)

theorem sat_mix2 {φ : Fm} {k : Nat} (hf : FV (k + 2) φ) (w : Nat → Xe α) (c : Nat → Ix α)
    (hc : ∀ n, n < k → Sim α K (w n) (fun _ => c n)) (x y : Xe α) :
    Sat (RIST α K) φ (ext (ext w x) y) ↔ Sat (RIST α K) φ (ext (ext (fun n _ => c n) x) y) :=
  have h1 : ∀ n, Sim α K (ext (ext w x) y n) (ext (ext (wmix α w k c) x) y n) :=
    ext_sim α K (ext_sim α K (wmix_sim α K w k c hc) x) y
  have h2 : ∀ n, n < k + 2 → ext (ext (wmix α w k c) x) y n = ext (ext (fun n _ => c n) x) y n :=
    ext_agreeU (ext_agreeU (wmix_agree α w k c) x) y
  ⟨fun s => sat_agreeU (RIST α K) φ (k + 2) hf h2 (satU_resp α K φ h1 s),
   fun s => satU_resp α K φ (fun n => sim_symm α K (h1 n))
    (sat_agreeU (RIST α K) φ (k + 2) hf (fun n hn => (h2 n hn).symm) s)⟩

theorem uus_lt (k : Nat) : ∀ n, n < k + 2 → up (up Nat.succ) n < k + 3
  | 0, _ => Nat.zero_lt_succ _
  | 1, _ => Nat.succ_lt_succ (Nat.zero_lt_succ _)
  | _ + 2, hn => Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hn))))

/-- ∃x ∀y (y ∈ z → B(y, x)), z = variable 0 -/
def psiI (B : Fm) : Fm := .ex (.all (.imp (m 0 2) (ren (up (up Nat.succ)) B)))

theorem eB_gen {D : Type _} (R : Nat → List D → Prop) (B : Fm) (w : Nat → D) (z x y : D) :
    Sat R (ren (up (up Nat.succ)) B) (ext (ext (ext w z) x) y) ↔ Sat R B (ext (ext w x) y) :=
  (sat_ren R B _ _).trans (sat_ext R B (fun n => match n with
    | 0 => rfl
    | 1 => rfl
    | _ + 2 => rfl))

include e0 in
theorem chainFin (rFin : Refl α FinF) (w : Nat → Xe α) (b : Ix α) :
    Sat (RIST α K) FinF (ext w (fun _ => b)) ↔ Sat RV FinF (ext (fun _ => hh α e0) (hh α b)) :=
  have hf1 : FV 1 FinF := fvB_ok 1 FinF rfl
  have a1 : Sat (RIST α K) FinF (ext w (fun _ => b)) ↔
      Sat (RIST α K) FinF (fun n _ => ext (fun _ => e0) b n) :=
    ⟨sat_agreeU _ FinF 1 hf1 (fun n hn => match n with
      | 0 => rfl
      | _ + 1 => absurd (Nat.lt_of_succ_lt_succ hn) (Nat.not_lt_zero _)),
     sat_agreeU _ FinF 1 hf1 (fun n hn => match n with
      | 0 => rfl
      | _ + 1 => absurd (Nat.lt_of_succ_lt_succ hn) (Nat.not_lt_zero _))⟩
  a1.trans ((los_const α K e0 FinF l0_FinF _).trans ((satI_iff α FinF l0_FinF _).trans
    ((rFin _ (fun n => ⟨ext (fun _ => e0) b n, eq_refl _⟩)).trans
      (sat_ext RV FinF (fun n => match n with
        | 0 => rfl
        | _ + 1 => rfl)))))

include e0 in
theorem ideal_U {B : Fm} {k : Nat} (hl : L0 B) (hf : FV (k + 2) B)
    (hfin : ∀ l : List (Ix α), ∃ b : Ix α, ∀ s, Mem s (hh α b) ↔ ∃ j, j ∈ l ∧ Eq' s (hh α j))
    (rFin : Refl α FinF) (w : Nat → Xe α) : Sat (RIST α K) (idealAx B k) w :=
  guard_intro (RIST α K) k _ w (fun hg =>
    let c := cst α K e0 w k hg
    have hc := cst_sim α K e0 w k hg
    have hlψ : L0 (psiI B) := ⟨l0_m 0 2, l0_ren _ B hl⟩
    have hfψ : FV (k + 1) (psiI B) := ⟨⟨Nat.zero_lt_succ _, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ _)), trivial⟩,
      fv_ren B (uus_lt k) hf⟩
    ⟨fun hL =>
      let bl : List (Ix α) → Ix α := fun l =>
        K.ch (fun b => ∀ s, Mem s (hh α b) ↔ ∃ j, j ∈ l ∧ Eq' s (hh α j)) (hfin l)
      have hbl : ∀ l s, Mem s (hh α (bl l)) ↔ ∃ j, j ∈ l ∧ Eq' s (hh α j) := fun l =>
        K.ch_spec (fun b => ∀ s, Mem s (hh α b) ↔ ∃ j, j ∈ l ∧ Eq' s (hh α j)) (hfin l)
      have fin_l : ∀ l, Sat (RIST α K) FinF (ext w (fun _ => bl l)) := fun l =>
        (chainFin α K e0 rFin w (bl l)).2 (lfin_V ⟨mapH α l, fun s => (hbl l s).trans
          ⟨fun ⟨j, m, e⟩ => ⟨hh α j, (mem_mapH α l).2 ⟨j, m, rfl⟩, e⟩,
           fun ⟨_, mt, e⟩ => match (mem_mapH α l).1 mt with
            | ⟨j, m, et⟩ => ⟨j, m, et ▸ e⟩⟩⟩ _)
      have ex_l : ∀ l, ∃ x : Ix α, ∀ y : Ix α, Mem (hh α y) (hh α (bl l)) → Sat (RI α) B (ext (ext c x) y) :=
        fun l => match hL (fun _ => bl l) (std_const α K _) (fin_l l) with
        | ⟨x, hx⟩ =>
          have s1 : Sat (RIST α K) (psiI B) (ext w (fun _ => bl l)) := ⟨x, hx⟩
          have s2 := (sat_mix α K hfψ w c hc _).1 s1
          have s3 := (los_const α K e0 (psiI B) hlψ (ext c (bl l))).1 ((sat_ext _ (psiI B) (ext_const α c (bl l))).1 s2)
          match s3 with
          | ⟨x', hx'⟩ => ⟨x', fun y hy => (eB_gen (RI α) B c (bl l) x' y).1 (hx' y hy)⟩
      let xs : Xe α := fun l => K.ch (fun x => ∀ y : Ix α, Mem (hh α y) (hh α (bl l)) → Sat (RI α) B (ext (ext c x) y)) (ex_l l)
      have hxs : ∀ l y, Mem (hh α y) (hh α (bl l)) → Sat (RI α) B (ext (ext c (xs l)) y) := fun l =>
        K.ch_spec (fun x => ∀ y : Ix α, Mem (hh α y) (hh α (bl l)) → Sat (RI α) B (ext (ext c x) y)) (ex_l l)
      ⟨xs, fun _ hy => match hy with
        | ⟨e, he⟩ =>
          have t1 : Sat (RIST α K) B (ext (ext (fun n _ => c n) xs) (fun _ => e)) :=
            (los_U α K e0 B hl _).2 ((UF α K).up (fun l (hel : e ∈ l) =>
              (sat_ext (RI α) B (v := ext (ext c (xs l)) e)
                (w := fun n => ext (ext (fun n _ => c n) xs) (fun _ => e) n l) (fun n => match n with
                | 0 => rfl
                | 1 => rfl
                | _ + 2 => rfl)).1 (hxs l e ((hbl l (hh α e)).2 ⟨e, hel, eq_refl _⟩))) (fineU_fine K (Ix α) e))
          satU_resp α K B (ext_sim0 α K _ (sim_symm α K he)) ((sat_mix2 α K hf w c hc xs (fun _ => e)).2 t1)⟩,
     fun ⟨x, hx⟩ z hz hfz => match hz with
      | ⟨a, ha⟩ =>
        have hfa : Sat (RIST α K) FinF (ext w (fun _ => a)) := satU_resp α K FinF (ext_sim0 α K w ha) hfz
        match V_lfin _ ((chainFin α K e0 rFin w a).1 hfa) with
        | ⟨L, hL⟩ => ⟨x, fun y hyz =>
          have m1 : (UF α K).mem (fun i => Mem (hh α (y i)) (hh α a)) :=
            RIST_resp α K 0 [y, z] [y, fun _ => a] ⟨sim_refl α K y, ha, trivial⟩ hyz
          match funion α K L ((UF α K).up (fun _ h => (hL _).1 h) m1) with
          | ⟨t, mt, ht⟩ =>
            have tV : Mem t (Vlev α) := trans_Vlev α (hh α a) t ((hL t).2 ⟨t, mt, eq_refl _⟩) ⟨a, eq_refl _⟩
            match tV with
            | ⟨e, et⟩ =>
              have hy : Std α K y := ⟨e, (UF α K).up (fun _ h => eq_trans _ _ _ h et) ht⟩
              (eB_gen (RIST α K) B w z x y).2 (hx y hy)⟩⟩)

end B



end IST

end Found

#print axioms Found.IST.cst_sim
#print axioms Found.IST.sat_mix
#print axioms Found.IST.internal_U
#print axioms Found.IST.trans_U
#print axioms Found.IST.std_U
#print axioms Found.IST.funion
#print axioms Found.IST.chainFin
#print axioms Found.IST.ideal_U
#print axioms Found.IST.wmix_sim
#print axioms Found.IST.wmix_agree
#print axioms Found.IST.ext_const
#print axioms Found.IST.ext_at'
#print axioms Found.IST.sim_const
#print axioms Found.IST.ext_sim0
#print axioms Found.IST.mem_std
#print axioms Found.IST.mem_mapH
#print axioms Found.IST.sat_mix2
#print axioms Found.IST.uus_lt
#print axioms Found.IST.eB_gen
