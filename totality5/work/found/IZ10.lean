/-
  Shared tool R5, part 5. found/IZ10 — the Lévy–Montague reflection theorem
  inside an arbitrary model of ZF:
  * the stages yₙ (n ∈ ω) of the recursion of found/IZ9 are ordinals,
    increasing, and each bounds the witnesses for parameters from the
    previous level;
  * α = ⋃ₙ yₙ; members of V_α lie in some V_{yₙ}, finitely many in a
    common one, and their witnesses in the next;
  * reflection: for every finite list of L0 formulas there is a nonempty
    level V_α such that, for parameters in V_α, each formula holds
    relativised to V_α iff it holds in the model.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.IZ9
import found.Refl3

namespace Found

namespace IZ

open FO FOCT NBGc RF

variable (M : ZM)

theorem def_Val (S : Step M) (i j : Nat) : Def M (fun v => Val S (v i) (v j)) :=
  def_congr M (fun _ => Iff.rfl) (def_ex M (def_ex M (def_and M (def_Att S 1 0)
    (def_and M (def_mem M (i + 2) 0) (def_InG M 1 (i + 2) (j + 2))))))

theorem val_resp (S : Step M) {b z b' z' : M.D} (eb : Ceq M.R b b') (ez : Ceq M.R z z') (h : Val S b z) : Val S b' z' :=
  def_resp M (def_Val M S 0 1) (v := tri b z b) (w := tri b' z' b') (fun n => match n with
    | 0 => eb
    | 1 => ez
    | 2 => eb
    | _ + 3 => eb) h

theorem wbl_get {ψ : Fm} : {Ψ : List Fm} → ψ ∈ Ψ → ∀ {Y w : M.D}, WBL M Ψ Y w → WBv M ψ (bound ψ) Y w
  | _ :: _, .head _, _, _, h => h.1
  | _ :: _, .tail _ m, _, _, h => wbl_get m h.2

theorem witG_of {D : Type} (R : Nat → List D → Prop) (C : D → Prop) : (φ : Fm) →
    (∀ ψ, ψ ∈ qb φ → HasWG R C ψ) → WitG R C φ
  | .atom _ _, _ => trivial
  | .bot, _ => trivial
  | .conj a b, h => ⟨witG_of R C a (fun ψ m => h ψ (mem_lapp_l _ m)), witG_of R C b (fun ψ m => h ψ (mem_lapp_r _ m))⟩
  | .disj a b, h => ⟨witG_of R C a (fun ψ m => h ψ (mem_lapp_l _ m)), witG_of R C b (fun ψ m => h ψ (mem_lapp_r _ m))⟩
  | .imp a b, h => ⟨witG_of R C a (fun ψ m => h ψ (mem_lapp_l _ m)), witG_of R C b (fun ψ m => h ψ (mem_lapp_r _ m))⟩
  | .all a, h => ⟨witG_of R C a (fun ψ m => h ψ (.tail _ m)), h _ (.head _)⟩
  | .ex a, h => ⟨witG_of R C a (fun ψ m => h ψ (.tail _ m)), h _ (.head _)⟩

section R

variable (K : CP.Classical') (Ψ : List Fm) (hΨ : L0L' Ψ)

theorem stage_ord {n y : M.D} (h : Val (stepS M Ψ hΨ K) n y) : Ord M y :=
  match h with
  | ⟨_, _, hat, hnd, hy⟩ => (hat.2.2.2.2 n y hnd hy).1.1

/-- earlier stages are included, and bound the witnesses of their levels -/
theorem stage_step {n m yn ym : M.D} (hnm : In M n m) (hn : Val (stepS M Ψ hΨ K) n yn)
    (hm : Val (stepS M Ψ hΨ K) m ym) :
    (∀ t, In M t yn → In M t ym) ∧ ∃ yu, Vl M yn yu ∧ WBL M Ψ yu ym :=
  match hm with
  | ⟨g, d, hat, hmd, hy⟩ =>
    have hq := (hat.2.2.2.2 m ym hmd hy).1
    have hnd : In M n d := hat.1.1 m n hmd hnm
    match hat.2.1 n hnd with
    | ⟨u, hu⟩ =>
      have e : Ceq M.R u yn := val_uniq (stepS M Ψ hΨ K) K ⟨g, d, hat, hnd, hu⟩ hn
      have hou : Ord M u := stage_ord M K Ψ hΨ ⟨g, d, hat, hnd, hu⟩
      match hq.2 n hnm u hu hou with
      | ⟨hs, yu, hyu, hwb⟩ => ⟨fun t ht => hs t ((e t).2 ht), yu, vl_resp M e (ceq_refl M.R yu) hyu, hwb⟩

end R

theorem mem_lapp_inv {x : Fm} : (l : List Fm) → {k : List Fm} → x ∈ lapp l k → x ∈ l ∨ x ∈ k
  | [], _, m => .inr m
  | _ :: l, _, m => by
    cases m with
    | head => exact .inl (.head _)
    | tail _ m' => exact (mem_lapp_inv l m').elim (fun h => .inl (.tail _ h)) .inr

theorem mem_qbL_inv {ψ : Fm} : (Φ : List Fm) → ψ ∈ qbL Φ → ∃ φ, φ ∈ Φ ∧ ψ ∈ qb φ
  | [], m => nomatch m
  | φ :: Φ, m => (mem_lapp_inv (qb φ) m).elim (fun h => ⟨φ, .head _, h⟩)
      (fun h => match mem_qbL_inv Φ h with | ⟨φ', h1, h2⟩ => ⟨φ', .tail _ h1, h2⟩)

/-- the reflection theorem inside a model of ZF -/
theorem reflection_D (K : CP.Classical') (Φ : List Fm) (hΦ : ∀ φ, φ ∈ Φ → L0 φ) :
    ∃ α yα, Ord M α ∧ Vl M α yα ∧ (∃ e, In M e yα) ∧ ∀ φ, φ ∈ Φ → ∀ v : Nat → M.D,
      (∀ n, In M (v n) yα) → (SatG M.R (fun x => In M x yα) φ v ↔ Sat M.R φ v) := by
  have hΨ : L0L' (.imp .bot .bot :: qbL Φ) := fun ψ m => by
    cases m with
    | head => exact ⟨trivial, trivial⟩
    | tail _ m' => exact match mem_qbL_inv Φ m' with
      | ⟨φ, hφ, hm⟩ => qb_l0 φ (hΦ φ hφ) ψ hm
  let S := stepS M (.imp .bot .bot :: qbL Φ) hΨ K
  match omega_exists M with
  | ⟨w, hInd, hmin⟩ =>
    have hwo : Ord M w := omega_ord M hInd hmin
    have hval : ∀ n, In M n w → ∃ y, Val S n y := fun n hn => val_exists S K (ord_mem M hwo hn)
    match repl M (def_Val M S 0 1) (fun _ => M.d0) w (fun _ _ z z' h1 h2 => val_uniq S K h1 h2) with
    | ⟨Ys, hYs⟩ =>
      have hYo : ∀ y, In M y Ys → Ord M y := fun y hy => match (hYs y).1 hy with
        | ⟨_, _, hv⟩ => stage_ord M K _ hΨ hv
      match union_ex M Ys with
      | ⟨α, hα⟩ =>
        have hαo : Ord M α := ord_union M hYo hα
        match vl_exists M K hαo with
        | ⟨yα, hyα⟩ =>
          have toα : ∀ {n y yl}, In M n w → Val S n y → Vl M y yl → ∀ t, In M t yl → In M t yα :=
            fun {n y yl} hn hv hyl => vl_mono' M K hαo (stage_ord M K _ hΨ hv) hyα hyl
              (fun t ht => (hα t).2 ⟨y, (hYs y).2 ⟨n, hn, hv⟩, ht⟩)
          have memstage : ∀ x, In M x yα → ∃ n y yn, In M n w ∧ Val S n y ∧ Vl M y yn ∧ In M x yn :=
            fun x hx => match (vl_mem M K hyα x).1 hx with
              | ⟨c, hc, u, hu, hs⟩ => match (hα c).1 hc with
                | ⟨y, hy, hcy⟩ => match (hYs y).1 hy with
                  | ⟨n, hn, hv⟩ => match vl_exists M K (stage_ord M K _ hΨ hv) with
                    | ⟨yn, hyn⟩ => ⟨n, y, yn, hn, hv, hyn, (vl_mem M K hyn x).2 ⟨c, hcy, u, hu, hs⟩⟩
          have common : ∀ (k : Nat) (v : Nat → M.D), (∀ i, i < k → In M (v i) yα) →
              ∃ N y yN, In M N w ∧ Val S N y ∧ Vl M y yN ∧ ∀ i, i < k → In M (v i) yN := by
            intro k
            induction k with
            | zero =>
              intro v _
              match hInd.1 with
              | ⟨e, he, _⟩ => match hval e he with
                | ⟨y, hy⟩ => match vl_exists M K (stage_ord M K _ hΨ hy) with
                  | ⟨yN, hyN⟩ => exact ⟨e, y, yN, he, hy, hyN, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
            | succ k ih =>
              intro v hv
              match ih v (fun i hi => hv i (Nat.lt_succ_of_lt hi)), memstage (v k) (hv k (Nat.lt_succ_self k)) with
              | ⟨N1, y1, l1, hN1, hv1, hl1, hin1⟩, ⟨n, y, yn, hn, hvn, hyn, hk⟩ =>
                have o1 : Ord M N1 := ord_mem M hwo hN1
                have on : Ord M n := ord_mem M hwo hn
                have last : ∀ i, i < k + 1 → i < k ∨ i = k := fun i hi =>
                  (Nat.lt_or_ge i k).elim .inl (fun hge => .inr (Nat.le_antisymm (Nat.le_of_lt_succ hi) hge))
                match ord_cmp M K o1 on with
                | .inl h =>
                  have sub := vl_mono' M K (stage_ord M K _ hΨ hvn) (stage_ord M K _ hΨ hv1) hyn hl1
                    (stage_step M K _ hΨ h hv1 hvn).1
                  exact ⟨n, y, yn, hn, hvn, hyn, fun i hi => (last i hi).elim (fun h' => sub _ (hin1 i h'))
                    (fun e => e ▸ hk)⟩
                | .inr (.inl e) =>
                  have ey : Ceq M.R y y1 := val_uniq S K hvn (val_resp M S e (ceq_refl M.R y1) hv1)
                  have el : Ceq M.R yn l1 := vl_uniq M K (vl_resp M ey (ceq_refl M.R yn) hyn) hl1
                  exact ⟨N1, y1, l1, hN1, hv1, hl1, fun i hi => (last i hi).elim (fun h' => hin1 i h')
                    (fun e' => e' ▸ (el _).1 hk)⟩
                | .inr (.inr h) =>
                  have sub := vl_mono' M K (stage_ord M K _ hΨ hv1) (stage_ord M K _ hΨ hvn) hl1 hyn
                    (stage_step M K _ hΨ h hvn hv1).1
                  exact ⟨N1, y1, l1, hN1, hv1, hl1, fun i hi => (last i hi).elim (fun h' => hin1 i h')
                    (fun e => e ▸ sub _ hk)⟩
          -- witnesses in the next stage
          have hW' : ∀ ψ, ψ ∈ (.imp .bot .bot :: qbL Φ) → ∀ v : Nat → M.D, (∀ i, i < bound ψ → In M (v i) yα) →
              (∃ d, Sat M.R ψ (ext v d)) → ∃ d, In M d yα ∧ Sat M.R ψ (ext v d) := fun ψ hψ v hv hex =>
            match common (bound ψ) v hv with
            | ⟨N, y, yN, hN, hvN, hyN, hin⟩ => match hInd.2 N hN with
              | ⟨N', hN', hs'⟩ => match hval N' hN' with
                | ⟨y', hv'⟩ =>
                  match stage_step M K _ hΨ ((hs' N).2 (.inr (ceq_refl M.R N))) hvN hv' with
                  | ⟨_, yu, hyu, hwb⟩ =>
                    have eu : Ceq M.R yN yu := vl_uniq M K hyN hyu
                    match wbv_meta M ψ (bound ψ) (fv_b ψ) (wbl_get M hψ hwb) v
                        (fun i hi => (eu _).1 (hin i hi)) hex with
                    | ⟨d, ⟨yw, hyw, hd⟩, hsd⟩ => ⟨d, toα hN' hv' hyw d hd, hsd⟩
          have hW : ∀ ψ, ψ ∈ (.imp .bot .bot :: qbL Φ) → HasWG M.R (fun x => In M x yα) ψ :=
            fun ψ hψ v hv hex => hW' ψ hψ v (fun i _ => hv i) hex
          have nonempty : ∃ e, In M e yα :=
            match hW' (.imp .bot .bot) (.head _) (fun _ => M.d0) (fun i hi => absurd hi (Nat.not_lt_zero i))
                ⟨M.d0, fun h => h⟩ with
            | ⟨d, hd, _⟩ => ⟨d, hd⟩
          exact ⟨α, yα, hαo, hyα, nonempty, fun φ hφ v hv =>
            tvG M.R (fun x => In M x yα) K φ (witG_of M.R _ φ (fun ψ m => hW ψ (.tail _ (mem_qbL hφ m)))) v hv⟩

end IZ

end Found

#print axioms Found.IZ.stage_step
#print axioms Found.IZ.reflection_D
#print axioms Found.IZ.def_Val
#print axioms Found.IZ.val_resp
#print axioms Found.IZ.wbl_get
#print axioms Found.IZ.witG_of
#print axioms Found.IZ.stage_ord
#print axioms Found.IZ.mem_lapp_inv
#print axioms Found.IZ.mem_qbL_inv
