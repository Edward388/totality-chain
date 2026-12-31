/-
  T178, realization, part 3. found/Realz3 — Artemov's realization theorem
  S4 → LP and the forgetful projection LP → S4:
  * the realization with parameter P: every negative □ becomes x:· (one
    variable x), every positive □ becomes P:· ;
  * a cut-free S4 sequent Γ ⇒ Δ is realized when LP derives ⊥ from the
    realized Γ and the negations of the realized Δ;
  * by induction on cut-free derivations, with a provisional variable u
    inside P: at each □R the premise is lifted to a u-free polynomial t, and
    u is replaced by t + u (substitution keeps all derivations), so the
    positive term keeps every lifted t as a summand;
  * realization theorem: every S4 theorem A has a realization A^r provable
    in LP; forgetful projection: every LP theorem forgets to an S4 theorem;
    hence S4 ⊢ A iff some realization of A is an LP theorem.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Realz2

namespace Found

namespace RZ

/-! ## the realization -/

mutual
def rp (P : JT) : MF → JF
  | .atom n => .atom n
  | .bot => .bot
  | .imp a b => .imp (rn P a) (rp P b)
  | .box a => .pf P (rp P a)
def rn (P : JT) : MF → JF
  | .atom n => .atom n
  | .bot => .bot
  | .imp a b => .imp (rp P a) (rn P b)
  | .box a => .pf (.var 0) (rn P a)
end

theorem sub_r (s P : JT) : (A : MF) → fsub s (rp P A) = rp (tsub s P) A ∧ fsub s (rn P A) = rn (tsub s P) A
  | .atom _ => ⟨rfl, rfl⟩
  | .bot => ⟨rfl, rfl⟩
  | .imp a b => by
    refine ⟨?_, ?_⟩
    · show JF.imp (fsub s (rn P a)) (fsub s (rp P b)) = JF.imp (rn (tsub s P) a) (rp (tsub s P) b)
      rw [(sub_r s P a).2, (sub_r s P b).1]
    · show JF.imp (fsub s (rp P a)) (fsub s (rn P b)) = JF.imp (rp (tsub s P) a) (rn (tsub s P) b)
      rw [(sub_r s P a).1, (sub_r s P b).2]
  | .box a => by
    refine ⟨?_, ?_⟩
    · show JF.pf (tsub s P) (fsub s (rp P a)) = JF.pf (tsub s P) (rp (tsub s P) a)
      rw [(sub_r s P a).1]
    · show JF.pf (.var 0) (fsub s (rn P a)) = JF.pf (.var 0) (rn (tsub s P) a)
      rw [(sub_r s P a).2]

def RN (P : JT) : List MF → List JF
  | [] => []
  | a :: l => rn P a :: RN P l

def NP (P : JT) : List MF → List JF
  | [] => []
  | a :: l => jneg (rp P a) :: NP P l

def japp : List JF → List JF → List JF
  | [], k => k
  | a :: l, k => a :: japp l k

/-- the hypotheses realizing a sequent -/
def hl (P : JT) (Γ Δ : List MF) : List JF := japp (RN P Γ) (NP P Δ)

theorem mem_japp_l {x : JF} : {l : List JF} → (k : List JF) → x ∈ l → x ∈ japp l k
  | _ :: _, _, .head _ => .head _
  | _ :: _, k, .tail _ m => .tail _ (mem_japp_l k m)

theorem mem_japp_r {x : JF} : (l : List JF) → {k : List JF} → x ∈ k → x ∈ japp l k
  | [], _, m => m
  | _ :: l, _, m => .tail _ (mem_japp_r l m)

theorem mem_japp_inv {x : JF} : (l : List JF) → {k : List JF} → x ∈ japp l k → x ∈ l ∨ x ∈ k
  | [], _, m => .inr m
  | _ :: l, _, m => by
    cases m with
    | head => exact .inl (.head _)
    | tail _ m' => exact (mem_japp_inv l m').elim (fun h => .inl (.tail _ h)) .inr

theorem mem_RN (P : JT) {a : MF} : {Γ : List MF} → a ∈ Γ → rn P a ∈ RN P Γ
  | _ :: _, .head _ => .head _
  | _ :: _, .tail _ m => .tail _ (mem_RN P m)

theorem mem_NP (P : JT) {a : MF} : {Δ : List MF} → a ∈ Δ → jneg (rp P a) ∈ NP P Δ
  | _ :: _, .head _ => .head _
  | _ :: _, .tail _ m => .tail _ (mem_NP P m)

theorem RN_inv (P : JT) {x : JF} : (Γ : List MF) → x ∈ RN P Γ → ∃ a, a ∈ Γ ∧ x = rn P a
  | [], m => nomatch m
  | b :: l, m => by
    cases m with
    | head => exact ⟨b, .head _, rfl⟩
    | tail _ m' => exact match RN_inv P l m' with | ⟨a, h, e⟩ => ⟨a, .tail _ h, e⟩

theorem mapF_japp (s : JT) : (l k : List JF) → mapF s (japp l k) = japp (mapF s l) (mapF s k)
  | [], _ => rfl
  | _ :: l, k => congrArg (List.cons _) (mapF_japp s l k)

theorem mapF_RN (s P : JT) : (Γ : List MF) → mapF s (RN P Γ) = RN (tsub s P) Γ
  | [] => rfl
  | a :: l => by
    show fsub s (rn P a) :: mapF s (RN P l) = rn (tsub s P) a :: RN (tsub s P) l
    rw [(sub_r s P a).2, mapF_RN s P l]

theorem mapF_NP (s P : JT) : (Δ : List MF) → mapF s (NP P Δ) = NP (tsub s P) Δ
  | [] => rfl
  | a :: l => by
    show JF.imp (fsub s (rp P a)) .bot :: mapF s (NP P l) = JF.imp (rp (tsub s P) a) .bot :: NP (tsub s P) l
    rw [(sub_r s P a).1, mapF_NP s P l]

theorem mapF_hl (s P : JT) (Γ Δ : List MF) : mapF s (hl P Γ Δ) = hl (tsub s P) Γ Δ := by
  unfold hl
  rw [mapF_japp, mapF_RN, mapF_NP]

theorem hl_sub {P : JT} {Γ Γ' Δ Δ' : List MF} (s1 : Sub Γ Γ') (s2 : Sub Δ Δ') : JSub (hl P Γ Δ) (hl P Γ' Δ') :=
  fun x m => (mem_japp_inv _ m).elim
    (fun h => match RN_inv P _ h with
      | ⟨a, ha, e⟩ => e ▸ mem_japp_l _ (mem_RN P (s1 _ ha)))
    (fun h => mem_japp_r _ (nps _ h s2))
where
  nps {x : JF} : (Δ0 : List MF) → x ∈ NP P Δ0 → Sub Δ0 Δ' → x ∈ NP P Δ'
    | [], m, _ => nomatch m
    | _ :: l, m, s => by
      cases m with
      | head => exact mem_NP P (s _ (.head _))
      | tail _ m' => exact nps l m' (fun y my => s y (.tail _ my))

def U : JT := .var 1

theorem tsub_U (t : JT) : tsub t U = t := rfl

theorem tsub_by_U : (t : JT) → tsub U t = t
  | .var 1 => rfl
  | .var 0 => rfl
  | .var (_ + 2) => rfl
  | .cst _ => rfl
  | .app a b => by show JT.app _ _ = _; rw [tsub_by_U a, tsub_by_U b]
  | .sum a b => by show JT.sum _ _ = _; rw [tsub_by_U a, tsub_by_U b]
  | .bang a => by show JT.bang _ = _; rw [tsub_by_U a]

/-- realized by the positive term P' -/
def Rz (P' : JT) (Γ Δ : List MF) : Prop := Der (hl P' Γ Δ) .bot

theorem rz_sub (s : JT) {P' : JT} {Γ Δ : List MF} (h : Rz P' Γ Δ) : Rz (tsub s P') Γ Δ := by
  have := der_sub s h
  rw [mapF_hl] at this
  exact this

theorem xhyp_bx (P : JT) (Γ : List MF) : XHyp (RN P (bx Γ)) := fun h m =>
  match RN_inv P _ m with
  | ⟨a, ha, e⟩ => match bx_mem Γ ha with
    | ⟨_, c, ec⟩ => by subst ec; exact ⟨rn P c, e⟩

/-- the realization of cut-free derivations -/
theorem realize {Γ Δ : List MF} (d : G Γ Δ) : ∀ P : JT, Smd U P → ∃ Q, Smd U Q ∧ Rz (tsub Q P) Γ Δ := by
  induction d with
  | @ax Γ Δ n h1 h2 =>
    intro P _
    exact ⟨U, .self, .mp (.hyp (mem_japp_r _ (mem_NP _ h2))) (.hyp (mem_japp_l _ (mem_RN _ h1)))⟩
  | botL h =>
    intro P _
    exact ⟨U, .self, .hyp (mem_japp_l _ (mem_RN _ h))⟩
  | @impL Γ Δ a b h _ _ ih1 ih2 =>
    intro P hP
    match ih1 P hP with
    | ⟨Q1, hQ1, r1⟩ =>
      match ih2 (tsub Q1 P) (smd_trans hQ1 (smd_sub Q1 hP)) with
      | ⟨Q2, hQ2, r2⟩ =>
        refine ⟨tsub Q2 Q1, smd_trans hQ2 (smd_sub Q2 hQ1), ?_⟩
        rw [← tsub_tsub]
        have r1' := rz_sub Q2 r1
        -- H ⊢ rp a, from H, ¬ rp a ⊢ ⊥
        have da : Der (hl (tsub Q2 (tsub Q1 P)) Γ Δ) (rp (tsub Q2 (tsub Q1 P)) a) :=
          by_contra (der_weak r1' (fun x (m : x ∈ hl (tsub Q2 (tsub Q1 P)) Γ (a :: Δ)) => (mem_japp_inv _ m).elim
            (fun h => .tail _ (mem_japp_l _ h))
            (fun h => by
              cases h with
              | head => exact .head _
              | tail _ m' => exact .tail _ (mem_japp_r _ m'))))
        have db : Der (hl (tsub Q2 (tsub Q1 P)) Γ Δ) (.imp (rn (tsub Q2 (tsub Q1 P)) b) .bot) := deduction r2
        exact .mp db (.mp (.hyp (mem_japp_l _ (mem_RN _ h))) da)
  | @impR Γ Δ a b h _ ih =>
    intro P hP
    match ih P hP with
    | ⟨Q, hQ, r⟩ =>
      refine ⟨Q, hQ, ?_⟩
      have js : JSub (hl (tsub Q P) (a :: Γ) (b :: Δ))
          (jneg (rp (tsub Q P) b) :: rn (tsub Q P) a :: hl (tsub Q P) Γ Δ) := by
        intro x m
        cases m with
        | head => exact .tail _ (.head _)
        | tail _ m' =>
          cases mem_japp_inv _ m' with
          | inl h1 => exact .tail _ (.tail _ (mem_japp_l _ h1))
          | inr h2 =>
            cases h2 with
            | head => exact .head _
            | tail _ m'' => exact .tail _ (.tail _ (mem_japp_r _ m''))
      have d1 : Der (rn (tsub Q P) a :: hl (tsub Q P) Γ Δ) (rp (tsub Q P) b) := by_contra (der_weak r js)
      exact .mp (.hyp (mem_japp_r _ (mem_NP _ h))) (deduction d1)
  | @boxL Γ Δ a h _ ih =>
    intro P hP
    match ih P hP with
    | ⟨Q, hQ, r⟩ =>
      refine ⟨Q, hQ, ?_⟩
      have hb : JF.pf (.var 0) (rn (tsub Q P) a) ∈ hl (tsub Q P) Γ Δ := mem_japp_l _ (mem_RN _ h)
      exact .mp (deduction r) (.mp (.ax (.refl _ _)) (.hyp hb))
  | @boxR Γ Δ a h _ ih =>
    intro P hP
    match ih P hP with
    | ⟨Q', hQ', r⟩ =>
      -- RN (bx Γ) ⊢ rp a
      have d0 : Der (RN (tsub Q' P) (bx Γ)) (rp (tsub Q' P) a) :=
        by_contra (der_weak r (fun x (m : x ∈ hl (tsub Q' P) (bx Γ) [a]) => (mem_japp_inv _ m).elim
          (fun h => .tail _ h)
          (fun h => by
            cases h with
            | head => exact .head _
            | tail _ m' => exact nomatch m')))
      match lifting (xhyp_bx _ Γ) d0 with
      | ⟨t, ht, dt⟩ =>
        let s : JT := .sum t U
        have hPs : Smd t (tsub s (tsub Q' P)) :=
          smd_trans (.l U .self) (smd_sub s (smd_trans hQ' (smd_sub Q' hP)))
        refine ⟨tsub s Q', smd_trans (.r t .self) (smd_sub s hQ'), ?_⟩
        rw [← tsub_tsub]
        have dt' := der_sub s dt
        rw [mapF_RN] at dt'
        have e : fsub s (JF.pf t (rp (tsub Q' P) a)) = JF.pf t (rp (tsub s (tsub Q' P)) a) := by
          show JF.pf (tsub s t) (fsub s (rp (tsub Q' P) a)) = _
          rw [tsub_ufree s t ht, (sub_r s _ a).1]
        rw [e] at dt'
        have dP := Der.mp (smd_der hPs _ _) dt'
        exact .mp (.hyp (mem_japp_r _ (mem_NP _ h)))
          (der_weak dP (fun x m => match RN_inv _ _ m with
            | ⟨c, hc, ec⟩ => ec ▸ mem_japp_l _ (mem_RN _ (bx_sub Γ _ hc))))

/-! ## the realization theorem and the forgetful projection -/

/-- Artemov's realization theorem: every S4 theorem has a realization that is an LP theorem
  (negative boxes realized by the variable x, positive boxes by one polynomial) -/
theorem realization {A : MF} (h : HS4 A) : ∃ P, Der [] (rp P A) :=
  match realize (hs4_g h) U .self with
  | ⟨Q, _, r⟩ => ⟨tsub Q U, by_contra r⟩

def forget : JF → MF
  | .atom n => .atom n
  | .bot => .bot
  | .imp a b => .imp (forget a) (forget b)
  | .pf _ a => .box (forget a)

theorem forget_r (P : JT) : (A : MF) → forget (rp P A) = A ∧ forget (rn P A) = A
  | .atom _ => ⟨rfl, rfl⟩
  | .bot => ⟨rfl, rfl⟩
  | .imp a b => by
    refine ⟨?_, ?_⟩
    · show MF.imp (forget (rn P a)) (forget (rp P b)) = _
      rw [(forget_r P a).2, (forget_r P b).1]
    · show MF.imp (forget (rp P a)) (forget (rn P b)) = _
      rw [(forget_r P a).1, (forget_r P b).2]
  | .box a => by
    refine ⟨?_, ?_⟩
    · show MF.box (forget (rp P a)) = _
      rw [(forget_r P a).1]
    · show MF.box (forget (rn P a)) = _
      rw [(forget_r P a).2]

theorem hs4_id (a : MF) : HS4 (.imp a a) := .mp (.mp (.s a (.imp a a) a) (.k a (.imp a a))) (.k a a)

theorem lax_forget {φ : JF} (h : LAx φ) : HS4 (forget φ) := by
  cases h with
  | k => exact .k _ _
  | s => exact .s _ _ _
  | dne => exact .dne _
  | app => exact .kb _ _
  | sumL => exact hs4_id _
  | sumR => exact hs4_id _
  | refl => exact .t _
  | chk => exact .four _

/-- the forgetful projection: LP theorems forget to S4 theorems -/
theorem der_forget {φ : JF} (d : Der [] φ) : HS4 (forget φ) := by
  induction d with
  | hyp m => exact nomatch m
  | ax h => exact lax_forget h
  | cn _ h => exact .nec (lax_forget h)
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2

/-- S4 is the forgetful projection of LP -/
theorem s4_iff_lp (A : MF) : HS4 A ↔ ∃ P, Der [] (rp P A) :=
  ⟨realization, fun ⟨P, d⟩ => (forget_r P A).1 ▸ der_forget d⟩

end RZ

end Found

#print axioms Found.RZ.sub_r
#print axioms Found.RZ.hl_sub
#print axioms Found.RZ.mapF_hl
#print axioms Found.RZ.rz_sub
#print axioms Found.RZ.realize
#print axioms Found.RZ.realization
#print axioms Found.RZ.forget_r
#print axioms Found.RZ.der_forget
#print axioms Found.RZ.s4_iff_lp
#print axioms Found.RZ.mem_japp_l
#print axioms Found.RZ.mem_japp_r
#print axioms Found.RZ.mem_japp_inv
#print axioms Found.RZ.mem_RN
#print axioms Found.RZ.mem_NP
#print axioms Found.RZ.RN_inv
#print axioms Found.RZ.mapF_japp
#print axioms Found.RZ.mapF_RN
#print axioms Found.RZ.mapF_NP
#print axioms Found.RZ.tsub_U
#print axioms Found.RZ.tsub_by_U
#print axioms Found.RZ.xhyp_bx
#print axioms Found.RZ.hs4_id
#print axioms Found.RZ.lax_forget
