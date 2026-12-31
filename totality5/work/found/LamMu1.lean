/-
  Line λ → μ, part 1. found/LamMu1 — λ-terms as plain de Bruijn trees Tm
  (indices as numbers) with shifting shN, substitution suN and complete
  development cdN; the erasure er from the well-scoped terms of found/Lambda
  is injective and commutes: er (ren …) = shN, er (inst t u) = suN 0, er (cd t)
  = cdN (er t), er (church k) = churchN k.  Takahashi's argument from the
  triangle lemma: a reduction t →β* u gives u ⇒* cd^d t, so if t reduces to
  a Church numeral then cd^d t is that numeral for some d (cd_reaches), and by
  Church–Rosser no other numeral is reached (numeral_unique).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.ChurchTuring3
import found.RegComp1

namespace Found

namespace LM

open UL RC

inductive Tm where
  | var : Nat → Tm
  | lam : Tm → Tm
  | app : Tm → Tm → Tm

def vi : {n : List Unit} → V n → Nat
  | _, .z => 0
  | _, .s v => vi v + 1

def er : {n : List Unit} → T n → Tm
  | _, .var v => .var (vi v)
  | _, .app a b => .app (er a) (er b)
  | _, .lam t => .lam (er t)

/-- add k to the indices ≥ c -/
def shf (k c i : Nat) : Nat := cond (Nat.blt i c) i (i + k)

def shN (k : Nat) : Nat → Tm → Tm
  | c, .var i => .var (shf k c i)
  | c, .lam b => .lam (shN k (c + 1) b)
  | c, .app a b => .app (shN k c a) (shN k c b)

def vcase (i k : Nat) (u : Tm) : Tm := cond (Nat.blt i k) (.var i) (cond (bq i k) (shN k 0 u) (.var (i - 1)))

def suN (u : Tm) : Nat → Tm → Tm
  | k, .var i => vcase i k u
  | k, .lam b => .lam (suN u (k + 1) b)
  | k, .app a b => .app (suN u k a) (suN u k b)

def cdN : Tm → Tm
  | .var i => .var i
  | .lam b => .lam (cdN b)
  | .app (.lam b) u => suN (cdN u) 0 (cdN b)
  | .app (.var i) u => .app (.var i) (cdN u)
  | .app (.app a b) u => .app (cdN (.app a b)) (cdN u)

def iterN : Nat → Tm
  | 0 => .var 0
  | k + 1 => .app (.var 1) (iterN k)

def churchN (k : Nat) : Tm := .lam (.lam (iterN k))

theorem cg2 {α β γ : Type} (f : α → β → γ) {a a' : α} {b b' : β} (h1 : a = a') (h2 : b = b') : f a b = f a' b' := by
  rw [h1, h2]

/-! ## comparisons -/

theorem blt_t {i k : Nat} (h : i < k) : Nat.blt i k = true := Nat.ble_eq_true_of_le h

theorem blt_f {i k : Nat} (h : k ≤ i) : Nat.blt i k = false := by
  cases e : Nat.blt i k with
  | false => rfl
  | true => exact absurd (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true e) h) (Nat.lt_irrefl _)

theorem shf_lt {k c i : Nat} (h : i < c) : shf k c i = i := by unfold shf; rw [blt_t h]; rfl
theorem shf_ge {k c i : Nat} (h : c ≤ i) : shf k c i = i + k := by unfold shf; rw [blt_f h]; rfl

theorem vc_lt {i k : Nat} (u : Tm) (h : i < k) : vcase i k u = .var i := by unfold vcase; rw [blt_t h]; rfl
theorem vc_eq (k : Nat) (u : Tm) : vcase k k u = shN k 0 u := by
  unfold vcase; rw [blt_f (Nat.le_refl k), bq_self]; rfl
theorem vc_gt {i k : Nat} (u : Tm) (h : k < i) : vcase i k u = .var (i - 1) := by
  unfold vcase; rw [blt_f (Nat.le_of_lt h), bq_ne i k (fun e => Nat.lt_irrefl _ (e ▸ h))]; rfl

/-! ## erasure and renaming / substitution -/

theorem er_ren {m : List Unit} (t : T m) : ∀ {n : List Unit} (r : V m → V n) (k c : Nat),
    (∀ v, vi (r v) = shf k c (vi v)) → er (ren r t) = shN k c (er t) := by
  induction t with
  | var v => intro n r k c h; exact congrArg Tm.var (h v)
  | app a b iha ihb => intro n r k c h; exact cg2 Tm.app (iha r k c h) (ihb r k c h)
  | lam t ih =>
    intro n r k c h
    refine congrArg Tm.lam (ih (lift r) k (c + 1) (fun v => ?_))
    cases v with
    | z => exact (shf_lt (Nat.succ_pos c)).symm
    | s v =>
      show vi (r v) + 1 = shf k (c + 1) (vi v + 1)
      rw [h v]
      cases Nat.lt_or_ge (vi v) c with
      | inl hl => rw [shf_lt hl, shf_lt (Nat.succ_lt_succ hl)]
      | inr hg => rw [shf_ge hg, shf_ge (Nat.succ_le_succ hg), Nat.add_right_comm]

theorem sh_zero : (t : Tm) → (c : Nat) → shN 0 c t = t
  | .var i, c => by
    show Tm.var (shf 0 c i) = _
    cases Nat.lt_or_ge i c with
    | inl hl => rw [shf_lt hl]
    | inr hg => rw [shf_ge hg]; rfl
  | .lam b, c => congrArg Tm.lam (sh_zero b (c + 1))
  | .app a b, c => cg2 Tm.app (sh_zero a c) (sh_zero b c)

theorem sh_sh : (t : Tm) → (k c : Nat) → shN 1 c (shN k c t) = shN (k + 1) c t
  | .var i, k, c => by
    show Tm.var (shf 1 c (shf k c i)) = Tm.var (shf (k + 1) c i)
    cases Nat.lt_or_ge i c with
    | inl hl => rw [shf_lt hl, shf_lt hl, shf_lt hl]
    | inr hg => rw [shf_ge hg, shf_ge hg, shf_ge (Nat.le_trans hg (Nat.le_add_right i k)), Nat.add_assoc]
  | .lam b, k, c => congrArg Tm.lam (sh_sh b k (c + 1))
  | .app a b, k, c => cg2 Tm.app (sh_sh a k c) (sh_sh b k c)

theorem vi_s {n : List Unit} (v : V n) : vi (V.s v) = shf 1 0 (vi v) := (shf_ge (Nat.zero_le _)).symm

theorem er_sub {m : List Unit} (t : T m) : ∀ (n : List Unit) (σ : V m → T n) (k : Nat) (U : Tm),
    (∀ v, er (σ v) = vcase (vi v) k U) → er (sub σ t) = suN U k (er t) := by
  induction t with
  | var v => intro n σ k U h; exact h v
  | app a b iha ihb => intro n σ k U h; exact cg2 Tm.app (iha n σ k U h) (ihb n σ k U h)
  | lam t ih =>
    intro n σ k U h
    refine congrArg Tm.lam (ih _ (liftS σ) (k + 1) U (fun v => ?_))
    cases v with
    | z => exact (vc_lt U (Nat.succ_pos k)).symm
    | s v =>
      show er (ren V.s (σ v)) = vcase (vi v + 1) (k + 1) U
      rw [er_ren (σ v) V.s 1 0 vi_s, h v]
      cases Nat.lt_or_ge (vi v) k with
      | inl hl =>
        rw [vc_lt U hl, vc_lt U (Nat.succ_lt_succ hl)]
        show Tm.var (shf 1 0 (vi v)) = _
        rw [shf_ge (Nat.zero_le _)]
      | inr hg =>
        cases le_cases' hg with
        | inl e => rw [← e, vc_eq, vc_eq, sh_sh]
        | inr hl =>
          rw [vc_gt U hl, vc_gt U (Nat.succ_lt_succ hl)]
          show Tm.var (shf 1 0 (vi v - 1)) = _
          rw [shf_ge (Nat.zero_le _)]
          obtain ⟨j, hj⟩ : ∃ j, vi v = j + 1 := match vi v, hl with
            | j + 1, _ => ⟨j, rfl⟩
          rw [hj]; rfl
where
  le_cases' {a b : Nat} (h : a ≤ b) : a = b ∨ a < b := by
    induction h with
    | refl => exact Or.inl rfl
    | step h _ => exact Or.inr (Nat.lt_succ_of_le h)

theorem er_inst {n : List Unit} (t : T (() :: n)) (u : T n) : er (inst t u) = suN (er u) 0 (er t) :=
  er_sub t _ (single u) 0 (er u) (fun v => by
    cases v with
    | z => show er u = vcase 0 0 (er u); rw [vc_eq, sh_zero]
    | s v => show Tm.var (vi v) = vcase (vi v + 1) 0 (er u); rw [vc_gt _ (Nat.succ_pos _)]; rfl)

theorem er_cd {n : List Unit} : (t : T n) → er (cd t) = cdN (er t)
  | .var _ => rfl
  | .lam t => congrArg Tm.lam (er_cd t)
  | .app (.lam t) u => by
    show er (inst (cd t) (cd u)) = _
    rw [er_inst, er_cd t, er_cd u]; rfl
  | .app (.var _) u => congrArg (Tm.app _) (er_cd u)
  | .app (.app a b) u => cg2 Tm.app (er_cd (.app a b)) (er_cd u)

theorem er_iter {n : List Unit} : (k : Nat) → er (iterApp (T.var (V.s V.z) : T (() :: () :: n)) (T.var V.z) k) = iterN k
  | 0 => rfl
  | k + 1 => congrArg (Tm.app (.var 1)) (er_iter k)

theorem er_church {n : List Unit} (k : Nat) : er (church k : T n) = churchN k :=
  congrArg Tm.lam (congrArg Tm.lam (er_iter k))

/-! ## injectivity -/

theorem vi_inj : {n : List Unit} → (v w : V n) → vi v = vi w → v = w
  | _, .z, .z, _ => rfl
  | _, .z, .s _, h => Nat.noConfusion h
  | _, .s _, .z, h => Nat.noConfusion h
  | _, .s v, .s w, h => congrArg V.s (vi_inj v w (Nat.succ.inj h))

theorem er_inj {n : List Unit} : (t u : T n) → er t = er u → t = u
  | .var v, .var w, h => congrArg T.var (vi_inj v w (Tm.var.inj h))
  | .var _, .app _ _, h => Tm.noConfusion h
  | .var _, .lam _, h => Tm.noConfusion h
  | .app _ _, .var _, h => Tm.noConfusion h
  | .app a b, .app c d, h => cg2 T.app (er_inj a c (Tm.app.inj h).1) (er_inj b d (Tm.app.inj h).2)
  | .app _ _, .lam _, h => Tm.noConfusion h
  | .lam _, .var _, h => Tm.noConfusion h
  | .lam _, .app _ _, h => Tm.noConfusion h
  | .lam t, .lam u, h => congrArg T.lam (er_inj t u (Tm.lam.inj h))

theorem iterN_inj : (a b : Nat) → iterN a = iterN b → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Tm.noConfusion h
  | _ + 1, 0, h => Tm.noConfusion h
  | a + 1, b + 1, h => congrArg (· + 1) (iterN_inj a b (Tm.app.inj h).2)

theorem churchN_inj {a b : Nat} (h : churchN a = churchN b) : a = b :=
  iterN_inj a b (Tm.lam.inj (Tm.lam.inj h))

/-! ## iterated complete development (Takahashi) -/

def cdi {n : List Unit} : Nat → T n → T n
  | 0, t => t
  | d + 1, t => cdi d (cd t)

def cdNi : Nat → Tm → Tm
  | 0, t => t
  | d + 1, t => cdNi d (cdN t)

theorem er_cdi {n : List Unit} : (d : Nat) → (t : T n) → er (cdi d t) = cdNi d (er t)
  | 0, _ => rfl
  | d + 1, t => by show er (cdi d (cd t)) = cdNi d (cdN (er t)); rw [er_cdi d (cd t), er_cd]

theorem par_mono {n : List Unit} {a b : T n} (h : Par a b) : Par (cd a) (cd b) := triangle (triangle h)

theorem par_cdi {n : List Unit} : (k : Nat) → {a b : T n} → Par a b → Par (cdi k a) (cdi k b)
  | 0, _, _, h => h
  | k + 1, _, _, h => par_cdi k (par_mono h)

theorem pars_cdi {n : List Unit} {t u : T n} (h : Star Par t u) : ∃ d, Star Par u (cdi d t) := by
  induction h with
  | refl a => exact ⟨0, .refl a⟩
  | @step t t1 u p _ ih =>
    match ih with
    | ⟨d, s⟩ => exact ⟨d + 1, s.trans' (Star.one (par_cdi d (triangle p)))⟩

theorem iter_normal {n : List Unit} : (k : Nat) → (u : T (() :: () :: n)) →
    ¬ Beta (iterApp (T.var (V.s V.z)) (T.var V.z) k) u
  | 0, _, h => nomatch h
  | k + 1, _, h => by
    cases h with
    | appL _ r => nomatch r
    | appR _ r => exact iter_normal k _ r

theorem church_normal {n : List Unit} (k : Nat) : Normal (church k : T n) := fun u h => by
  cases h with
  | lam r => cases r with
    | lam r' => exact iter_normal k _ r'

theorem cd_star {n : List Unit} : (d : Nat) → (t : T n) → Star Beta t (cdi d t)
  | 0, t => .refl t
  | d + 1, t => (par_betas (triangle (par_refl t))).trans' (cd_star d (cd t))

/-- a term reducing to a numeral reaches it by iterated complete development -/
theorem cd_reaches {n : List Unit} {t : T n} {k : Nat} (h : Star Beta t (church k)) : ∃ d, cdi d t = church k :=
  match pars_cdi (betas_pars h) with
  | ⟨d, s⟩ => ⟨d, (normal_star (church_normal k) (pars_betas s)).symm⟩

/-- and no other numeral appears among the developments -/
theorem numeral_unique {n : List Unit} {t : T n} {k : Nat} (h : Star Beta t (church k)) (d m : Nat)
    (hm : cdNi d (er t) = churchN m) : m = k := by
  have e : cdi d t = church m := er_inj _ _ (by rw [er_cdi, hm, er_church])
  have hs := cd_star d t
  rw [e] at hs
  have := nf_unique hs h (church_normal m) (church_normal k)
  exact churchN_inj (by rw [← er_church (n := n) m, ← er_church (n := n) k, this])

end LM

end Found

#print axioms Found.LM.er_ren
#print axioms Found.LM.er_sub
#print axioms Found.LM.er_inst
#print axioms Found.LM.er_cd
#print axioms Found.LM.er_inj
#print axioms Found.LM.pars_cdi
#print axioms Found.LM.church_normal
#print axioms Found.LM.cd_reaches
#print axioms Found.LM.numeral_unique
#print axioms Found.LM.cg2
#print axioms Found.LM.blt_t
#print axioms Found.LM.blt_f
#print axioms Found.LM.shf_lt
#print axioms Found.LM.shf_ge
#print axioms Found.LM.vc_lt
#print axioms Found.LM.vc_eq
#print axioms Found.LM.vc_gt
#print axioms Found.LM.sh_zero
#print axioms Found.LM.sh_sh
#print axioms Found.LM.vi_s
#print axioms Found.LM.er_iter
#print axioms Found.LM.er_church
#print axioms Found.LM.vi_inj
#print axioms Found.LM.iterN_inj
#print axioms Found.LM.churchN_inj
#print axioms Found.LM.er_cdi
#print axioms Found.LM.par_mono
#print axioms Found.LM.par_cdi
#print axioms Found.LM.iter_normal
#print axioms Found.LM.cd_star
