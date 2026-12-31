/-
  T96b, K1 part c. found/K1c — Kleene's first algebra is a partial
  combinatory algebra. Elements are numbers; a · x = n when a is the code of
  a closed λ-term t with t ⌜x⌝ →β* ⌜n⌝ (an acceptable numbering of the
  partial recursive functions, by the Church–Turing line λ ↔ μ). Application
  is single-valued by Church–Rosser; k sends a to the code of λ_.⌜a⌝, and s
  sends a, b to the code of λx. U (U ⌜a⌝ x) (U ⌜b⌝ x) with the universal
  λ-term U, computed by primitive recursive code builders.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.K1b
import found.Eff11

namespace Found

namespace K1C

open UL Rec RM CT CT3 LM K1A K1B

/-- application in the λ-numbering -/
def kap (a x n : Nat) : Prop := ∃ t : T [], cT (er t) = a ∧ Star Beta (T.app t (church x)) (church n)

theorem church_inj {Γ : List Unit} {a b : Nat} (h : (church a : T Γ) = church b) : a = b :=
  churchN_inj (by rw [← er_church (n := Γ) a, ← er_church (n := Γ) b, h])

theorem kap_det {a x n n' : Nat} (h : kap a x n) (h' : kap a x n') : n = n' :=
  match h, h' with
  | ⟨t, e, r⟩, ⟨t', e', r'⟩ => by
    have tt : t = t' := er_inj t t' (cT_inj _ _ (e.trans e'.symm))
    subst tt
    exact church_inj (nf_unique r r' (church_normal n) (church_normal n'))

/-! ## code builders -/

def appP (f u : PR) : PR := .comp pairP [cst 2, .comp pairP [f, u]]
def lamP (b : PR) : PR := .comp pairP [cst 1, b]

theorem appP_eval (f u : PR) (args : List Nat) : eval (appP f u) args = pair 2 (pair (eval f args) (eval u args)) := by
  show eval pairP [eval (cst 2) args, eval pairP [eval f args, eval u args]] = _
  rw [cst_eval, pairP_eval, pairP_eval]

theorem lamP_eval (b : PR) (args : List Nat) : eval (lamP b) args = pair 1 (eval b args) := by
  show eval pairP [eval (cst 1) args, eval b args] = _
  rw [cst_eval, pairP_eval]

/-! ## k -/

def fK : PR := lamP churchP

def kT : T [] := lam1 fK

theorem k_ok (a : Nat) : ∃ c, kap (cT (er kT)) a c ∧ ∀ b, kap c b a := by
  refine ⟨cT (er (T.lam (church a) : T [])), ⟨kT, rfl, ?_⟩, fun b => ⟨T.lam (church a), rfl, ?_⟩⟩
  · have e : eval fK [a] = cT (er (T.lam (church a) : T [])) := by
      unfold fK; rw [lamP_eval, churchP_eval]; show _ = pair 1 (cT (er (church a : T [()]))); rw [er_church]
    rw [← e]; exact lam1_red fK a
  · exact Star.one (by
      have : inst (church a : T [()]) (church b) = church a := sub_church _ a
      rw [← this]; exact .beta _ _)

/-! ## s -/

/-- the code of the variable of a one-variable context -/
def cV : Nat := pair 0 0

def cU : Nat := cT (er Ulam)

/-- λx. U (U ⌜a⌝ x) (U ⌜b⌝ x) -/
def Sab (a b : Nat) : T [] :=
  .lam (.app (.app (wk Ulam) (.app (.app (wk Ulam) (church a)) (.var .z))) (.app (.app (wk Ulam) (church b)) (.var .z)))

/-- its code, on [b, a] -/
def gP : PR :=
  lamP (appP (appP (cst cU) (appP (appP (cst cU) (.comp churchP [.proj 1])) (cst cV)))
    (appP (appP (cst cU) (.comp churchP [.proj 0])) (cst cV)))

theorem gP_eval (a b : Nat) : eval gP [b, a] = cT (er (Sab a b)) := by
  unfold gP
  rw [lamP_eval, appP_eval, appP_eval, appP_eval, appP_eval, appP_eval, appP_eval, cst_eval, cst_eval]
  show pair 1 (pair 2 (pair (pair 2 (pair cU (pair 2 (pair (pair 2 (pair cU (eval churchP [a]))) cV))))
    (pair 2 (pair (pair 2 (pair cU (eval churchP [b]))) cV)))) = _
  rw [churchP_eval, churchP_eval]
  show _ = pair 1 (pair 2 (pair (pair 2 (pair (cT (er (wk (Δ := [()]) Ulam))) (pair 2 (pair (pair 2 (pair (cT (er (wk (Δ := [()]) Ulam)))
    (cT (er (church a : T [()]))))) (cT (Tm.var 0)))))) (pair 2 (pair (pair 2 (pair (cT (er (wk (Δ := [()]) Ulam))) (cT (er (church b : T [()])))))
      (cT (Tm.var 0))))))
  rw [er_wk, er_church, er_church]; rfl

def Gl : T [] := lam2 gP

/-- λb. G ⌜a⌝ b -/
def Ta (a : Nat) : T [] := .lam (.app (.app (wk Gl) (church a)) (.var .z))

def hP : PR := lamP (appP (appP (cst (cT (er Gl))) churchP) (cst cV))

theorem hP_eval (a : Nat) : eval hP [a] = cT (er (Ta a)) := by
  unfold hP
  rw [lamP_eval, appP_eval, appP_eval, cst_eval, cst_eval, churchP_eval]
  show _ = pair 1 (pair 2 (pair (pair 2 (pair (cT (er (wk (Δ := [()]) Gl))) (cT (er (church a : T [()]))))) (cT (Tm.var 0))))
  rw [er_wk, er_church]; rfl

def sT : T [] := lam1 hP

theorem inst_app {t : T [()]} {u : T []} {v : T []} (e : inst t u = v) : Star Beta (T.app (.lam t) u) v :=
  Star.one (by rw [← e]; exact .beta t u)

theorem s_ok (a : Nat) : ∃ c, kap (cT (er sT)) a c ∧ ∀ b, ∃ d, kap c b d ∧
    ∀ x p q v, kap a x p → kap b x q → kap p q v → kap d x v := by
  refine ⟨cT (er (Ta a)), ⟨sT, rfl, by rw [← hP_eval]; exact lam1_red hP a⟩, fun b => ⟨cT (er (Sab a b)), ⟨Ta a, rfl, ?_⟩, ?_⟩⟩
  · -- Ta a ⌜b⌝ →β G ⌜a⌝ ⌜b⌝ →β* ⌜code (Sab a b)⌝
    have e : inst (.app (.app (wk Gl) (church a)) (.var .z) : T [()]) (church b) = T.app (T.app Gl (church a)) (church b) := by
      show T.app (T.app (sub (single (church b)) (wk Gl)) (sub (single (church b)) (church a))) (church b) = _
      rw [sub_wk, sub_church, wk_closed]
    exact star_trans (inst_app e) (by rw [← gP_eval]; exact lam2_red gP a b)
  · intro x p q v ⟨ta, ea, ra⟩ ⟨tb, eb, rb⟩ ⟨tp, ep, rp⟩
    refine ⟨Sab a b, rfl, ?_⟩
    have e : inst (.app (.app (wk Ulam) (.app (.app (wk Ulam) (church a)) (.var .z))) (.app (.app (wk Ulam) (church b)) (.var .z)) : T [()])
        (church x) = T.app (T.app Ulam (T.app (T.app Ulam (church a)) (church x))) (T.app (T.app Ulam (church b)) (church x)) := by
      show T.app (T.app (sub (single (church x)) (wk Ulam)) (T.app (T.app (sub (single (church x)) (wk Ulam))
        (sub (single (church x)) (church a))) (church x))) (T.app (T.app (sub (single (church x)) (wk Ulam))
        (sub (single (church x)) (church b))) (church x)) = _
      rw [sub_wk, sub_church, sub_church, wk_closed]
    have up : Star Beta (T.app (T.app Ulam (church a)) (church x)) (church p) := by rw [← ea]; exact U_lam ta x p ra
    have uq : Star Beta (T.app (T.app Ulam (church b)) (church x)) (church q) := by rw [← eb]; exact U_lam tb x q rb
    have uv : Star Beta (T.app (T.app Ulam (church p)) (church q)) (church v) := by rw [← ep]; exact U_lam tp q v rp
    exact star_trans (inst_app e) (star_trans (star_appL _ (star_appR _ up)) (star_trans (star_appR _ uq) uv))

/-- Kleene's first algebra -/
def K1 : Eff.PCA where
  A := Nat
  ap := kap
  det := fun h h' => kap_det h h'
  k := cT (er kT)
  s := cT (er sT)
  k1 := k_ok
  s1 := s_ok

end K1C

end Found

#print axioms Found.K1C.kap_det
#print axioms Found.K1C.k_ok
#print axioms Found.K1C.gP_eval
#print axioms Found.K1C.s_ok
#print axioms Found.K1C.K1
#print axioms Found.K1C.church_inj
#print axioms Found.K1C.appP_eval
#print axioms Found.K1C.lamP_eval
#print axioms Found.K1C.hP_eval
#print axioms Found.K1C.inst_app
