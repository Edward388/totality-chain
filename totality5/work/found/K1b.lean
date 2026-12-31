/-
  T96b, K1 part b. found/K1b — λ-terms for Kleene's first algebra in the
  λ-numbering (a · x = n iff the closed term with code a applied to ⌜x⌝
  reduces to ⌜n⌝):
  * closed terms of one or two arguments applied to numerals reduce to the
    substitution of the numerals (app1, app2);
  * the universal λ-term Uλ = λλ. mr(U) (found/ChurchTuring3 on the
    universal μ-program of found/K1a): Uλ ⌜code t⌝ ⌜x⌝ →β* ⌜n⌝ whenever
    t ⌜x⌝ →β* ⌜n⌝;
  * primitive recursive functions as λ-terms of one and two arguments;
  * closed terms weakened into a context keep their code, and substituting
    into them changes nothing.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.K1a

namespace Found

namespace K1B

open UL Rec RM CT CT3 LM K1A

/-! ## applying closed terms to numerals -/

theorem app1 (M : T (ctx 1)) (a : Nat) : Star Beta (T.app (.lam M) (church a)) (sub (env 1 [a]) M) :=
  Star.one (by
    have e : inst M (church a) = sub (env 1 [a]) M := sub_ext M (fun v => match v with
      | .z => rfl
      | .s w => nomatch w)
    rw [← e]; exact .beta M (church a))

theorem app2 (M : T (ctx 2)) (a b : Nat) :
    Star Beta (T.app (T.app (.lam (.lam M)) (church a)) (church b)) (sub (env 2 [b, a]) M) := by
  have s1 : Beta (T.app (.lam (.lam M)) (church a)) (.lam (sub (liftS (single (church a))) M)) := .beta (.lam M) (church a)
  have e : inst (sub (liftS (single (church a))) M) (church b) = sub (env 2 [b, a]) M := by
    unfold inst
    rw [sub_sub]
    exact sub_ext M (fun v => match v with
      | .z => rfl
      | .s .z => by show sub (single (church b)) (ren V.s (church a)) = church a; rw [ren_church, sub_church]
      | .s (.s w) => nomatch w)
  exact .step (.appL _ s1) (Star.one (by rw [← e]; exact .beta _ (church b)))

/-! ## the universal λ-term -/

/-- the universal program with its arguments exchanged -/
def Uswap : MR := .comp Umu [.proj 1, .proj 0]

def Ulam : T [] := .lam (.lam (mr Uswap 2))

theorem U_lam (t : T []) (x n : Nat) (h : Star Beta (T.app t (church x)) (church n)) :
    Star Beta (T.app (T.app Ulam (church (cT (er t)))) (church x)) (church n) := by
  have ev : Ev Uswap [x, cT (er t)] n :=
    .comp (.cons (.proj 1 [x, cT (er t)]) (.cons (.proj 0 [x, cT (er t)]) (.nil _))) (U_correct t x n h)
  exact star_trans (app2 _ _ _) (cor ev 2 rfl)

/-! ## primitive recursive functions as λ-terms -/

def lam1 (f : PR) : T [] := .lam (CT.comp f 1)
def lam2 (f : PR) : T [] := .lam (.lam (CT.comp f 2))

theorem lam1_red (f : PR) (a : Nat) : Star Beta (T.app (lam1 f) (church a)) (church (eval f [a])) :=
  star_trans (app1 _ a) (correct f 1 [a] rfl)

/-- note the order: lam2 f ⌜a⌝ ⌜b⌝ computes f on [b, a] -/
theorem lam2_red (f : PR) (a b : Nat) : Star Beta (T.app (T.app (lam2 f) (church a)) (church b)) (church (eval f [b, a])) :=
  star_trans (app2 _ a b) (correct f 2 [b, a] rfl)

/-! ## weakening closed terms -/

def emptyV {Δ : List Unit} (v : V []) : V Δ := nomatch v

def wk {Δ : List Unit} (t : T []) : T Δ := ren emptyV t

theorem er_ren : {Γ : List Unit} → (t : T Γ) → ∀ {Δ : List Unit} (r : V Γ → V Δ), (∀ v, vi (r v) = vi v) → er (ren r t) = er t
  | _, .var v, _, _, h => by show Tm.var (vi _) = Tm.var (vi v); rw [h v]
  | _, .app a b, _, r, h => by show Tm.app (er (ren r a)) (er (ren r b)) = Tm.app (er a) (er b); rw [er_ren a r h, er_ren b r h]
  | _, .lam t, _, r, h => by
    show Tm.lam (er (ren (lift r) t)) = Tm.lam (er t)
    rw [er_ren t (lift r) (fun v => match v with
      | .z => rfl
      | .s w => by show vi (r w) + 1 = vi w + 1; rw [h w])]

theorem er_wk {Δ : List Unit} (t : T []) : er (wk (Δ := Δ) t) = er t := er_ren t _ (fun v => nomatch v)

theorem sub_wk {Δ Δ' : List Unit} (σ : V Δ → T Δ') (t : T []) : sub σ (wk t) = wk t := by
  unfold wk
  rw [sub_ren]
  have e1 : sub (fun x => σ (emptyV x)) t = sub (fun x => T.var (emptyV x)) t := sub_ext t (fun v => nomatch v)
  have e2 : sub (fun x => T.var (emptyV (Δ := Δ') x)) t = ren emptyV t := by rw [← sub_ren t T.var emptyV, sub_var]
  rw [e1, e2]

theorem ren_fix : {Γ : List Unit} → (t : T Γ) → (r : V Γ → V Γ) → (∀ v, r v = v) → ren r t = t
  | _, .var v, _, h => congrArg T.var (h v)
  | _, .app a b, r, h => cong2 T.app (ren_fix a r h) (ren_fix b r h)
  | _, .lam t, r, h => congrArg T.lam (ren_fix t (lift r) (fun v => match v with
      | .z => rfl
      | .s w => congrArg V.s (h w)))

theorem wk_closed (t : T []) : wk (Δ := []) t = t := ren_fix t emptyV (fun v => nomatch v)

end K1B

end Found

#print axioms Found.K1B.app1
#print axioms Found.K1B.app2
#print axioms Found.K1B.U_lam
#print axioms Found.K1B.lam2_red
#print axioms Found.K1B.er_wk
#print axioms Found.K1B.sub_wk
#print axioms Found.K1B.wk_closed
#print axioms Found.K1B.lam1_red
#print axioms Found.K1B.er_ren
#print axioms Found.K1B.ren_fix
