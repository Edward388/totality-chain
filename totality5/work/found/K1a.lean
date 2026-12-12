/-
  T96b, K1 part a. found/K1a — a universal μ-recursive program for λ-codes:
  U on [a, x], with a the code of a closed λ-term t, starts the machine of
  found/LamMu2–LamMu4 on t applied to the Church numeral of x and reads off
  the value; if t ⌜x⌝ →β* ⌜n⌝ then U evaluates to n (U_correct). Codes of
  plain terms are one-to-one.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.LamMu4

namespace Found

namespace K1A

open UL Rec RM CT3 LM

theorem cT_inj : (t u : Tm) → cT t = cT u → t = u
  | .var i, .var j, h => by
    have := congrArg sndU h; rw [show cT (.var i) = pair 0 i from rfl, show cT (.var j) = pair 0 j from rfl,
      sndU_pair, sndU_pair] at this; rw [this]
  | .lam a, .lam b, h => by
    have := congrArg sndU h; rw [show cT (.lam a) = pair 1 (cT a) from rfl, show cT (.lam b) = pair 1 (cT b) from rfl,
      sndU_pair, sndU_pair] at this; rw [cT_inj a b this]
  | .app a b, .app c d, h => by
    have := congrArg sndU h
    rw [show cT (.app a b) = pair 2 (pair (cT a) (cT b)) from rfl, show cT (.app c d) = pair 2 (pair (cT c) (cT d)) from rfl,
      sndU_pair, sndU_pair] at this
    have e1 := congrArg fstU this; have e2 := congrArg sndU this
    rw [fstU_pair, fstU_pair] at e1; rw [sndU_pair, sndU_pair] at e2
    rw [cT_inj a c e1, cT_inj b d e2]
  | .var i, .lam b, h => by have := congrArg fstU h; rw [show cT (.var i) = pair 0 i from rfl, show cT (.lam b) = pair 1 (cT b) from rfl, fstU_pair, fstU_pair] at this; exact Nat.noConfusion this
  | .var i, .app c d, h => by have := congrArg fstU h; rw [show cT (.var i) = pair 0 i from rfl, show cT (.app c d) = pair 2 (pair (cT c) (cT d)) from rfl, fstU_pair, fstU_pair] at this; exact Nat.noConfusion this
  | .lam a, .var j, h => by have := congrArg fstU h; rw [show cT (.lam a) = pair 1 (cT a) from rfl, show cT (.var j) = pair 0 j from rfl, fstU_pair, fstU_pair] at this; exact Nat.noConfusion this
  | .lam a, .app c d, h => by have := congrArg fstU h; rw [show cT (.lam a) = pair 1 (cT a) from rfl, show cT (.app c d) = pair 2 (pair (cT c) (cT d)) from rfl, fstU_pair, fstU_pair] at this; exact Nat.noConfusion (Nat.succ.inj this)
  | .app a b, .var j, h => by have := congrArg fstU h; rw [show cT (.app a b) = pair 2 (pair (cT a) (cT b)) from rfl, show cT (.var j) = pair 0 j from rfl, fstU_pair, fstU_pair] at this; exact Nat.noConfusion this
  | .app a b, .lam c, h => by have := congrArg fstU h; rw [show cT (.app a b) = pair 2 (pair (cT a) (cT b)) from rfl, show cT (.lam c) = pair 1 (cT c) from rfl, fstU_pair, fstU_pair] at this; exact Nat.noConfusion (Nat.succ.inj this)

/-- at [a, x]: the code of the machine state starting t applied to ⌜x⌝ -/
def x0U : PR := .comp pairP [cst 1, .comp pairP [.comp pairP [cst 2, .comp pairP [.proj 0, .comp churchP [.proj 1]]], cst 0]]

theorem x0U_eval (t : T []) (x : Nat) : eval x0U [cT (er t), x] = cS (.ret (er (T.app t (church x))) []) := by
  show eval pairP [eval (cst 1) _, eval pairP [eval pairP [eval (cst 2) _, eval pairP [cT (er t), eval churchP [x]]], eval (cst 0) _]] = _
  rw [churchP_eval, cst_eval, cst_eval, cst_eval, pairP_eval, pairP_eval, pairP_eval, pairP_eval, ← er_church (n := []) x]; rfl

/-- the universal program -/
def Umu : MR := .comp outM [emb x0U]

/-- the universal program computes the value of t ⌜x⌝ -/
theorem U_correct (t : T []) (x n : Nat) (h : Star Beta (T.app t (church x)) (church n)) : Ev Umu [cT (er t), x] n := by
  have hm := machine_value h
  obtain ⟨t0, ht⟩ := reach_iter hm
  let S0 : St := .ret (er (T.app t (church x))) []
  have h0 : eval haltF ((0 + t0) :: [cS S0]) = 0 := by
    rw [Nat.zero_add, haltF_eval]
    show den haltE (cS (miter t0 (.ret (er (T.app t (church x))) []))) = 0
    rw [ht]
    exact (halt_val (.done n)).2 ⟨n, rfl⟩
  have hs := gsearch_spec haltF [cS S0] t0 0 h0
  generalize gsearch _ 0 t0 = m at hs
  have hm0 := hs.2
  rw [haltF_eval] at hm0
  obtain ⟨n', hn'⟩ := (halt_val _).1 hm0
  have h1 : miter (t0 + m) S0 = .done n := by
    rw [miter_add]
    show miter m (miter t0 (.ret (er (T.app t (church x))) [])) = _
    rw [ht, done_stays]
  have h2 : miter (t0 + m) S0 = .done n' := by
    rw [Nat.add_comm, miter_add, hn', done_stays]
  have e : n' = n := St.done.inj (h2.symm.trans h1)
  have hx : eval runP' [m, cS S0] = cS (.done n) := by
    rw [runP'_eval, hn', e]
  have ho : eval (toPR (.snd .x)) [eval runP' [m, cS S0]] = n := by
    rw [hx, toPR_eval]; show sndU (pair 3 n) = n; rw [sndU_pair]
  have evOut : Ev outM [cS S0] n := by
    rw [← ho]
    exact .comp (.cons (.comp (.cons (.mu hs.1) (.cons (.proj 0 [cS S0]) (.nil _)))
      (emb_ev runP' _)) (.nil _)) (emb_ev _ _)
  have ex := emb_ev x0U [cT (er t), x]
  rw [x0U_eval] at ex
  exact .comp (.cons ex (.nil _)) evOut

end K1A

end Found

#print axioms Found.K1A.cT_inj
#print axioms Found.K1A.x0U_eval
#print axioms Found.K1A.U_correct
