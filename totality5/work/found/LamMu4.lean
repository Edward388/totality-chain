/-
  Line λ → μ, part 4. found/LamMu4 — λ-definable functions are μ-recursive.
  For a closed λ-term F and arity k, the μ-recursive program lamToMu F k
  computes the code of F applied to the Church numerals of its arguments,
  runs the arithmetised machine of found/LamMu3 for t steps (primitive
  recursion), searches the least t at which it has stopped (μ), and reads
  off the value.  If F ⌜a₁⌝ … ⌜a_k⌝ →β* ⌜n⌝ then lamToMu F k evaluates to n
  on [a₁, …, a_k] (lambda_to_mu).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.LamMu3

namespace Found

namespace LM

open UL Rec RM CT3

/-! ## iterating the machine -/

def miter : Nat → St → St
  | 0, s => s
  | t + 1, s => mstep (miter t s)

theorem miter_succ' : (t : Nat) → (s : St) → miter (t + 1) s = miter t (mstep s)
  | 0, _ => rfl
  | t + 1, s => by show mstep (miter (t + 1) s) = mstep (miter t (mstep s)); rw [miter_succ' t s]

theorem reach_iter {s s' : St} (h : MR' s s') : ∃ t, miter t s = s' := by
  induction h with
  | refl s => exact ⟨0, rfl⟩
  | @step s _ _ ih => match ih with
    | ⟨t, e⟩ => exact ⟨t + 1, by rw [miter_succ']; exact e⟩

theorem done_stays (n : Nat) : (t : Nat) → miter t (.done n) = .done n
  | 0 => rfl
  | t + 1 => by show mstep (miter t (.done n)) = _; rw [done_stays n t]; rfl

def stepP : PR := toPR stepE

theorem stepP_eval (s : St) : eval stepP [cS s] = cS (mstep s) := by
  unfold stepP; rw [toPR_eval, step_code]

/-- run, at [t, x0] -/
def runP' : PR := .prec (.proj 0) (.comp stepP [.proj 1])

theorem runP'_eval (s : St) : (t : Nat) → eval runP' [t, cS s] = cS (miter t s)
  | 0 => rfl
  | t + 1 => by
    show eval stepP [eval runP' [t, cS s]] = _
    rw [runP'_eval s t, stepP_eval]; rfl

def haltE : E := .ite (.sub (.fst .x) (.c 2)) (.c 1) (.c 0)

theorem halt_val : (s : St) → (den haltE (cS s) = 0 ↔ ∃ n, s = .done n)
  | .ev τ κ => ⟨fun h => by
      have : den haltE (pair 0 (pair (cK τ) (cL κ))) = 1 := by
        show ifz (fstU (pair 0 _) - 2) 1 0 = 1; rw [fstU_pair]; rfl
      exact absurd (this.symm.trans h) (fun e => Nat.noConfusion e), fun ⟨_, e⟩ => St.noConfusion e⟩
  | .ret r κ => ⟨fun h => by
      have : den haltE (pair 1 (pair (cT r) (cL κ))) = 1 := by
        show ifz (fstU (pair 1 _) - 2) 1 0 = 1; rw [fstU_pair]; rfl
      exact absurd (this.symm.trans h) (fun e => Nat.noConfusion e), fun ⟨_, e⟩ => St.noConfusion e⟩
  | .chk r b n => ⟨fun h => by
      have : den haltE (pair 2 (pair (cT r) (pair (cT b) n))) = 1 := by
        show ifz (fstU (pair 2 _) - 2) 1 0 = 1; rw [fstU_pair]; rfl
      exact absurd (this.symm.trans h) (fun e => Nat.noConfusion e), fun ⟨_, e⟩ => St.noConfusion e⟩
  | .done n => ⟨fun _ => ⟨n, rfl⟩, fun _ => by
      show ifz (fstU (pair 3 n) - 2) 1 0 = 0; rw [fstU_pair]; rfl⟩

/-! ## the start code from the arguments -/

def iterP : PR := .prec (cst (pair 0 0)) (.comp pairP [cst 2, .comp pairP [cst (pair 0 1), .proj 1]])

theorem iterP_eval : (a : Nat) → eval iterP [a] = cT (iterN a)
  | 0 => cst_eval [] _
  | a + 1 => by
    show eval pairP [eval (cst 2) _, eval pairP [eval (cst (pair 0 1)) _, eval iterP [a]]] = _
    rw [iterP_eval a, cst_eval, cst_eval, pairP_eval, pairP_eval]; rfl

def churchP : PR := .comp pairP [cst 1, .comp pairP [cst 1, iterP]]

theorem churchP_eval (a : Nat) : eval churchP [a] = cT (churchN a) := by
  show eval pairP [eval (cst 1) [a], eval pairP [eval (cst 1) [a], eval iterP [a]]] = _
  rw [iterP_eval, cst_eval, pairP_eval, pairP_eval]; rfl

/-- F applied to the numerals of the first j arguments -/
def termAt (F : T []) (args : List Nat) : Nat → T []
  | 0 => F
  | j + 1 => .app (termAt F args j) (church (Rec.nth args j))

def initT (F : T []) : Nat → PR
  | 0 => cst (cT (er F))
  | j + 1 => .comp pairP [cst 2, .comp pairP [initT F j, .comp churchP [.proj j]]]

theorem initT_eval (F : T []) (args : List Nat) : (j : Nat) → eval (initT F j) args = cT (er (termAt F args j))
  | 0 => cst_eval _ _
  | j + 1 => by
    show eval pairP [eval (cst 2) args, eval pairP [eval (initT F j) args, eval churchP [Rec.nth args j]]] = _
    rw [initT_eval F args j, churchP_eval, cst_eval, pairP_eval, pairP_eval, ← er_church]; rfl

def x0P (F : T []) (k : Nat) : PR := .comp pairP [cst 1, .comp pairP [initT F k, cst 0]]

theorem x0P_eval (F : T []) (k : Nat) (args : List Nat) :
    eval (x0P F k) args = cS (.ret (er (termAt F args k)) []) := by
  show eval pairP [eval (cst 1) args, eval pairP [eval (initT F k) args, eval (cst 0) args]] = _
  rw [initT_eval, cst_eval, cst_eval, pairP_eval, pairP_eval]; rfl

/-! ## the μ-recursive program -/

/-- at [t, x0]: 0 once the machine has stopped after t steps -/
def haltF : PR := .comp (toPR haltE) [runP']

/-- at [x0]: run until stopped and read the value -/
def outM : MR := .comp (emb (toPR (.snd .x))) [.comp (emb runP') [.mu (emb haltF), .proj 0]]

def lamToMu (F : T []) (k : Nat) : MR := .comp outM [emb (x0P F k)]

def s0 (F : T []) (args : List Nat) (k : Nat) : St := .ret (er (termAt F args k)) []

theorem haltF_eval (s : St) (t : Nat) : eval haltF [t, cS s] = den haltE (cS (miter t s)) := by
  show eval (toPR haltE) [eval runP' [t, cS s]] = _
  rw [runP'_eval, toPR_eval]

theorem miter_add (s : St) (a : Nat) : (b : Nat) → miter (a + b) s = miter b (miter a s)
  | 0 => rfl
  | b + 1 => by show mstep (miter (a + b) s) = mstep (miter b (miter a s)); rw [miter_add s a b]

def gsearch (v : Nat → Nat) (j : Nat) : Nat → Nat
  | 0 => j
  | k + 1 => match v j with
    | 0 => j
    | _ + 1 => gsearch v (j + 1) k

theorem gsearch_spec (f : PR) (rest : List Nat) : (k j : Nat) → eval f ((j + k) :: rest) = 0 →
    MuS (emb f) rest j (gsearch (fun t => eval f (t :: rest)) j k) ∧
      eval f (gsearch (fun t => eval f (t :: rest)) j k :: rest) = 0
  | 0, j, h => by
    have ef := emb_ev f (j :: rest)
    have h0 : eval f (j :: rest) = 0 := h
    rw [h0] at ef
    exact ⟨.stop ef, h0⟩
  | k + 1, j, h => by
    have ef := emb_ev f (j :: rest)
    show MuS (emb f) rest j (match eval f (j :: rest) with | 0 => j | _ + 1 => gsearch _ (j + 1) k) ∧
      eval f ((match eval f (j :: rest) with | 0 => j | _ + 1 => gsearch _ (j + 1) k) :: rest) = 0
    cases hj : eval f (j :: rest) with
    | zero => rw [hj] at ef; exact ⟨.stop ef, hj⟩
    | succ n =>
      rw [hj] at ef
      have ih := gsearch_spec f rest k (j + 1) (by rw [Nat.add_right_comm, Nat.add_assoc]; exact h)
      exact ⟨.next ef ih.1, ih.2⟩

/-- λ-definable ⟹ μ-recursive -/
theorem lambda_to_mu (F : T []) (args : List Nat) (n : Nat)
    (h : Star Beta (termAt F args args.length) (church n)) :
    Ev (lamToMu F args.length) args n := by
  have hm := machine_value h
  obtain ⟨t0, ht⟩ := reach_iter hm
  let S0 := s0 F args args.length
  have h0 : eval haltF ((0 + t0) :: [cS S0]) = 0 := by
    rw [Nat.zero_add, haltF_eval]
    show den haltE (cS (miter t0 (.ret (er (termAt F args args.length)) []))) = 0
    rw [ht]
    exact (halt_val (.done n)).2 ⟨n, rfl⟩
  have hs := gsearch_spec haltF [cS S0] t0 0 h0
  generalize gsearch _ 0 t0 = m at hs
  have hm0 := hs.2
  rw [haltF_eval] at hm0
  obtain ⟨n', hn'⟩ := (halt_val _).1 hm0
  have h1 : miter (t0 + m) S0 = .done n := by
    rw [miter_add]
    show miter m (miter t0 (.ret (er (termAt F args args.length)) [])) = _
    rw [ht, done_stays]
  have h2 : miter (t0 + m) S0 = .done n' := by
    rw [Nat.add_comm, miter_add, hn', done_stays]
  have e : n' = n := St.done.inj (h2.symm.trans h1)
  have hx : eval runP' [m, cS S0] = cS (.done n) := by
    rw [runP'_eval, hn', e]
  have ho : eval (toPR (.snd .x)) [eval runP' [m, cS S0]] = n := by
    rw [hx, toPR_eval]; show sndU (pair 3 n) = n; rw [sndU_pair]
  have hx0 : eval (x0P F args.length) args = cS S0 := x0P_eval F args.length args
  have evOut : Ev outM [cS S0] n := by
    rw [← ho]
    exact .comp (.cons (.comp (.cons (.mu hs.1) (.cons (.proj 0 [cS S0]) (.nil _)))
      (emb_ev runP' _)) (.nil _)) (emb_ev _ _)
  have ex := emb_ev (x0P F args.length) args
  rw [hx0] at ex
  exact .comp (.cons ex (.nil _)) evOut

end LM

end Found

#print axioms Found.LM.reach_iter
#print axioms Found.LM.stepP_eval
#print axioms Found.LM.runP'_eval
#print axioms Found.LM.halt_val
#print axioms Found.LM.x0P_eval
#print axioms Found.LM.haltF_eval
#print axioms Found.LM.gsearch_spec
#print axioms Found.LM.lambda_to_mu
#print axioms Found.LM.miter_succ'
#print axioms Found.LM.done_stays
#print axioms Found.LM.iterP_eval
#print axioms Found.LM.churchP_eval
#print axioms Found.LM.initT_eval
#print axioms Found.LM.miter_add
