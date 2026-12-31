/-
  T330 piece 3394. found/Pnp3394 -- chain 3, step 18t-11h-20t: the stacks of the token run are stacks of formula parts.
  The fold accF of Pnp3375 over a list u is the stack fold runSt of the reversed list (accF_run, by den_stepT of
  Pnp3025). A suffix u of the reversed token list reverses to a prefix of the token list (suf_pre, revG_revG of Pnp2996). So when
  the tokens are those of a formula f, every stack met by the run, started from st, is Y ++ st with every entry of Y the
  value of a part of f (acc_sub, from stack_pre of Pnp3393). This turns the stack hypothesis of vb_runS (Pnp3390) into a
  bound on the codes of the values of the parts of f.
    * suf_pre, accF_run, acc_sub.
  CIC dependence: none.
-/
import found.Pnp3390
import found.Pnp3393
namespace Found.Pnp3394
set_option autoImplicit false
open Found.Pnp815 (AF)
open Found.Pnp2968
open Found.Pnp2989 (revS)
open Found.Pnp3023 (tkA runSt stepS)
open Found.Pnp3025 (TokT Ops alOf chainT envS)
open Found.Pnp3375 (accF)
open Found.Pnp3390 (IsSuf)
open Found.Pnp3393 (AllP SubA stack_pre runSt_app)
open Found.Pnp3312 (app_nil')

theorem suf_pre {A : Type} (u : List A) : forall R : List A, IsSuf u R -> Exists fun w => revS u ++ w = revS R
  | [], h => by
    cases h
    exact ⟨[], rfl⟩
  | x :: R, h => by
    cases h with
    | inl e =>
      cases e
      exact ⟨[], app_nil' _⟩
    | inr h' =>
      have ⟨w, e⟩ := suf_pre u R h'
      refine ⟨w ++ [x], ?_⟩
      show revS u ++ (w ++ [x]) = revS R ++ [x]
      rw [<- Found.Pnp2996.appG_assoc, e]

variable {G : List Ty} {V : Ty}

theorem accF_run (o : Ops G V) (r : Env G) (st : List (Ty.D V)) :
    forall u : List (Ty.D TokT), accF o r st u = runSt (alOf o r) st (revS u)
  | [] => rfl
  | a :: tl => by
    show den (chainT o) (envS r (accF o r st tl) a tl) = runSt (alOf o r) st (revS tl ++ [a])
    rw [Found.Pnp3025.den_stepT o r (accF o r st tl) tl a, accF_run o r st tl]
    exact (runSt_app (alOf o r) (revS tl) [a] st).symm

/-- **every stack met by the run over the tokens of f is values of parts of f on top of the start stack.** -/
theorem acc_sub (o : Ops G V) (r : Env G) (st : List (Ty.D V)) (f : AF) (u : List (Ty.D TokT))
    (hu : IsSuf u (revS (tkA f []))) :
    Exists fun Y => accF o r st u = Y ++ st /\ AllP (SubA (alOf o r) f) Y := by
  have ⟨w, e⟩ := suf_pre u _ hu
  have e' : revS u ++ w = tkA f [] := e.trans (Found.Pnp2996.revG_revG (A := Nat × Nat) (tkA f []))
  have ⟨Y, e1, e2⟩ := stack_pre (alOf o r) f st (revS u) w e'
  exact ⟨Y, (accF_run o r st u).trans e1, e2⟩

end Found.Pnp3394

#print axioms Found.Pnp3394.suf_pre
#print axioms Found.Pnp3394.accF_run
#print axioms Found.Pnp3394.acc_sub
