/-
  Line λ → μ, part 3. found/LamMu3 — arithmetisation of the machine of
  found/LamMu2: a small expression language E in one variable (constants,
  Cantor pairing and projections, successor, predecessor, +, truncated −,
  zero test), compiled to primitive recursive terms with evaluation proved
  once (toPR_eval); codes of terms, tasks, frames, stacks and states; the
  step function stepE with den stepE (code s) = code (mstep s) for every
  state (step_code).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.LamMu2
import found.RegToMu
import lib.Gcd

namespace Found

namespace LM

open Rec RM RC

inductive E where
  | x : E
  | c : Nat → E
  | fst : E → E
  | snd : E → E
  | pr : E → E → E
  | succ : E → E
  | pred : E → E
  | add : E → E → E
  | sub : E → E → E
  | ite : E → E → E → E

def ifz : Nat → Nat → Nat → Nat
  | 0, a, _ => a
  | _ + 1, _, b => b

def den : E → Nat → Nat
  | .x, x => x
  | .c n, _ => n
  | .fst e, x => fstU (den e x)
  | .snd e, x => sndU (den e x)
  | .pr a b, x => pair (den a x) (den b x)
  | .succ e, x => den e x + 1
  | .pred e, x => den e x - 1
  | .add a b, x => den a x + den b x
  | .sub a b, x => den a x - den b x
  | .ite a b c, x => ifz (den a x) (den b x) (den c x)

def toPR : E → PR
  | .x => .proj 0
  | .c n => cst n
  | .fst e => .comp fstP [toPR e]
  | .snd e => .comp sndP [toPR e]
  | .pr a b => .comp pairP [toPR a, toPR b]
  | .succ e => .comp .succ [toPR e]
  | .pred e => .comp predP [toPR e]
  | .add a b => .comp addPR [toPR a, toPR b]
  | .sub a b => .comp subP [toPR a, toPR b]
  | .ite a b c => .comp condP [toPR a, toPR b, toPR c]

theorem condP_ifz (k a b : Nat) : eval condP [k, a, b] = ifz k a b := by
  cases k with
  | zero => rfl
  | succ k => rfl

theorem toPR_eval (x : Nat) : (e : E) → eval (toPR e) [x] = den e x
  | .x => rfl
  | .c n => cst_eval [x] n
  | .fst e => by show eval fstP [eval (toPR e) [x]] = _; rw [fstP_eval, toPR_eval x e]; rfl
  | .snd e => by show eval sndP [eval (toPR e) [x]] = _; rw [sndP_eval, toPR_eval x e]; rfl
  | .pr a b => by show eval pairP [eval (toPR a) [x], eval (toPR b) [x]] = _; rw [pairP_eval, toPR_eval x a, toPR_eval x b]; rfl
  | .succ e => by show eval (toPR e) [x] + 1 = _; rw [toPR_eval x e]; rfl
  | .pred e => by show eval predP [eval (toPR e) [x]] = _; rw [predP_eval, toPR_eval x e]; rfl
  | .add a b => by show eval addPR [eval (toPR a) [x], eval (toPR b) [x]] = _; rw [addP_eval, toPR_eval x a, toPR_eval x b]; rfl
  | .sub a b => by show eval subP [eval (toPR a) [x], eval (toPR b) [x]] = _; rw [subP_eval, toPR_eval x a, toPR_eval x b]; rfl
  | .ite a b c => by
    show eval condP [eval (toPR a) [x], eval (toPR b) [x], eval (toPR c) [x]] = _
    rw [condP_ifz, toPR_eval x a, toPR_eval x b, toPR_eval x c]; rfl

/-! ## codes -/

def cT : Tm → Nat
  | .var i => pair 0 i
  | .lam b => pair 1 (cT b)
  | .app a b => pair 2 (pair (cT a) (cT b))

def cK : Task → Nat
  | .cd t => pair 0 (cT t)
  | .sh k c t => pair 1 (pair k (pair c (cT t)))
  | .su u k t => pair 2 (pair (cT u) (pair k (cT t)))

def cF : Fr → Nat
  | .lamK => pair 0 0
  | .app1 τ => pair 1 (cK τ)
  | .app2 r => pair 2 (cT r)
  | .beta1 u => pair 3 (cT u)
  | .beta2 r => pair 4 (cT r)

def cL : List Fr → Nat
  | [] => 0
  | f :: κ => pair (cF f) (cL κ) + 1

def cS : St → Nat
  | .ev τ κ => pair 0 (pair (cK τ) (cL κ))
  | .ret r κ => pair 1 (pair (cT r) (cL κ))
  | .chk r b n => pair 2 (pair (cT r) (pair (cT b) n))
  | .done n => pair 3 n

/-! ## the step function -/

def F' (e : E) : E := .fst e
def S' (e : E) : E := .snd e
def P' (a b : E) : E := .pr a b
def K' (n : Nat) : E := .c n
def cons' (f l : E) : E := .succ (.pr f l)
def sel3 (t a b c : E) : E := .ite t a (.ite (.pred t) b c)
def sel4 (t a b c d : E) : E := .ite t a (.ite (.pred t) b (.ite (.pred (.pred t)) c d))
def sel5 (t a b c d e : E) : E :=
  .ite t a (.ite (.pred t) b (.ite (.pred (.pred t)) c (.ite (.pred (.pred (.pred t))) d e)))

section
variable (body : E)

def lamKE : E := P' (K' 0) (K' 0)
def evK : E := S' body
def evT : E := F' body
def evD : E := S' (evT body)

-- cd
def cdA : E := F' (S' (evD body))
def cdU : E := S' (S' (evD body))
def cdGen : E := P' (K' 0) (P' (P' (K' 0) (cdA body)) (cons' (P' (K' 1) (P' (K' 0) (cdU body))) (evK body)))
def cdE : E := sel3 (F' (evD body))
  (P' (K' 1) (P' (evD body) (evK body)))
  (P' (K' 0) (P' (P' (K' 0) (S' (evD body))) (cons' lamKE (evK body))))
  (sel3 (F' (cdA body)) (cdGen body)
    (P' (K' 0) (P' (P' (K' 0) (S' (cdA body))) (cons' (P' (K' 3) (cdU body)) (evK body)))) (cdGen body))

-- sh / su share the layout (first, second, term)
def p1 : E := F' (evD body)
def p2 : E := F' (S' (evD body))
def p3 : E := S' (S' (evD body))

def shE : E := sel3 (F' (p3 body))
  (P' (K' 1) (P' (P' (K' 0) (.ite (.sub (p2 body) (S' (p3 body))) (.add (S' (p3 body)) (p1 body)) (S' (p3 body)))) (evK body)))
  (P' (K' 0) (P' (P' (K' 1) (P' (p1 body) (P' (.succ (p2 body)) (S' (p3 body))))) (cons' lamKE (evK body))))
  (P' (K' 0) (P' (P' (K' 1) (P' (p1 body) (P' (p2 body) (F' (S' (p3 body))))))
    (cons' (P' (K' 1) (P' (K' 1) (P' (p1 body) (P' (p2 body) (S' (S' (p3 body))))))) (evK body))))

def suE : E := sel3 (F' (p3 body))
  (.ite (.sub (p2 body) (S' (p3 body)))
    (.ite (.sub (S' (p3 body)) (p2 body))
      (P' (K' 0) (P' (P' (K' 1) (P' (p2 body) (P' (K' 0) (p1 body)))) (evK body)))
      (P' (K' 1) (P' (P' (K' 0) (.pred (S' (p3 body)))) (evK body))))
    (P' (K' 1) (P' (P' (K' 0) (S' (p3 body))) (evK body))))
  (P' (K' 0) (P' (P' (K' 2) (P' (p1 body) (P' (.succ (p2 body)) (S' (p3 body))))) (cons' lamKE (evK body))))
  (P' (K' 0) (P' (P' (K' 2) (P' (p1 body) (P' (p2 body) (F' (S' (p3 body))))))
    (cons' (P' (K' 1) (P' (K' 2) (P' (p1 body) (P' (p2 body) (S' (S' (p3 body))))))) (evK body))))

def evE : E := sel3 (F' (evT body)) (cdE body) (shE body) (suE body)

-- ret
def rR : E := F' body
def rK : E := S' body
def rF : E := F' (.pred (rK body))
def rK' : E := S' (.pred (rK body))
def rD : E := S' (rF body)
def evcdr (r : E) : E := P' (K' 0) (P' (P' (K' 0) r) (K' 0))

def topE : E := .ite (F' (rR body)) (evcdr (rR body))
  (.ite (.pred (F' (rR body)))
    (.ite (F' (S' (rR body))) (evcdr (rR body))
      (.ite (.pred (F' (S' (rR body)))) (P' (K' 2) (P' (rR body) (P' (S' (S' (rR body))) (K' 0)))) (evcdr (rR body))))
    (evcdr (rR body)))

def frameE : E := sel5 (F' (rF body))
  (P' (K' 1) (P' (P' (K' 1) (rR body)) (rK' body)))
  (P' (K' 0) (P' (rD body) (cons' (P' (K' 2) (rR body)) (rK' body))))
  (P' (K' 1) (P' (P' (K' 2) (P' (rD body) (rR body))) (rK' body)))
  (P' (K' 0) (P' (P' (K' 0) (rD body)) (cons' (P' (K' 4) (rR body)) (rK' body))))
  (P' (K' 0) (P' (P' (K' 2) (P' (rR body) (P' (K' 0) (rD body)))) (rK' body)))

def retE : E := .ite (rK body) (topE body) (frameE body)

-- chk
def kR : E := F' body
def kB : E := F' (S' body)
def kN : E := S' (S' body)
def kA : E := F' (S' (kB body))

def chkE : E := sel3 (F' (kB body))
  (.ite (S' (kB body)) (P' (K' 3) (kN body)) (evcdr (kR body)))
  (evcdr (kR body))
  (.ite (F' (kA body))
    (.ite (S' (kA body)) (evcdr (kR body))
      (.ite (.pred (S' (kA body))) (P' (K' 2) (P' (kR body) (P' (S' (S' (kB body))) (.succ (kN body))))) (evcdr (kR body))))
    (evcdr (kR body)))

end

def stepE : E := sel4 (F' .x) (evE (S' .x)) (retE (S' .x)) (chkE (S' .x)) .x

theorem sub1 (n : Nat) : n + 1 - 1 = n := rfl

theorem cT_var (i : Nat) : cT (.var i) = pair 0 i := rfl
theorem cT_lam (b : Tm) : cT (.lam b) = pair 1 (cT b) := rfl
theorem cT_app (a b : Tm) : cT (.app a b) = pair 2 (pair (cT a) (cT b)) := rfl
theorem cK_cd (t : Tm) : cK (.cd t) = pair 0 (cT t) := rfl
theorem cK_sh (k c : Nat) (t : Tm) : cK (.sh k c t) = pair 1 (pair k (pair c (cT t))) := rfl
theorem cK_su (u : Tm) (k : Nat) (t : Tm) : cK (.su u k t) = pair 2 (pair (cT u) (pair k (cT t))) := rfl
theorem cF_lamK : cF .lamK = pair 0 0 := rfl
theorem cF_app1 (τ : Task) : cF (.app1 τ) = pair 1 (cK τ) := rfl
theorem cF_app2 (r : Tm) : cF (.app2 r) = pair 2 (cT r) := rfl
theorem cF_beta1 (r : Tm) : cF (.beta1 r) = pair 3 (cT r) := rfl
theorem cF_beta2 (r : Tm) : cF (.beta2 r) = pair 4 (cT r) := rfl
theorem cL_nil : cL [] = 0 := rfl
theorem cL_cons (f : Fr) (κ : List Fr) : cL (f :: κ) = pair (cF f) (cL κ) + 1 := rfl
theorem cS_ev (τ : Task) (κ : List Fr) : cS (.ev τ κ) = pair 0 (pair (cK τ) (cL κ)) := rfl
theorem cS_ret (r : Tm) (κ : List Fr) : cS (.ret r κ) = pair 1 (pair (cT r) (cL κ)) := rfl
theorem cS_chk (r b : Tm) (n : Nat) : cS (.chk r b n) = pair 2 (pair (cT r) (pair (cT b) n)) := rfl
theorem cS_done (n : Nat) : cS (.done n) = pair 3 n := rfl

macro "evstep" : tactic => `(tactic| (repeat (first | unfold stepE | unfold sel3 | unfold sel4 | unfold sel5 | unfold F' | unfold S' | unfold P' | unfold K' | unfold cons' | unfold lamKE | unfold evE | unfold retE | unfold chkE | unfold cdE | unfold shE | unfold suE | unfold cdGen | unfold cdA | unfold cdU | unfold evK | unfold evT | unfold evD | unfold p1 | unfold p2 | unfold p3 | unfold rR | unfold rK | unfold rF | unfold rK' | unfold rD | unfold evcdr | unfold topE | unfold frameE | unfold kR | unfold kB | unfold kN | unfold kA | unfold den | rw [cS_ev] | rw [cS_ret] | rw [cS_chk] | rw [cS_done] | rw [cK_cd] | rw [cK_sh] | rw [cK_su] | rw [cL_cons] | rw [cL_nil] | rw [cF_lamK] | rw [cF_app1] | rw [cF_app2] | rw [cF_beta1] | rw [cF_beta2] | rw [cT_var] | rw [cT_lam] | rw [cT_app] | rw [fstU_pair] | rw [sndU_pair] | rw [sub1])))

theorem sub_zero' {a b : Nat} (h : a ≤ b) : a - b = 0 := by
  induction h with
  | refl => exact Nat.sub_self a
  | step _ ih => rw [Nat.sub_succ, ih]; rfl

theorem sub_pos' {a b : Nat} (h : a < b) : ∃ d, b - a = d + 1 := by
  obtain ⟨d, hd⟩ := LibGcd.le_dest h
  exact ⟨d, by rw [hd, show a + 1 + d = a + (d + 1) by lib_nat]; exact add_sub_left' a (d + 1)⟩

theorem shf_code (k c i : Nat) : ifz (c - i) (i + k) i = shf k c i := by
  cases Nat.lt_or_ge i c with
  | inl hl => obtain ⟨d, hd⟩ := sub_pos' hl; rw [hd, shf_lt hl]; rfl
  | inr hg => rw [sub_zero' hg, shf_ge hg]; rfl

set_option maxHeartbeats 4000000 in
theorem sc0 {v1 v2} : den stepE (cS (.ev (.cd (.var v1)) v2)) = cS (mstep (.ev (.cd (.var v1)) v2)) := by evstep; rfl

set_option maxHeartbeats 4000000 in
theorem sc1 {v1 v2} : den stepE (cS (.ev (.cd (.lam v1)) v2)) = cS (mstep (.ev (.cd (.lam v1)) v2)) := by evstep; rfl

set_option maxHeartbeats 4000000 in
theorem sc2 {v1 v2 v3} : den stepE (cS (.ev (.cd (.app (.lam v1) v2)) v3)) = cS (mstep (.ev (.cd (.app (.lam v1) v2)) v3)) := by evstep; rfl

set_option maxHeartbeats 4000000 in
theorem sc3 {v1 v2 v3} : den stepE (cS (.ev (.cd (.app (.var v1) v2)) v3)) = cS (mstep (.ev (.cd (.app (.var v1) v2)) v3)) := by evstep; rfl

set_option maxHeartbeats 4000000 in
theorem sc4 {v1 v2 v3 v4} : den stepE (cS (.ev (.cd (.app (.app v1 v2) v3)) v4)) = cS (mstep (.ev (.cd (.app (.app v1 v2) v3)) v4)) := by evstep; rfl

set_option maxHeartbeats 4000000 in
theorem sc5 {k c i v1} : den stepE (cS (.ev (.sh k c (.var i)) v1)) = cS (mstep (.ev (.sh k c (.var i)) v1)) := by evstep; rw [shf_code]; rfl

set_option maxHeartbeats 4000000 in
theorem sc6 {v1 v2 v3 v4} : den stepE (cS (.ev (.sh v1 v2 (.lam v3)) v4)) = cS (mstep (.ev (.sh v1 v2 (.lam v3)) v4)) := by evstep; rfl

set_option maxHeartbeats 4000000 in
theorem sc7 {v1 v2 v3 v4 v5} : den stepE (cS (.ev (.sh v1 v2 (.app v3 v4)) v5)) = cS (mstep (.ev (.sh v1 v2 (.app v3 v4)) v5)) := by evstep; rfl

set_option maxHeartbeats 4000000 in
theorem sc8 {u k i κ} : den stepE (cS (.ev (.su u k (.var i)) κ)) = cS (mstep (.ev (.su u k (.var i)) κ)) := by
    evstep
    show _ = cS (cond (Nat.blt i k) (.ret (.var i) κ) (cond (bq i k) (.ev (.sh k 0 u) κ) (.ret (.var (i - 1)) κ)))
    cases Nat.lt_or_ge i k with
    | inl hl => obtain ⟨d, hd⟩ := sub_pos' hl; rw [hd, blt_t hl]; rfl
    | inr hg =>
      rw [sub_zero' hg, blt_f hg]
      cases er_sub.le_cases' hg with
      | inl e => rw [e, Nat.sub_self, bq_self]; rfl
      | inr hl =>
        obtain ⟨d, hd⟩ := sub_pos' hl
        rw [hd, bq_ne i k (fun e => Nat.lt_irrefl _ (e ▸ hl))]; rfl

set_option maxHeartbeats 4000000 in
theorem sc9 {v1 v2 v3 v4} : den stepE (cS (.ev (.su v1 v2 (.lam v3)) v4)) = cS (mstep (.ev (.su v1 v2 (.lam v3)) v4)) := by evstep; rfl

set_option maxHeartbeats 4000000 in
theorem sc10 {v1 v2 v3 v4 v5} : den stepE (cS (.ev (.su v1 v2 (.app v3 v4)) v5)) = cS (mstep (.ev (.su v1 v2 (.app v3 v4)) v5)) := by evstep; rfl

set_option maxHeartbeats 4000000 in
theorem sc11 {v1 v2} : den stepE (cS (.ret v1 (.lamK :: v2))) = cS (mstep (.ret v1 (.lamK :: v2))) := by evstep; rfl

set_option maxHeartbeats 4000000 in
theorem sc12 {v1 v2 v3} : den stepE (cS (.ret v1 (.app1 v2 :: v3))) = cS (mstep (.ret v1 (.app1 v2 :: v3))) := by evstep; rfl

set_option maxHeartbeats 4000000 in
theorem sc13 {v1 v2 v3} : den stepE (cS (.ret v1 (.app2 v2 :: v3))) = cS (mstep (.ret v1 (.app2 v2 :: v3))) := by evstep; rfl

set_option maxHeartbeats 4000000 in
theorem sc14 {v1 v2 v3} : den stepE (cS (.ret v1 (.beta1 v2 :: v3))) = cS (mstep (.ret v1 (.beta1 v2 :: v3))) := by evstep; rfl

set_option maxHeartbeats 4000000 in
theorem sc15 {v1 v2 v3} : den stepE (cS (.ret v1 (.beta2 v2 :: v3))) = cS (mstep (.ret v1 (.beta2 v2 :: v3))) := by evstep; rfl

set_option maxHeartbeats 4000000 in
theorem sc16 {v1} : den stepE (cS (.ret (.lam (.lam v1)) [])) = cS (mstep (.ret (.lam (.lam v1)) [])) := by evstep; rfl

set_option maxHeartbeats 4000000 in
theorem sc17 {v1} : den stepE (cS (.ret (.lam (.var v1)) [])) = cS (mstep (.ret (.lam (.var v1)) [])) := by evstep; rfl

set_option maxHeartbeats 4000000 in
theorem sc18 {v1 v2} : den stepE (cS (.ret (.lam (.app v1 v2)) [])) = cS (mstep (.ret (.lam (.app v1 v2)) [])) := by evstep; rfl

set_option maxHeartbeats 4000000 in
theorem sc19 {v1} : den stepE (cS (.ret (.var v1) [])) = cS (mstep (.ret (.var v1) [])) := by evstep; rfl

set_option maxHeartbeats 4000000 in
theorem sc20 {v1 v2} : den stepE (cS (.ret (.app v1 v2) [])) = cS (mstep (.ret (.app v1 v2) [])) := by evstep; rfl

set_option maxHeartbeats 4000000 in
theorem sc21 {v1 v2} : den stepE (cS (.chk v1 (.var 0) v2)) = cS (mstep (.chk v1 (.var 0) v2)) := by evstep; rfl

set_option maxHeartbeats 4000000 in
theorem sc22 {v1 v2 v3} : den stepE (cS (.chk v1 (.var (v2 + 1)) v3)) = cS (mstep (.chk v1 (.var (v2 + 1)) v3)) := by evstep; rfl

set_option maxHeartbeats 4000000 in
theorem sc23 {v1 v2 v3} : den stepE (cS (.chk v1 (.lam v2) v3)) = cS (mstep (.chk v1 (.lam v2) v3)) := by evstep; rfl

set_option maxHeartbeats 4000000 in
theorem sc24 {v1 v2 v3} : den stepE (cS (.chk v1 (.app (.var 1) v2) v3)) = cS (mstep (.chk v1 (.app (.var 1) v2) v3)) := by evstep; rfl

set_option maxHeartbeats 4000000 in
theorem sc25 {v1 v2 v3} : den stepE (cS (.chk v1 (.app (.var 0) v2) v3)) = cS (mstep (.chk v1 (.app (.var 0) v2) v3)) := by evstep; rfl

set_option maxHeartbeats 4000000 in
theorem sc26 {v1 v2 v3 v4} : den stepE (cS (.chk v1 (.app (.var (v2 + 2)) v3) v4)) = cS (mstep (.chk v1 (.app (.var (v2 + 2)) v3) v4)) := by evstep; rfl

set_option maxHeartbeats 4000000 in
theorem sc27 {v1 v2 v3 v4} : den stepE (cS (.chk v1 (.app (.lam v2) v3) v4)) = cS (mstep (.chk v1 (.app (.lam v2) v3) v4)) := by evstep; rfl

set_option maxHeartbeats 4000000 in
theorem sc28 {v1 v2 v3 v4 v5} : den stepE (cS (.chk v1 (.app (.app v2 v3) v4) v5)) = cS (mstep (.chk v1 (.app (.app v2 v3) v4) v5)) := by evstep; rfl

set_option maxHeartbeats 4000000 in
theorem sc29 {v1} : den stepE (cS (.done v1)) = cS (mstep (.done v1)) := by evstep; rfl

/-- the arithmetised step is the machine step -/
theorem step_code : (s : St) → den stepE (cS s) = cS (mstep s)
  | .ev (.cd (.var _)) _ => sc0
  | .ev (.cd (.lam _)) _ => sc1
  | .ev (.cd (.app (.lam _) _)) _ => sc2
  | .ev (.cd (.app (.var _) _)) _ => sc3
  | .ev (.cd (.app (.app _ _) _)) _ => sc4
  | .ev (.sh _ _ (.var _)) _ => sc5
  | .ev (.sh _ _ (.lam _)) _ => sc6
  | .ev (.sh _ _ (.app _ _)) _ => sc7
  | .ev (.su _ _ (.var _)) _ => sc8
  | .ev (.su _ _ (.lam _)) _ => sc9
  | .ev (.su _ _ (.app _ _)) _ => sc10
  | .ret _ (.lamK :: _) => sc11
  | .ret _ (.app1 _ :: _) => sc12
  | .ret _ (.app2 _ :: _) => sc13
  | .ret _ (.beta1 _ :: _) => sc14
  | .ret _ (.beta2 _ :: _) => sc15
  | .ret (.lam (.lam _)) [] => sc16
  | .ret (.lam (.var _)) [] => sc17
  | .ret (.lam (.app _ _)) [] => sc18
  | .ret (.var _) [] => sc19
  | .ret (.app _ _) [] => sc20
  | .chk _ (.var 0) _ => sc21
  | .chk _ (.var (_ + 1)) _ => sc22
  | .chk _ (.lam _) _ => sc23
  | .chk _ (.app (.var 1) _) _ => sc24
  | .chk _ (.app (.var 0) _) _ => sc25
  | .chk _ (.app (.var (_ + 2)) _) _ => sc26
  | .chk _ (.app (.lam _) _) _ => sc27
  | .chk _ (.app (.app _ _) _) _ => sc28
  | .done _ => sc29

end LM

end Found

#print axioms Found.LM.toPR_eval
#print axioms Found.LM.shf_code
#print axioms Found.LM.step_code
#print axioms Found.LM.condP_ifz
#print axioms Found.LM.sub1
#print axioms Found.LM.cT_var
#print axioms Found.LM.cT_lam
#print axioms Found.LM.cT_app
#print axioms Found.LM.cK_cd
#print axioms Found.LM.cK_sh
#print axioms Found.LM.cK_su
#print axioms Found.LM.cF_lamK
#print axioms Found.LM.cF_app1
#print axioms Found.LM.cF_app2
#print axioms Found.LM.cF_beta1
#print axioms Found.LM.cF_beta2
#print axioms Found.LM.cL_nil
#print axioms Found.LM.cL_cons
#print axioms Found.LM.cS_ev
#print axioms Found.LM.cS_ret
#print axioms Found.LM.cS_chk
#print axioms Found.LM.cS_done
#print axioms Found.LM.sub_zero'
#print axioms Found.LM.sub_pos'
#print axioms Found.LM.sc0
#print axioms Found.LM.sc1
#print axioms Found.LM.sc2
#print axioms Found.LM.sc3
#print axioms Found.LM.sc4
#print axioms Found.LM.sc5
#print axioms Found.LM.sc6
#print axioms Found.LM.sc7
#print axioms Found.LM.sc8
#print axioms Found.LM.sc9
#print axioms Found.LM.sc10
#print axioms Found.LM.sc11
#print axioms Found.LM.sc12
#print axioms Found.LM.sc13
#print axioms Found.LM.sc14
#print axioms Found.LM.sc15
#print axioms Found.LM.sc16
#print axioms Found.LM.sc17
#print axioms Found.LM.sc18
#print axioms Found.LM.sc19
#print axioms Found.LM.sc20
#print axioms Found.LM.sc21
#print axioms Found.LM.sc22
#print axioms Found.LM.sc23
#print axioms Found.LM.sc24
#print axioms Found.LM.sc25
#print axioms Found.LM.sc26
#print axioms Found.LM.sc27
#print axioms Found.LM.sc28
#print axioms Found.LM.sc29
