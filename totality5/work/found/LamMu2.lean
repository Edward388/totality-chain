/-
  Line λ → μ, part 2. found/LamMu2 — a flat machine (no recursion in its
  step) computing iterated complete development: tasks cd t / sh k c t /
  su u k t evaluated with an explicit stack of frames; every task reaches
  its value (task_run); at the top level the machine checks whether the
  current term is a Church numeral (walking down its body) and either stops
  with its value or develops once more.  If some development cd^d t is a
  numeral, the machine stops, with the value of a numeral among the
  developments (loop_halts); for a λ-term reducing to church k it stops with
  k (machine_value).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.LamMu1

namespace Found

namespace LM

open UL RC

inductive Task where
  | cd : Tm → Task
  | sh : Nat → Nat → Tm → Task
  | su : Tm → Nat → Tm → Task

def val : Task → Tm
  | .cd t => cdN t
  | .sh k c t => shN k c t
  | .su u k t => suN u k t

inductive Fr where
  | lamK : Fr
  | app1 : Task → Fr
  | app2 : Tm → Fr
  | beta1 : Tm → Fr
  | beta2 : Tm → Fr

inductive St where
  | ev : Task → List Fr → St
  | ret : Tm → List Fr → St
  | chk : Tm → Tm → Nat → St
  | done : Nat → St

/-- the numeral check on the body of λλ.body -/
def chkStep (r : Tm) (n : Nat) : Tm → St
  | .var 0 => .done n
  | .var (_ + 1) => .ev (.cd r) []
  | .lam _ => .ev (.cd r) []
  | .app (.var 1) b => .chk r b (n + 1)
  | .app (.var 0) _ => .ev (.cd r) []
  | .app (.var (_ + 2)) _ => .ev (.cd r) []
  | .app (.lam _) _ => .ev (.cd r) []
  | .app (.app _ _) _ => .ev (.cd r) []

def topStep : Tm → St
  | .lam (.lam b) => .chk (.lam (.lam b)) b 0
  | .lam (.var i) => .ev (.cd (.lam (.var i))) []
  | .lam (.app a b) => .ev (.cd (.lam (.app a b))) []
  | .var i => .ev (.cd (.var i)) []
  | .app a b => .ev (.cd (.app a b)) []

def mstep : St → St
  | .ev (.cd (.var i)) κ => .ret (.var i) κ
  | .ev (.cd (.lam b)) κ => .ev (.cd b) (.lamK :: κ)
  | .ev (.cd (.app (.lam b) u)) κ => .ev (.cd b) (.beta1 u :: κ)
  | .ev (.cd (.app (.var i) u)) κ => .ev (.cd (.var i)) (.app1 (.cd u) :: κ)
  | .ev (.cd (.app (.app a b) u)) κ => .ev (.cd (.app a b)) (.app1 (.cd u) :: κ)
  | .ev (.sh k c (.var i)) κ => .ret (.var (shf k c i)) κ
  | .ev (.sh k c (.lam b)) κ => .ev (.sh k (c + 1) b) (.lamK :: κ)
  | .ev (.sh k c (.app a b)) κ => .ev (.sh k c a) (.app1 (.sh k c b) :: κ)
  | .ev (.su u k (.var i)) κ =>
      cond (Nat.blt i k) (.ret (.var i) κ) (cond (bq i k) (.ev (.sh k 0 u) κ) (.ret (.var (i - 1)) κ))
  | .ev (.su u k (.lam b)) κ => .ev (.su u (k + 1) b) (.lamK :: κ)
  | .ev (.su u k (.app a b)) κ => .ev (.su u k a) (.app1 (.su u k b) :: κ)
  | .ret r (.lamK :: κ) => .ret (.lam r) κ
  | .ret r (.app1 τ :: κ) => .ev τ (.app2 r :: κ)
  | .ret r (.app2 r1 :: κ) => .ret (.app r1 r) κ
  | .ret r (.beta1 u :: κ) => .ev (.cd u) (.beta2 r :: κ)
  | .ret v (.beta2 r :: κ) => .ev (.su v 0 r) κ
  | .ret r [] => topStep r
  | .chk r b n => chkStep r n b
  | .done n => .done n

inductive MR' : St → St → Prop where
  | refl (s : St) : MR' s s
  | step {s t : St} : MR' (mstep s) t → MR' s t

theorem mtrans {a b c : St} (h1 : MR' a b) (h2 : MR' b c) : MR' a c := by
  induction h1 with
  | refl => exact h2
  | step _ ih => exact .step (ih h2)

theorem m1 {s t : St} (h : mstep s = t) : MR' s t := .step (h ▸ .refl _)

/-! ## every task reaches its value -/

theorem sh_run : (t : Tm) → (k c : Nat) → (κ : List Fr) → MR' (.ev (.sh k c t) κ) (.ret (shN k c t) κ)
  | .var _, _, _, _ => m1 rfl
  | .lam b, k, c, κ => .step (mtrans (sh_run b k (c + 1) (.lamK :: κ)) (m1 rfl))
  | .app a b, k, c, _ => .step (mtrans (sh_run a k c _) (.step (mtrans (sh_run b k c _) (m1 rfl))))

theorem su_run (u : Tm) : (t : Tm) → (k : Nat) → (κ : List Fr) → MR' (.ev (.su u k t) κ) (.ret (suN u k t) κ)
  | .var i, k, κ => by
    show MR' _ (.ret (vcase i k u) κ)
    refine .step ?_
    show MR' (cond (Nat.blt i k) _ _) _
    unfold vcase
    cases Nat.blt i k with
    | true => exact .refl _
    | false =>
      cases bq i k with
      | true => exact sh_run u k 0 κ
      | false => exact .refl _
  | .lam b, k, κ => .step (mtrans (su_run u b (k + 1) (.lamK :: κ)) (m1 rfl))
  | .app a b, k, κ => .step (mtrans (su_run u a k _) (.step (mtrans (su_run u b k _) (m1 rfl))))

theorem cd_run : (t : Tm) → (κ : List Fr) → MR' (.ev (.cd t) κ) (.ret (cdN t) κ)
  | .var _, _ => m1 rfl
  | .lam b, κ => .step (mtrans (cd_run b (.lamK :: κ)) (m1 rfl))
  | .app (.lam b) u, κ => .step (mtrans (cd_run b _) (.step (mtrans (cd_run u _) (.step (su_run _ _ 0 κ)))))
  | .app (.var i) u, _ => .step (mtrans (cd_run (.var i) _) (.step (mtrans (cd_run u _) (m1 rfl))))
  | .app (.app a b) u, _ => .step (mtrans (cd_run (.app a b) _) (.step (mtrans (cd_run u _) (m1 rfl))))

theorem task_run (τ : Task) (κ : List Fr) : MR' (.ev τ κ) (.ret (val τ) κ) := by
  cases τ with
  | cd t => exact cd_run t κ
  | sh k c t => exact sh_run t k c κ
  | su u k t => exact su_run u t k κ

/-! ## the numeral check and the loop -/

theorem chk_run (r : Tm) : (b : Tm) → (n : Nat) →
    (∃ m, b = iterN m ∧ MR' (.chk r b n) (.done (n + m))) ∨
    ((∀ m, b ≠ iterN m) ∧ MR' (.chk r b n) (.ev (.cd r) []))
  | .var 0, n => Or.inl ⟨0, rfl, m1 rfl⟩
  | .var (_ + 1), _ => Or.inr ⟨fun m e => by
      cases m with
      | zero => exact Nat.noConfusion (Tm.var.inj e)
      | succ m => exact Tm.noConfusion e, m1 rfl⟩
  | .lam _, _ => Or.inr ⟨fun m e => by cases m <;> exact Tm.noConfusion e, m1 rfl⟩
  | .app (.var 1) b, n => match chk_run r b (n + 1) with
    | Or.inl ⟨m, e, h⟩ => Or.inl ⟨m + 1, by rw [e]; rfl, .step (by rw [show n + (m + 1) = n + 1 + m by rw [Nat.add_assoc, Nat.add_comm 1 m]]; exact h)⟩
    | Or.inr ⟨ne, h⟩ => Or.inr ⟨fun m e => by
        cases m with
        | zero => exact Tm.noConfusion e
        | succ m => exact ne m (Tm.app.inj e).2, .step h⟩
  | .app (.var 0) _, _ => Or.inr ⟨fun m e => by
      cases m with
      | zero => exact Tm.noConfusion e
      | succ m => exact Nat.noConfusion (Tm.var.inj (Tm.app.inj e).1), m1 rfl⟩
  | .app (.var (_ + 2)) _, _ => Or.inr ⟨fun m e => by
      cases m with
      | zero => exact Tm.noConfusion e
      | succ m => exact Nat.noConfusion (Nat.succ.inj (Tm.var.inj (Tm.app.inj e).1)), m1 rfl⟩
  | .app (.lam _) _, _ => Or.inr ⟨fun m e => by
      cases m with
      | zero => exact Tm.noConfusion e
      | succ m => exact Tm.noConfusion (Tm.app.inj e).1, m1 rfl⟩
  | .app (.app _ _) _, _ => Or.inr ⟨fun m e => by
      cases m with
      | zero => exact Tm.noConfusion e
      | succ m => exact Tm.noConfusion (Tm.app.inj e).1, m1 rfl⟩

theorem top_run (r : Tm) :
    (∃ m, r = churchN m ∧ MR' (.ret r []) (.done m)) ∨
    ((∀ m, r ≠ churchN m) ∧ MR' (.ret r []) (.ret (cdN r) [])) := by
  match r with
  | .lam (.lam b) =>
    match chk_run (.lam (.lam b)) b 0 with
    | Or.inl ⟨m, e, h⟩ => exact Or.inl ⟨m, by rw [e]; rfl, .step (by rw [Nat.zero_add] at h; exact h)⟩
    | Or.inr ⟨ne, h⟩ => exact Or.inr ⟨fun m e => ne m (Tm.lam.inj (Tm.lam.inj e)), .step (mtrans h (cd_run _ []))⟩
  | .lam (.var _) => exact Or.inr ⟨fun m e => Tm.noConfusion (Tm.lam.inj e), .step (cd_run _ [])⟩
  | .lam (.app _ _) => exact Or.inr ⟨fun m e => Tm.noConfusion (Tm.lam.inj e), .step (cd_run _ [])⟩
  | .var _ => exact Or.inr ⟨fun m e => Tm.noConfusion e, .step (cd_run _ [])⟩
  | .app _ _ => exact Or.inr ⟨fun m e => Tm.noConfusion e, .step (cd_run _ [])⟩

/-- if some development is a numeral, the machine stops with a numeral among the developments -/
theorem loop_halts : (d : Nat) → (r : Tm) → (k : Nat) → cdNi d r = churchN k →
    ∃ m d', MR' (.ret r []) (.done m) ∧ cdNi d' r = churchN m
  | 0, r, k, h => match top_run r with
    | Or.inl ⟨m, e, hm⟩ => ⟨m, 0, hm, e⟩
    | Or.inr ⟨ne, _⟩ => absurd h (ne k)
  | d + 1, r, k, h => match top_run r with
    | Or.inl ⟨m, e, hm⟩ => ⟨m, 0, hm, e⟩
    | Or.inr ⟨_, hm⟩ => match loop_halts d (cdN r) k h with
      | ⟨m, d', h1, h2⟩ => ⟨m, d' + 1, mtrans hm h1, h2⟩

/-- a λ-term reducing to church k drives the machine to stop with k -/
theorem machine_value {n : List Unit} {t : T n} {k : Nat} (h : Star Beta t (church k)) :
    MR' (.ret (er t) []) (.done k) :=
  match cd_reaches h with
  | ⟨d, e⟩ => match loop_halts d (er t) k (by rw [← er_cdi, e, er_church]) with
    | ⟨m, d', h1, h2⟩ => numeral_unique h d' m h2 ▸ h1

end LM

end Found

#print axioms Found.LM.sh_run
#print axioms Found.LM.su_run
#print axioms Found.LM.cd_run
#print axioms Found.LM.task_run
#print axioms Found.LM.chk_run
#print axioms Found.LM.top_run
#print axioms Found.LM.loop_halts
#print axioms Found.LM.machine_value
#print axioms Found.LM.mtrans
#print axioms Found.LM.m1
