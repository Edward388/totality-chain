/-
  T179, sequentialization, part 1. found/Seq1 — MLL proof structures as
  numbered graphs and their switchings:
  * a net: vertices 0 … n−1, each an atom, a ⊗ or a ⅋ with two children,
    atoms paired by axiom links, every vertex labelled by its formula;
  * a switching chooses one premise of each ⅋; the switching graph has the
    axiom edges, both ⊗ edges and the chosen ⅋ edge;
  * correctness (Danos–Regnier, as in found/DRSound): every switching graph
    is connected and has n − 1 edges (the weight w counts the edges below
    each vertex, an axiom edge at its smaller end);
  * sums over 0 … n−1 with indicator functions of finite lists, and the exit
    lemma: a path from inside a set to outside crosses an edge leaving it.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.ProofNets

namespace Found

namespace SQ

open PN

inductive Kd where
  | atm : Kd
  | ten : Kd
  | par : Kd

structure Net where
  n : Nat
  kd : Nat → Kd
  lc : Nat → Nat
  rc : Nat → Nat
  ax : Nat → Nat
  lab : Nat → F

variable (N : Net)

/-- c is a premise of the link with conclusion u -/
def Child (c u : Nat) : Prop := u < N.n ∧ (N.kd u = .ten ∨ N.kd u = .par) ∧ (c = N.lc u ∨ c = N.rc u)

structure WF : Prop where
  ch : ∀ v, v < N.n → (N.kd v = .ten ∨ N.kd v = .par) →
    N.lc v < N.n ∧ N.rc v < N.n ∧ N.lc v ≠ N.rc v
  labT : ∀ v, v < N.n → N.kd v = .ten → N.lab v = .tensor (N.lab (N.lc v)) (N.lab (N.rc v))
  labP : ∀ v, v < N.n → N.kd v = .par → N.lab v = .par (N.lab (N.lc v)) (N.lab (N.rc v))
  axw : ∀ v, v < N.n → N.kd v = .atm →
    N.ax v < N.n ∧ N.ax v ≠ v ∧ N.ax (N.ax v) = v ∧ N.kd (N.ax v) = .atm ∧ N.lab (N.ax v) = dual (N.lab v)
  atl : ∀ v, v < N.n → N.kd v = .atm → ∃ k, N.lab v = .pos k ∨ N.lab v = .neg k
  par1 : ∀ c u u', Child N c u → Child N c u' → u = u'

/-! ## switching graphs -/

def sel (s : Nat → Bool) (y : Nat) : Nat := cond (s y) (N.lc y) (N.rc y)

def Edge (s : Nat → Bool) (x y : Nat) : Prop :=
  (Child N x y ∧ (N.kd y = .ten ∨ (N.kd y = .par ∧ x = sel N s y))) ∨ (x < N.n ∧ N.kd x = .atm ∧ y = N.ax x)

inductive Conn (s : Nat → Bool) : Nat → Nat → Prop where
  | refl (x : Nat) : Conn s x x
  | step {x y z : Nat} : (Edge N s x y ∨ Edge N s y x) → Conn s y z → Conn s x z

theorem conn_trans {s : Nat → Bool} {x y z : Nat} (h1 : Conn N s x y) (h2 : Conn N s y z) : Conn N s x z := by
  induction h1 with
  | refl => exact h2
  | step e _ ih => exact .step e (ih h2)

theorem conn_symm {s : Nat → Bool} {x y : Nat} (h : Conn N s x y) : Conn N s y x := by
  induction h with
  | refl => exact .refl _
  | step e _ ih => exact conn_trans N ih (.step (e.elim Or.inr Or.inl) (.refl _))

/-- a path from p to ¬p crosses an edge -/
theorem exit (s : Nat → Bool) (p : Nat → Bool) {x y : Nat} (h : Conn N s x y) (hx : p x = true) (hy : p y = false) :
    ∃ a b, p a = true ∧ p b = false ∧ (Edge N s a b ∨ Edge N s b a) := by
  induction h with
  | refl => exact absurd (hx.symm.trans hy) (fun e => Bool.noConfusion e)
  | @step x' y' _ e _ ih =>
    match hp : p y' with
    | true => exact ih hp hy
    | false => exact ⟨x', y', hx, hp, e⟩

/-! ## weights and correctness -/

def w (v : Nat) : Nat :=
  match N.kd v with
  | .atm => match Nat.decLt v (N.ax v) with
    | isTrue _ => 1
    | isFalse _ => 0
  | .ten => 2
  | .par => 1

def sumR (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => sumR f k + f k

structure Correct : Prop where
  conn : ∀ s x y, x < N.n → y < N.n → Conn N s x y
  count : sumR (w N) N.n + 1 = N.n

/-! ## sums -/

theorem sumR_congr {f g : Nat → Nat} : (n : Nat) → (∀ v, v < n → f v = g v) → sumR f n = sumR g n
  | 0, _ => rfl
  | k + 1, h => by
    show sumR f k + f k = sumR g k + g k
    rw [sumR_congr k (fun v hv => h v (Nat.lt_succ_of_lt hv)), h k (Nat.lt_succ_self k)]

theorem sumR_add (f g : Nat → Nat) : (n : Nat) → sumR (fun v => f v + g v) n = sumR f n + sumR g n
  | 0 => rfl
  | k + 1 => by
    show sumR (fun v => f v + g v) k + (f k + g k) = sumR f k + f k + (sumR g k + g k)
    rw [sumR_add f g k, Nat.add_add_add_comm]

theorem sumR_zero : (n : Nat) → sumR (fun _ => 0) n = 0
  | 0 => rfl
  | k + 1 => by show sumR (fun _ => 0) k + 0 = 0; rw [sumR_zero k]

def eqB (v x : Nat) : Bool :=
  match Nat.decEq v x with
  | isTrue _ => true
  | isFalse _ => false

theorem eqB_self (x : Nat) : eqB x x = true := by
  unfold eqB
  match Nat.decEq x x with
  | isTrue _ => rfl
  | isFalse h => exact absurd rfl h

theorem eqB_ne {v x : Nat} (h : v ≠ x) : eqB v x = false := by
  unfold eqB
  match Nat.decEq v x with
  | isTrue e => exact absurd e h
  | isFalse _ => rfl

theorem eqB_eq {v x : Nat} (h : eqB v x = true) : v = x := by
  unfold eqB at h
  match Nat.decEq v x, h with
  | isTrue e, _ => exact e

theorem sumR_single (f : Nat → Nat) (x : Nat) : (n : Nat) → x < n → sumR (fun v => cond (eqB v x) (f v) 0) n = f x
  | 0, h => absurd h (Nat.not_lt_zero x)
  | k + 1, h => by
    show sumR (fun v => cond (eqB v x) (f v) 0) k + cond (eqB k x) (f k) 0 = f x
    cases Nat.lt_or_ge x k with
    | inl hl =>
      rw [sumR_single f x k hl, eqB_ne (Nat.ne_of_gt hl)]
      rfl
    | inr hg =>
      have e : x = k := Nat.le_antisymm (Nat.le_of_lt_succ h) hg
      have hz : ∀ v, v < k → cond (eqB v x) (f v) 0 = 0 := fun v hv => by
        have hne : v ≠ x := fun e' => Nat.lt_irrefl k (by rw [e', e] at hv; exact hv)
        rw [eqB_ne hne]; rfl
      rw [sumR_congr k hz, sumR_zero, e, eqB_self]
      exact Nat.zero_add _

/-! ## lists of vertices -/

def inl (x : Nat) : List Nat → Bool
  | [] => false
  | a :: l => cond (eqB x a) true (inl x l)

theorem inl_of_mem {x : Nat} : {l : List Nat} → x ∈ l → inl x l = true
  | _ :: _, .head _ => by show cond (eqB x x) true _ = true; rw [eqB_self]; rfl
  | a :: _, .tail _ m => by
    show cond (eqB x a) true _ = true
    cases eqB x a with
    | true => rfl
    | false => exact inl_of_mem m

theorem mem_of_inl {x : Nat} : {l : List Nat} → inl x l = true → x ∈ l
  | [], h => Bool.noConfusion h
  | a :: l, h => by
    match he : eqB x a with
    | true => rw [eqB_eq he]; exact .head _
    | false =>
      have h' : inl x l = true := by
        have : cond (eqB x a) true (inl x l) = true := h
        rw [he] at this; exact this
      exact .tail _ (mem_of_inl h')

theorem inl_false {x : Nat} {l : List Nat} (h : ¬ x ∈ l) : inl x l = false := by
  match he : inl x l with
  | true => exact absurd (mem_of_inl he) h
  | false => rfl

def Nd : List Nat → Prop
  | [] => True
  | a :: l => ¬ a ∈ l ∧ Nd l

def sumL (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | a :: l => f a + sumL f l

def AllLt (n : Nat) (l : List Nat) : Prop := ∀ x, x ∈ l → x < n

theorem sumR_mem (f : Nat → Nat) (n : Nat) : (B : List Nat) → Nd B → AllLt n B →
    sumR (fun v => cond (inl v B) (f v) 0) n = sumL f B
  | [], _, _ => sumR_zero n
  | x :: B, hd, hl => by
    have e : ∀ v, v < n → cond (inl v (x :: B)) (f v) 0 = cond (eqB v x) (f v) 0 + cond (inl v B) (f v) 0 :=
      fun v _ => by
        show cond (cond (eqB v x) true (inl v B)) (f v) 0 = _
        match hv : eqB v x with
        | true =>
          rw [eqB_eq hv, inl_false hd.1]
          rfl
        | false => show cond (inl v B) (f v) 0 = 0 + cond (inl v B) (f v) 0; rw [Nat.zero_add]
    rw [sumR_congr n e, sumR_add, sumR_single f x n (hl x (.head _)),
      sumR_mem f n B hd.2 (fun y m => hl y (.tail _ m))]
    rfl

end SQ

end Found

#print axioms Found.SQ.conn_symm
#print axioms Found.SQ.exit
#print axioms Found.SQ.sumR_add
#print axioms Found.SQ.sumR_single
#print axioms Found.SQ.sumR_mem
#print axioms Found.SQ.conn_trans
#print axioms Found.SQ.sumR_congr
#print axioms Found.SQ.sumR_zero
#print axioms Found.SQ.eqB_self
#print axioms Found.SQ.eqB_ne
#print axioms Found.SQ.eqB_eq
#print axioms Found.SQ.inl_of_mem
#print axioms Found.SQ.mem_of_inl
#print axioms Found.SQ.inl_false
