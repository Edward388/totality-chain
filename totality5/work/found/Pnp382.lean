/-
  T330 piece 382. found/Pnp382 -- a narrow DNF cannot compute parity on the assignments
  consistent with a restriction that leaves enough variables free (route W: forty-fifth piece,
  the end point of the depth reduction for bounded-depth circuits).

  Let rho leave k >= 1 pairwise distinct variables F below n free, and let every term of the DNF D
  have fewer than k literals. A term with fewer than k literals misses some variable v of F
  (miss_var, through Pnp346.dist_len). If D agreed with the parity of the first n bits (Pnp217.parN)
  on every assignment consistent with rho, take such an assignment with parity 1 (flip a free
  variable if needed); some term t of D is true there; flipping a variable v of F missing from t
  keeps t true (term_upd) and stays consistent with rho (cons_upd'), so D stays 1 while the
  parity becomes 0 (Pnp217.parN_flip): a contradiction (par_not_dnf).
    * tv, firstOut, fill;
    * len_tv, mem_tv, mem_of_memN', firstOut_none, firstOut_some, miss_var, lit_upd, term_upd,
      dnf_term, term_dnf, cons_upd', cons_fill, par_one, par_not_dnf.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp381

namespace Found.Pnp382

open Found.RootComp (Lit evalLit)
open Found.Pnp329 (Cons)
open Found.Pnp337 (Term DNF evalTerm evalDNF)
open Found.Pnp115 (beq_eq beq_self)
open Found.Pnp116 (memN)
open Found.Pnp123 (Dist)
open Found.Pnp346 (dist_len)
open Found.Pnp216 (upd)
open Found.Pnp217 (parN parN_flip)

/-- The variables of a term. -/
def tv : Term -> List Nat
  | [] => []
  | l :: t => l.2 :: tv t

theorem len_tv : forall t : Term, (tv t).length = t.length
  | [] => rfl
  | _ :: t => congrArg Nat.succ (len_tv t)

theorem mem_tv (l : Lit) : forall t : Term, l ∈ t -> l.2 ∈ tv t
  | [], h => nomatch h
  | m :: t, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h2 => exact List.Mem.tail _ (mem_tv l t h2)

theorem mem_of_memN' (v : Nat) : forall l : List Nat, memN v l = true -> v ∈ l
  | [], h => nomatch h
  | a :: l, h => by
    cases e : Nat.beq v a with
    | true =>
      have va : v = a := beq_eq v a e
      rw [va]
      exact List.Mem.head l
    | false =>
      have h2 : memN v l = true := by
        have h' : (Nat.beq v a || memN v l) = true := h
        rw [e] at h'
        exact h'
      exact List.Mem.tail a (mem_of_memN' v l h2)

/-- The first element of F not in l. -/
def firstOut (l : List Nat) : List Nat -> Option Nat
  | [] => none
  | v :: F => cond (memN v l) (firstOut l F) (some v)

theorem firstOut_none (l : List Nat) : forall F : List Nat, firstOut l F = none ->
    forall v, v ∈ F -> v ∈ l
  | [], _, _, hv => nomatch hv
  | w :: F, h, v, hv => by
    cases e : memN w l with
    | false =>
      have h' : cond (memN w l) (firstOut l F) (some w) = none := h
      rw [e] at h'
      cases h'
    | true =>
      have h' : cond (memN w l) (firstOut l F) (some w) = none := h
      rw [e] at h'
      cases hv with
      | head => exact mem_of_memN' w l e
      | tail _ h2 => exact firstOut_none l F h' v h2

theorem firstOut_some (l : List Nat) (v : Nat) : forall F : List Nat, firstOut l F = some v ->
    v ∈ F /\ memN v l = false
  | [], h => nomatch h
  | w :: F, h => by
    cases e : memN w l with
    | false =>
      have h' : cond (memN w l) (firstOut l F) (some w) = some v := h
      rw [e] at h'
      cases h'
      exact And.intro (List.Mem.head F) e
    | true =>
      have h' : cond (memN w l) (firstOut l F) (some w) = some v := h
      rw [e] at h'
      have ⟨m, n⟩ := firstOut_some l v F h'
      exact And.intro (List.Mem.tail w m) n

/-- A term with fewer than |F| literals misses some variable of F (F pairwise distinct). -/
theorem miss_var (F : List Nat) (hF : Dist F) (t : Term) (ht : t.length < F.length) :
    Exists fun v => v ∈ F /\ forall l, l ∈ t -> (l.2 = v -> False) := by
  cases e : firstOut (tv t) F with
  | none =>
    have hle : F.length <= (tv t).length := dist_len F (tv t) hF (firstOut_none (tv t) F e)
    rw [len_tv] at hle
    exact absurd (Nat.lt_of_lt_of_le ht hle) (Nat.lt_irrefl _)
  | some v =>
    have ⟨m, n⟩ := firstOut_some (tv t) v F e
    refine Exists.intro v (And.intro m ?_)
    intro l hl ev
    have h1 : memN v (tv t) = true := by
      rw [← ev]
      exact Found.Pnp123.memN_of_mem l.2 (tv t) (mem_tv l t hl)
    rw [n] at h1
    cases h1

theorem lit_upd (a : Nat -> Bool) (v : Nat) (c : Bool) : forall l : Lit, (l.2 = v -> False) ->
    evalLit (upd a v c) l = evalLit a l
  | (s, u), h => by
    have e : upd a v c u = a u := by
      show cond (Nat.beq u v) c (a u) = a u
      rw [Found.Pnp2.beq_false_of_ne u v h]
      try rfl
    cases s with
    | true => exact e
    | false =>
      show (!(upd a v c u)) = !(a u)
      rw [e]

theorem term_upd (a : Nat -> Bool) (v : Nat) (c : Bool) : forall t : Term,
    (forall l, l ∈ t -> (l.2 = v -> False)) -> evalTerm (upd a v c) t = evalTerm a t
  | [], _ => rfl
  | l :: t, h => by
    show (evalLit (upd a v c) l && evalTerm (upd a v c) t) = (evalLit a l && evalTerm a t)
    rw [lit_upd a v c l (h l (List.Mem.head t)),
      term_upd a v c t (fun m hm => h m (List.Mem.tail l hm))]

theorem dnf_term (a : Nat -> Bool) : forall D : DNF, evalDNF a D = true ->
    Exists fun t => t ∈ D /\ evalTerm a t = true
  | [], h => nomatch h
  | t :: D, h => by
    cases e : evalTerm a t with
    | true => exact Exists.intro t (And.intro (List.Mem.head D) e)
    | false =>
      have h' : (evalTerm a t || evalDNF a D) = true := h
      rw [e] at h'
      have ⟨u, m, hu⟩ := dnf_term a D h'
      exact Exists.intro u (And.intro (List.Mem.tail t m) hu)

theorem term_dnf (a : Nat -> Bool) (t : Term) (ht : evalTerm a t = true) :
    forall D : DNF, t ∈ D -> evalDNF a D = true
  | [], h => nomatch h
  | u :: D, h => by
    show (evalTerm a u || evalDNF a D) = true
    cases h with
    | head => rw [ht]; try rfl
    | tail _ h2 => rw [term_dnf a t ht D h2]; cases evalTerm a u <;> rfl

/-- Changing a free variable keeps consistency. -/
theorem cons_upd' (a : Nat -> Bool) (rho : Nat -> Option Bool) (hc : Cons a rho) (v : Nat) (c : Bool)
    (hv : rho v = none) : Cons (upd a v c) rho := fun w b h => by
  cases e : Nat.beq w v with
  | true =>
    have wv : w = v := beq_eq w v e
    rw [wv, hv] at h
    cases h
  | false =>
    show cond (Nat.beq w v) c (a w) = b
    rw [e]
    exact hc w b h

/-- The assignment filling the free variables of rho with false. -/
def fill (rho : Nat -> Option Bool) (w : Nat) : Bool :=
  match rho w with
  | some b => b
  | none => false

theorem cons_fill (rho : Nat -> Option Bool) : Cons (fill rho) rho := fun w b h => by
  show (match rho w with | some b => b | none => false) = b
  rw [h]
  try rfl

/-- With a free variable below n, some consistent assignment has parity 1. -/
theorem par_one (rho : Nat -> Option Bool) (n v : Nat) (hv : v < n) (hr : rho v = none) :
    Exists fun a => Cons a rho /\ parN a n = true := by
  cases e : parN (fill rho) n with
  | true => exact Exists.intro (fill rho) (And.intro (cons_fill rho) e)
  | false =>
    refine Exists.intro (upd (fill rho) v (!(fill rho v)))
      (And.intro (cons_upd' (fill rho) rho (cons_fill rho) v _ hr) ?_)
    rw [parN_flip (fill rho) n v hv, e]
    try rfl

/-- A DNF whose terms have fewer than |F| literals does not compute parity of the first n bits on
    the assignments consistent with rho, when F is a nonempty list of distinct free variables
    below n. -/
theorem par_not_dnf (n : Nat) (rho : Nat -> Option Bool) (F : List Nat) (hF : Dist F)
    (hfree : forall v, v ∈ F -> v < n /\ rho v = none) (v0 : Nat) (h0 : v0 ∈ F) (D : DNF)
    (hw : forall t, t ∈ D -> t.length < F.length)
    (hD : forall a, Cons a rho -> evalDNF a D = parN a n) : False := by
  have ⟨a, hc, hp⟩ := par_one rho n v0 (hfree v0 h0).1 (hfree v0 h0).2
  have hd : evalDNF a D = true := by rw [hD a hc]; exact hp
  have ⟨t, tm, tt⟩ := dnf_term a D hd
  have ⟨v, vm, vt⟩ := miss_var F hF t (hw t tm)
  let a' := upd a v (!(a v))
  have hc' : Cons a' rho := cons_upd' a rho hc v _ (hfree v vm).2
  have tt' : evalTerm a' t = true := by
    show evalTerm (upd a v (!(a v))) t = true
    rw [term_upd a v _ t vt]
    exact tt
  have hd' : evalDNF a' D = true := term_dnf a' t tt' D tm
  have hp' : parN a' n = false := by
    show parN (upd a v (!(a v))) n = false
    rw [parN_flip a n v (hfree v vm).1, hp]
    try rfl
  rw [hD a' hc', hp'] at hd'
  cases hd'

end Found.Pnp382

#print axioms Found.Pnp382.len_tv
#print axioms Found.Pnp382.mem_tv
#print axioms Found.Pnp382.mem_of_memN'
#print axioms Found.Pnp382.firstOut_none
#print axioms Found.Pnp382.firstOut_some
#print axioms Found.Pnp382.miss_var
#print axioms Found.Pnp382.lit_upd
#print axioms Found.Pnp382.term_upd
#print axioms Found.Pnp382.dnf_term
#print axioms Found.Pnp382.term_dnf
#print axioms Found.Pnp382.cons_upd'
#print axioms Found.Pnp382.cons_fill
#print axioms Found.Pnp382.par_one
#print axioms Found.Pnp382.par_not_dnf
