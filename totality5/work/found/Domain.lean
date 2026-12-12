/-
  T116. found/Domain — Scott domain theory as a point: ω-chain complete
  pointed preorders (a free parameter) and the Kleene fixed point theorem.

  * ωCPO: preorder with ⊥ and a sup for every increasing chain ℕ → D.
  * Scott-continuous maps: monotone and preserving sups of chains.
  * Kleene: for continuous f, fix f := sup (fⁿ ⊥) is a fixed point (up to ≤
    both ways) and below every pre-fixed point — the least fixed point.
  * This is the semantics of recursion used by PCF (T144) and by the λ-models
    of T78 (D ≅ D^D) — lines to computation.

  Lean 4 core only, hand-written proofs, no axioms.
-/

namespace Found

namespace Dom

universe u

structure CPO where
  D : Type u
  le : D → D → Prop
  le_refl : ∀ a, le a a
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  bot : D
  bot_le : ∀ a, le bot a
  sup : (Nat → D) → D
  sup_ub : ∀ (c : Nat → D), (∀ n, le (c n) (c (n + 1))) → ∀ n, le (c n) (sup c)
  sup_least : ∀ (c : Nat → D), (∀ n, le (c n) (c (n + 1))) → ∀ x, (∀ n, le (c n) x) → le (sup c) x

variable (P : CPO.{u})

structure Cont where
  f : P.D → P.D
  mono : ∀ {a b}, P.le a b → P.le (f a) (f b)
  cont : ∀ (c : Nat → P.D), (∀ n, P.le (c n) (c (n + 1))) → P.le (f (P.sup c)) (P.sup (fun n => f (c n)))

variable {P}

def iter (g : Cont P) : Nat → P.D
  | 0 => P.bot
  | n + 1 => g.f (iter g n)

theorem iter_chain (g : Cont P) : ∀ n, P.le (iter g n) (iter g (n + 1))
  | 0 => P.bot_le _
  | n + 1 => g.mono (iter_chain g n)

def fix (g : Cont P) : P.D := P.sup (iter g)

theorem fix_le (g : Cont P) : P.le (g.f (fix g)) (fix g) :=
  P.le_trans (g.cont _ (iter_chain g))
    (P.sup_least _ (fun n => g.mono (iter_chain g n)) _ (fun n => P.sup_ub _ (iter_chain g) (n + 1)))

theorem le_fix (g : Cont P) : P.le (fix g) (g.f (fix g)) :=
  P.sup_least _ (iter_chain g) _ (fun n => match n with
    | 0 => P.bot_le _
    | n + 1 => g.mono (P.sup_ub _ (iter_chain g) n))

/-- least among pre-fixed points -/
theorem fix_least (g : Cont P) (x : P.D) (hx : P.le (g.f x) x) : P.le (fix g) x :=
  P.sup_least _ (iter_chain g) x (fun n => below n)
where
  below : ∀ n, P.le (iter g n) x
    | 0 => P.bot_le x
    | n + 1 => P.le_trans (g.mono (below n)) hx

end Dom

end Found

#print axioms Found.Dom.iter_chain
#print axioms Found.Dom.fix_le
#print axioms Found.Dom.le_fix
#print axioms Found.Dom.fix_least
