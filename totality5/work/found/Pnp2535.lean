/-
  T330 piece 2535. found/Pnp2535 -- chain 6-7, RedPP step 5a: normalized circuits read only the first n inputs.
  Pnp2519.norm replaces every input variable i >= n by a constant (nrmC n), appends a constant-false wire, and moves
  an out-of-range output to that wire. Its value was only stated on inputs that are false beyond n. Here the same
  circuit nC n C with output nO C o is evaluated on any input u: it computes C on the truncation tr n u (u below n,
  false beyond) (nC_val), and its output wire is always in range (nO_lt). So a pattern instance (Pnp2533) on nC n C
  only has to fix positions below n.
    * tr, ltB_ge, ev_nrmT, acc_nrmT, nC, nO, nO_lt, nC_val.
  CIC dependence: none.
-/
import found.Pnp2519
namespace Found.Pnp2535
set_option autoImplicit false
open Found.Pnp314 (FmV evV)
open Found.Pnp679 (Circ rdW rdV evalC accC len_accC)
open Found.Pnp2519 (ltB ltB_t ltB_f xb pl nrm nrmC ev_pl rdW_ge acc_nrm len_nrmC rdW_last)

/-- u below n, false beyond. -/
def tr (n : Nat) (u : Nat -> Bool) (i : Nat) : Bool := cond (ltB i n) (u i) false

theorem ltB_ge : forall a b : Nat, b <= a -> ltB a b = false
  | 0, 0, _ => rfl
  | _ + 1, 0, _ => rfl
  | 0, _ + 1, h => absurd h (Nat.not_succ_le_zero _)
  | a + 1, b + 1, h => ltB_ge a b (Nat.le_of_succ_le_succ h)

theorem ev_nrmT (u : Nat -> Bool) (n : Nat) (vs : List Bool) :
    forall (b : Bool) (g : FmV (Sum Nat Nat)), evV (rdV u vs) (nrm n vs.length b g) = xb (evV (rdV (tr n u) vs) g) b
  | b, .var (.inl i) => by
    show evV (rdV u vs) (cond (ltB i n) (pl b (FmV.var (Sum.inl i))) (FmV.cst b)) = xb (cond (ltB i n) (u i) false) b
    cases h : ltB i n with
    | true => exact ev_pl _ _ b
    | false => cases b <;> rfl
  | b, .var (.inr w) => by
    show evV (rdV u vs) (cond (ltB w vs.length) (pl b (FmV.var (Sum.inr w))) (FmV.cst b)) = xb (rdW vs w) b
    cases h : ltB w vs.length with
    | true => exact ev_pl _ _ b
    | false => rw [rdW_ge vs w (ltB_f w vs.length h)]; cases b <;> rfl
  | b, .cst c => rfl
  | b, .neg f => by
    show evV (rdV u vs) (nrm n vs.length (!b) f) = xb (!(evV (rdV (tr n u) vs) f)) b
    rw [ev_nrmT u n vs (!b) f]
    generalize evV (rdV (tr n u) vs) f = v
    cases b <;> cases v <;> rfl
  | false, .and f g => by
    show (evV (rdV u vs) (nrm n vs.length false f) && evV (rdV u vs) (nrm n vs.length false g)) =
      (evV (rdV (tr n u) vs) f && evV (rdV (tr n u) vs) g)
    rw [ev_nrmT u n vs false f, ev_nrmT u n vs false g]
    rfl
  | true, .and f g => by
    show (evV (rdV u vs) (nrm n vs.length true f) || evV (rdV u vs) (nrm n vs.length true g)) =
      !(evV (rdV (tr n u) vs) f && evV (rdV (tr n u) vs) g)
    rw [ev_nrmT u n vs true f, ev_nrmT u n vs true g]
    generalize evV (rdV (tr n u) vs) f = a; generalize evV (rdV (tr n u) vs) g = c
    cases a <;> cases c <;> rfl
  | false, .or f g => by
    show (evV (rdV u vs) (nrm n vs.length false f) || evV (rdV u vs) (nrm n vs.length false g)) =
      (evV (rdV (tr n u) vs) f || evV (rdV (tr n u) vs) g)
    rw [ev_nrmT u n vs false f, ev_nrmT u n vs false g]
    rfl
  | true, .or f g => by
    show (evV (rdV u vs) (nrm n vs.length true f) && evV (rdV u vs) (nrm n vs.length true g)) =
      !(evV (rdV (tr n u) vs) f || evV (rdV (tr n u) vs) g)
    rw [ev_nrmT u n vs true f, ev_nrmT u n vs true g]
    generalize evV (rdV (tr n u) vs) f = a; generalize evV (rdV (tr n u) vs) g = c
    cases a <;> cases c <;> rfl

theorem acc_nrmT (u : Nat -> Bool) (n : Nat) :
    forall (C : Circ) (vs : List Bool), accC u vs (nrmC n vs.length C) = accC (tr n u) vs C
  | [], _ => rfl
  | g :: C, vs => by
    show accC u (vs ++ [evV (rdV u vs) (nrm n vs.length false g)]) (nrmC n (vs.length + 1) C) =
      accC (tr n u) (vs ++ [evV (rdV (tr n u) vs) g]) C
    rw [ev_nrmT u n vs false g]
    have e : (vs ++ [xb (evV (rdV (tr n u) vs) g) false]).length = vs.length + 1 := Found.Pnp650.len_app vs _
    rw [← e]
    exact acc_nrmT u n C _

/-- The normalized circuit and its output wire. -/
def nC (n : Nat) (C : Circ) : Circ := nrmC n 0 C ++ [FmV.cst false]

def nO (C : Circ) (o : Nat) : Nat := cond (ltB o C.length) o C.length

theorem nO_lt (n : Nat) (C : Circ) (o : Nat) : nO C o < (nC n C).length := by
  have hl : (nC n C).length = C.length + 1 := by
    show (nrmC n 0 C ++ [FmV.cst false]).length = C.length + 1
    rw [Found.Pnp650.len_app, len_nrmC]; rfl
  rw [hl]
  show cond (ltB o C.length) o C.length < C.length + 1
  cases h : ltB o C.length with
  | true => exact Nat.lt_succ_of_lt (ltB_t o C.length h)
  | false => exact Nat.lt_succ_self _

/-- **The normalized circuit computes C on the truncated input, for every input.** -/
theorem nC_val (u : Nat -> Bool) (n : Nat) (C : Circ) (o : Nat) :
    rdW (evalC u (nC n C)) (nO C o) = rdW (evalC (tr n u) C) o := by
  have e1 : evalC u (nrmC n 0 C) = evalC (tr n u) C := acc_nrmT u n C []
  show rdW (evalC u (nrmC n 0 C ++ [FmV.cst false])) (nO C o) = _
  rw [Found.Pnp679.evalC_app, e1]
  show rdW (evalC (tr n u) C ++ [evV (rdV u (evalC (tr n u) C)) (.cst false)]) _ = _
  have hl : (evalC (tr n u) C).length = C.length := by
    show (accC (tr n u) [] C).length = C.length
    rw [len_accC]; exact Nat.zero_add _
  show rdW (evalC (tr n u) C ++ [false]) (cond (ltB o C.length) o C.length) = _
  cases h : ltB o C.length with
  | true =>
    exact Found.Pnp679.nthW_app _ _ o (hl ▸ ltB_t o C.length h)
  | false =>
    show rdW (evalC (tr n u) C ++ [false]) C.length = _
    rw [rdW_ge _ o (hl ▸ ltB_f o C.length h), ← hl, rdW_last]

end Found.Pnp2535

#print axioms Found.Pnp2535.ltB_ge
#print axioms Found.Pnp2535.ev_nrmT
#print axioms Found.Pnp2535.acc_nrmT
#print axioms Found.Pnp2535.nO_lt
#print axioms Found.Pnp2535.nC_val
