/-
  T330 piece 3032. found/Pnp3032 -- chain 3, step C3-7 s4 (TLA6): the variable cut tr n and wrapA on token lists.
  Window 4's model input is wrapA (tr n f). The cut tr n changes each node on its own (a variable index i >= n becomes
  n, a MOD gate with modulus 0 becomes OR), so on postfix tokens it is a map mapTk n over single tokens
  (tk_tr: tkA (tr n f) (mapTk n r) = mapTk n (tkA f r), mutual induction). wrapA g = AND of the one-child list [g]
  adds an empty-list token in front and the cons and AND tokens after (tk_wrap, with tkA f r = tkA f [] ++ r).
  The TL term wtT computes the tokens of wrapA (tr n f) from the tokens of f (den_wtT).
    * tokTr, mapTk, tk_tr, tkL_tr, appL, tk_app, tkL_app, tk_wrap, trTokT, mapTkT, wtT, den_trTok, den_mapTk, den_wtT.
  CIC dependence: none.
-/
import found.Pnp3031
import lib.acc.AccModelTr
namespace Found.Pnp3032
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2986 (beqT bltT andT)
open Found.Pnp2987 (lrec_congr)
open Found.Pnp2989 (appT den_app)
open Found.Pnp815 (AF AFL)
open Found.Pnp3023 (tkA tkAL)
open Found.Pnp3025 (TokT)
open Found.Pnp3029 (numT)
open LibAccModelTr (tr trL wrapA)

/-- the cut on one token. -/
def tokTr (n : Nat) : Nat × Nat -> Nat × Nat
  | (0, i) => (0, cond (Nat.blt i n) i n)
  | (4, 0) => (3, 0)
  | (4, m + 1) => (4, m + 1)
  | (0 + 1, a) => (1, a)
  | (1 + 1, a) => (2, a)
  | (2 + 1, a) => (3, a)
  | (k + 5, a) => (k + 5, a)

def mapTk (n : Nat) : List (Nat × Nat) -> List (Nat × Nat)
  | [] => []
  | t :: l => tokTr n t :: mapTk n l

mutual
/-- **the cut commutes with the tokens.** -/
theorem tk_tr (n : Nat) : forall (f : AF) (r : List (Nat × Nat)), tkA (tr n f) (mapTk n r) = mapTk n (tkA f r)
  | .var i, r => by
    show tkA (match Nat.blt i n with | true => AF.var i | false => AF.var n) (mapTk n r) =
      (0, cond (Nat.blt i n) i n) :: mapTk n r
    generalize Nat.blt i n = b
    cases b <;> rfl
  | .neg f, r => by
    show tkA (tr n f) (mapTk n ((1, 0) :: r)) = _
    rw [tk_tr n f]; rfl
  | .andG l, r => by
    show tkAL (trL n l) (mapTk n ((2, 0) :: r)) = _
    rw [tkL_tr n l]; rfl
  | .orG l, r => by
    show tkAL (trL n l) (mapTk n ((3, 0) :: r)) = _
    rw [tkL_tr n l]; rfl
  | .modG 0 l, r => by
    show tkAL (trL n l) (mapTk n ((4, 0) :: r)) = _
    rw [tkL_tr n l]; rfl
  | .modG (m + 1) l, r => by
    show tkAL (trL n l) (mapTk n ((4, m + 1) :: r)) = _
    rw [tkL_tr n l]; rfl
theorem tkL_tr (n : Nat) : forall (l : AFL) (r : List (Nat × Nat)), tkAL (trL n l) (mapTk n r) = mapTk n (tkAL l r)
  | .nil, _ => rfl
  | .cons f l, r => by
    show tkAL (trL n l) (tkA (tr n f) (mapTk n ((6, 0) :: r))) = _
    rw [tk_tr n f, tkL_tr n l]; rfl
end

/-- append, by hand. -/
def appL {A : Type} : List A -> List A -> List A
  | [], b => b
  | x :: a, b => x :: appL a b

theorem appL_assoc {A : Type} (b c : List A) : forall a : List A, appL (appL a b) c = appL a (appL b c)
  | [] => rfl
  | x :: a => congrArg (List.cons x) (appL_assoc b c a)

mutual
theorem tk_app : forall (f : AF) (r s : List (Nat × Nat)), tkA f (appL r s) = appL (tkA f r) s
  | .var _, _, _ => rfl
  | .neg f, r, s => tk_app f ((1, 0) :: r) s
  | .andG l, r, s => tkL_app l ((2, 0) :: r) s
  | .orG l, r, s => tkL_app l ((3, 0) :: r) s
  | .modG m l, r, s => tkL_app l ((4, m) :: r) s
theorem tkL_app : forall (l : AFL) (r s : List (Nat × Nat)), tkAL l (appL r s) = appL (tkAL l r) s
  | .nil, _, _ => rfl
  | .cons f l, r, s => by
    show tkAL l (tkA f (appL ((6, 0) :: r) s)) = _
    rw [tk_app f, tkL_app l]; rfl
end

/-- **the tokens of wrapA g.** -/
theorem tk_wrap (g : AF) : tkA (wrapA g) [] = (5, 0) :: appL (tkA g []) [(6, 0), (2, 0)] := by
  show (5, 0) :: tkA g [(6, 0), (2, 0)] = _
  exact congrArg (List.cons (5, 0)) (tk_app g [] [(6, 0), (2, 0)])

/-- **the tokens of the model input wrapA (tr n f).** -/
theorem tk_wt (n : Nat) (f : AF) :
    tkA (wrapA (tr n f)) [] = (5, 0) :: appL (mapTk n (tkA f [])) [(6, 0), (2, 0)] := by
  rw [tk_wrap, ← tk_tr n f []]; rfl

variable {G : List Ty}

/-- the cut on one token as a TL term, in the context (acc, token, rest, n). -/
abbrev MC (G : List Ty) : List Ty := .list TokT :: TokT :: .list TokT :: .nat :: G

def nV : Tm (MC G) .nat := .var (.s (.s (.s .z)))
def tgV : Tm (MC G) .nat := .fst (.var (.s .z))
def agV : Tm (MC G) .nat := .snd (.var (.s .z))

def trTokT : Tm (MC G) TokT :=
  .ite (beqT tgV (numT 0)) (.pair (numT 0) (.ite (bltT agV nV) agV nV))
    (.ite (andT (beqT tgV (numT 4)) (beqT agV (numT 0))) (.pair (numT 3) (numT 0)) (.var (.s .z)))

theorem den_trTok (r : Env G) (n : Nat) (acc tl : List (Nat × Nat)) : forall t : Nat × Nat,
    den (trTokT (G := G)) (Env.cons (t := .list TokT) acc (Env.cons (t := TokT) t (Env.cons (t := .list TokT) tl
      (Env.cons (t := .nat) n r)))) = tokTr n t
  | (0, i) => by
    show ((0 : Nat), Found.Pnp2968.bite i n (den (bltT (G := MC G) agV nV) (Env.cons (t := .list TokT) acc
      (Env.cons (t := TokT) ((0 : Nat), i) (Env.cons (t := .list TokT) tl (Env.cons (t := .nat) n r)))))) =
      ((0 : Nat), cond (Nat.blt i n) i n)
    rw [Found.Pnp2986.den_blt]
    show ((0 : Nat), Found.Pnp2968.bite i n (Nat.blt i n)) = ((0 : Nat), cond (Nat.blt i n) i n)
    generalize Nat.blt i n = b
    cases b <;> rfl
  | (1, _) => rfl
  | (2, _) => rfl
  | (3, _) => rfl
  | (4, 0) => rfl
  | (4, _ + 1) => rfl
  | (_ + 5, _) => rfl

/-- map the cut over the tokens, with n bound in front of G. -/
def mapTkT (toks : Tm (.nat :: G) (.list TokT)) : Tm (.nat :: G) (.list TokT) :=
  .listrec toks .nil (.cons trTokT (.var .z))

theorem lrec_mapTk (n : Nat) : forall l : List (Nat × Nat),
    lrec ([] : List (Nat × Nat)) (fun t _ acc => tokTr n t :: acc) l = mapTk n l
  | [] => rfl
  | t :: l => congrArg (List.cons (tokTr n t)) (lrec_mapTk n l)

theorem den_mapTk (toks : Tm (.nat :: G) (.list TokT)) (r : Env G) (n : Nat) :
    den (mapTkT toks) (Env.cons (t := .nat) n r) = mapTk n (den toks (Env.cons (t := .nat) n r)) := by
  show lrec ([] : List (Nat × Nat)) (fun t tl acc => den (G := MC G) (t := .list TokT) (.cons trTokT (.var .z))
    (Env.cons (t := .list TokT) acc (Env.cons (t := TokT) t (Env.cons (t := .list TokT) tl (Env.cons (t := .nat) n r)))))
    (den toks (Env.cons (t := .nat) n r)) = _
  refine (lrec_congr (A := List (Nat × Nat)) (B := Nat × Nat) [] _ (fun t _ acc => tokTr n t :: acc)
    (fun t tl acc => congrArg (fun u => u :: acc) (den_trTok r n acc tl t)) _).trans ?_
  exact lrec_mapTk n _

/-- the tokens of wrapA (tr n f) from the tokens of f. -/
def wtT (toks : Tm (.nat :: G) (.list TokT)) : Tm (.nat :: G) (.list TokT) :=
  .cons (.pair (numT 5) (numT 0)) (appT (mapTkT toks) (.cons (.pair (numT 6) (numT 0)) (.cons (.pair (numT 2) (numT 0)) .nil)))

theorem app_eq {A : Type} : forall a b : List A, List.append a b = appL a b
  | [], _ => rfl
  | x :: a, b => congrArg (List.cons x) (app_eq a b)

/-- **the TL tokens of the model input.** -/
theorem den_wtT (toks : Tm (.nat :: G) (.list TokT)) (r : Env G) (n : Nat) (f : AF)
    (h : den toks (Env.cons (t := .nat) n r) = tkA f []) :
    den (wtT toks) (Env.cons (t := .nat) n r) = tkA (wrapA (tr n f)) [] := by
  rw [tk_wt]
  exact congrArg (List.cons ((5 : Nat), (0 : Nat))) ((den_app _ _ _).trans (by rw [den_mapTk, h]; exact app_eq _ _))

end Found.Pnp3032

#print axioms Found.Pnp3032.tk_tr
#print axioms Found.Pnp3032.tkL_tr
#print axioms Found.Pnp3032.appL_assoc
#print axioms Found.Pnp3032.tk_app
#print axioms Found.Pnp3032.tkL_app
#print axioms Found.Pnp3032.tk_wrap
#print axioms Found.Pnp3032.tk_wt
#print axioms Found.Pnp3032.den_trTok
#print axioms Found.Pnp3032.lrec_mapTk
#print axioms Found.Pnp3032.den_mapTk
#print axioms Found.Pnp3032.app_eq
#print axioms Found.Pnp3032.den_wtT
