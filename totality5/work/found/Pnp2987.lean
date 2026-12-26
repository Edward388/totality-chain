/-
  T330 piece 2987. found/Pnp2987 -- cell 3, step C3-7 (s3, TL5b): renaming of TL terms.
  A renaming maps the variables of one context to variables of another; lift carries it under a binder and ren applies
  it to a term. When the new environment agrees with the old one along the renaming (Agree), the renamed term has the
  same meaning (den_ren). wk1 is the shift under one new variable; shift3 under the three new variables of a list
  step, so a step of a recursion can use terms of the outer context. nrec_congr and lrec_congr compare recursions with
  pointwise equal steps (no function extensionality).
    * Rn, lift, ren, Agree, agree_lift, nrec_congr, lrec_congr, ncase_congr, lcase_congr, den_ren, wk1, agree_wk1,
      den_wk1.
  CIC dependence: none.
-/
import found.Pnp2968
namespace Found.Pnp2987
set_option autoImplicit false
open Found.Pnp2968

def Rn (G H : List Ty) : Type := forall {t : Ty}, Var G t -> Var H t

def lift {G H : List Ty} (a : Ty) (f : Rn G H) : Rn (a :: G) (a :: H)
  | _, .z => .z
  | _, .s v => .s (f v)

def ren : {G H : List Ty} -> {t : Ty} -> Tm G t -> Rn G H -> Tm H t
  | _, _, _, .var v, f => .var (f v)
  | _, _, _, .zero, _ => .zero
  | _, _, _, .succ n, f => .succ (ren n f)
  | _, _, _, .tt, _ => .tt
  | _, _, _, .ff, _ => .ff
  | _, _, _, .ite c x y, f => .ite (ren c f) (ren x f) (ren y f)
  | _, _, _, .nil, _ => .nil
  | _, _, _, .cons a l, f => .cons (ren a f) (ren l f)
  | _, _, _, .pair a l, f => .pair (ren a f) (ren l f)
  | _, _, _, .fst p, f => .fst (ren p f)
  | _, _, _, .snd p, f => .snd (ren p f)
  | _, _, _, .lett (a := a0) a tm, f => .lett (ren a f) (ren tm (lift a0 f))
  | _, _, _t, .natcase n z s, f => .natcase (ren n f) (ren z f) (ren s (lift .nat f))
  | _, _, _t, .listcase (a := a0) l z s, f => .listcase (ren l f) (ren z f) (ren s (lift a0 (lift (.list a0) f)))
  | _, _, t, .natrec n z s, f => .natrec (ren n f) (ren z f) (ren s (lift t (lift .nat f)))
  | _, _, t, .listrec (a := a0) l z s, f => .listrec (ren l f) (ren z f) (ren s (lift t (lift a0 (lift (.list a0) f))))

def Agree {G H : List Ty} (f : Rn G H) (r : Env G) (r' : Env H) : Prop := forall (t : Ty) (v : Var G t), r'.get (f v) = r.get v

theorem agree_lift {G H : List Ty} (a : Ty) (f : Rn G H) (r : Env G) (r' : Env H) (h : Agree f r r') (x : Ty.D a) :
    Agree (lift a f) (Env.cons x r) (Env.cons x r') := by
  intro t v
  cases v with
  | z => rfl
  | s v => exact h t v

theorem nrec_congr {A : Type} (z : A) (f g : Nat -> A -> A) (h : forall i acc, f i acc = g i acc) :
    forall k, nrec z f k = nrec z g k
  | 0 => rfl
  | k + 1 => by
    show f k (nrec z f k) = g k (nrec z g k)
    rw [nrec_congr z f g h k]
    exact h k _

theorem lrec_congr {A B : Type} (z : A) (f g : B -> List B -> A -> A) (h : forall x tl acc, f x tl acc = g x tl acc) :
    forall l, lrec z f l = lrec z g l
  | [] => rfl
  | x :: l => by
    show f x l (lrec z f l) = g x l (lrec z g l)
    rw [lrec_congr z f g h l]
    exact h x l _

theorem ncase_congr {A : Type} (z : A) (f g : Nat -> A) (h : forall i, f i = g i) : forall k, ncase z f k = ncase z g k
  | 0 => rfl
  | k + 1 => h k

theorem lcase_congr {A B : Type} (z : A) (f g : B -> List B -> A) (h : forall x tl, f x tl = g x tl) :
    forall l, lcase z f l = lcase z g l
  | [] => rfl
  | x :: l => h x l

/-- **renaming keeps the meaning.** -/
theorem den_ren : forall {G H : List Ty} {t : Ty} (tm : Tm G t) (f : Rn G H) (r : Env G) (r' : Env H), Agree f r r' ->
    den (ren tm f) r' = den tm r
  | _, _, _, .var v, f, r, r', h => h _ v
  | _, _, _, .zero, _, _, _, _ => rfl
  | _, _, _, .succ n, f, r, r', h => by
    show Nat.succ (den (ren n f) r') = Nat.succ (den n r)
    rw [den_ren n f r r' h]
  | _, _, _, .tt, _, _, _, _ => rfl
  | _, _, _, .ff, _, _, _, _ => rfl
  | _, _, _, .ite c x y, f, r, r', h => by
    show bite (den (ren x f) r') (den (ren y f) r') (den (ren c f) r') = bite (den x r) (den y r) (den c r)
    rw [den_ren c f r r' h, den_ren x f r r' h, den_ren y f r r' h]
  | _, _, _, .nil, _, _, _, _ => rfl
  | _, _, _, .cons a l, f, r, r', h => by
    show (den (ren a f) r') :: (den (ren l f) r') = (den a r) :: (den l r)
    rw [den_ren a f r r' h, den_ren l f r r' h]
  | _, _, _, .pair a l, f, r, r', h => by
    show (den (ren a f) r', den (ren l f) r') = (den a r, den l r)
    rw [den_ren a f r r' h, den_ren l f r r' h]
  | _, _, _, .fst p, f, r, r', h => by
    show (den (ren p f) r').1 = (den p r).1
    rw [den_ren p f r r' h]
  | _, _, _, .snd p, f, r, r', h => by
    show (den (ren p f) r').2 = (den p r).2
    rw [den_ren p f r r' h]
  | _, _, _, .lett (a := a0) a tm, f, r, r', h => by
    show den (ren tm (lift a0 f)) (.cons (den (ren a f) r') r') = den tm (.cons (den a r) r)
    rw [den_ren a f r r' h]
    exact den_ren tm (lift a0 f) _ _ (agree_lift a0 f r r' h (den a r))
  | _, _, _, .natcase n z s, f, r, r', h => by
    show ncase (den (ren z f) r') (fun i => den (ren s (lift .nat f)) (.cons i r')) (den (ren n f) r')
      = ncase (den z r) (fun i => den s (.cons i r)) (den n r)
    rw [den_ren n f r r' h, den_ren z f r r' h]
    exact ncase_congr _ _ _ (fun i => den_ren s (lift .nat f) _ _ (agree_lift .nat f r r' h i)) _
  | _, _, _, .listcase (a := a0) l z s, f, r, r', h => by
    show lcase (den (ren z f) r') (fun x tl => den (ren s (lift a0 (lift (.list a0) f))) (.cons x (.cons tl r'))) (den (ren l f) r')
      = lcase (den z r) (fun x tl => den s (.cons x (.cons tl r))) (den l r)
    rw [den_ren l f r r' h, den_ren z f r r' h]
    exact lcase_congr _ _ _ (fun x tl => den_ren s _ _ _
      (agree_lift a0 _ _ _ (agree_lift (.list a0) f r r' h tl) x)) _
  | _, _, t, .natrec n z s, f, r, r', h => by
    show nrec (den (ren z f) r') (fun i acc => den (ren s (lift t (lift .nat f))) (.cons acc (.cons i r'))) (den (ren n f) r')
      = nrec (den z r) (fun i acc => den s (.cons acc (.cons i r))) (den n r)
    rw [den_ren n f r r' h, den_ren z f r r' h]
    exact nrec_congr _ _ _ (fun i acc => den_ren s _ _ _
      (agree_lift t _ _ _ (agree_lift .nat f r r' h i) acc)) _
  | _, _, t, .listrec (a := a0) l z s, f, r, r', h => by
    show lrec (den (ren z f) r') (fun x tl acc => den (ren s (lift t (lift a0 (lift (.list a0) f)))) (.cons acc (.cons x (.cons tl r'))))
        (den (ren l f) r')
      = lrec (den z r) (fun x tl acc => den s (.cons acc (.cons x (.cons tl r)))) (den l r)
    rw [den_ren l f r r' h, den_ren z f r r' h]
    exact lrec_congr _ _ _ (fun x tl acc => den_ren s _ _ _
      (agree_lift t _ _ _ (agree_lift a0 _ _ _ (agree_lift (.list a0) f r r' h tl) x) acc)) _

/-- the shift under one new variable. -/
def wk1 {G : List Ty} (a : Ty) : Rn G (a :: G) := fun v => .s v

theorem agree_wk1 {G : List Ty} (a : Ty) (r : Env G) (x : Ty.D a) : Agree (wk1 a) r (Env.cons x r) := fun _ _ => rfl

theorem den_wk1 {G : List Ty} {t : Ty} (a : Ty) (tm : Tm G t) (r : Env G) (x : Ty.D a) :
    den (ren tm (wk1 a)) (Env.cons x r) = den tm r := den_ren tm (wk1 a) r _ (agree_wk1 a r x)

end Found.Pnp2987

#print axioms Found.Pnp2987.agree_lift
#print axioms Found.Pnp2987.nrec_congr
#print axioms Found.Pnp2987.lrec_congr
#print axioms Found.Pnp2987.ncase_congr
#print axioms Found.Pnp2987.lcase_congr
#print axioms Found.Pnp2987.den_ren
#print axioms Found.Pnp2987.agree_wk1
#print axioms Found.Pnp2987.den_wk1
