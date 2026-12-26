/-
  T330 piece 2969. found/Pnp2969 -- cell 3, step C3-7 (s3, TL2): the compiler from TL to VL.
  comp t b gives a VL expression and a list of new function bodies that the program holds from index b on. The
  environment code is the argument x; a variable of index k is hd (tl^k x). Every binder (let, the cases, the two
  recursions) calls a new function whose argument is the new environment code, so no environment expression is ever
  evaluated twice. InP P b Bs says that the program P holds Bs from index b on; inP_app splits it over an append.
    * tlk, Var.idx, dNC, dLC, dNR, dLR, comp, InP, inP_app, len_app.
  CIC dependence: none.
-/
import found.Pnp2968
import lib.Semi
namespace Found.Pnp2969
set_option autoImplicit false
open Found.Pnp2963 (V E nthE)
open Found.Pnp2968

def tlk : Nat -> E -> E
  | 0, e => e
  | k + 1, e => .tl (tlk k e)

def Var.idx : {G : List Ty} -> {t : Ty} -> Var G t -> Nat
  | _, _, .z => 0
  | _, _, .s v => Var.idx v + 1

/-- the dispatcher of a case on nat: zero part at b+1, successor part at b+2. -/
def dNC (b : Nat) : E := .ifn (.hd .x) (.call (b + 1) (.tl .x)) (.call (b + 2) (.cn (.tl (.hd .x)) (.tl .x)))
/-- the dispatcher of a case on lists. -/
def dLC (b : Nat) : E := .ifn (.hd .x) (.call (b + 1) (.tl .x)) (.call (b + 2) (.cn (.hd (.hd .x)) (.cn (.tl (.hd .x)) (.tl .x))))
/-- the recursive function of a recursion on nat, at index b. -/
def dNR (b : Nat) : E := .ifn (.hd .x) (.call (b + 1) (.tl .x))
  (.call (b + 2) (.cn (.call b (.cn (.tl (.hd .x)) (.tl .x))) (.cn (.tl (.hd .x)) (.tl .x))))
/-- the recursive function of a recursion on lists, at index b. -/
def dLR (b : Nat) : E := .ifn (.hd .x) (.call (b + 1) (.tl .x))
  (.call (b + 2) (.cn (.call b (.cn (.tl (.hd .x)) (.tl .x))) (.cn (.hd (.hd .x)) (.cn (.tl (.hd .x)) (.tl .x)))))

/-- **the compiler**: an expression and the new bodies, placed from index b on. -/
def comp : {G : List Ty} -> {t : Ty} -> Tm G t -> Nat -> E × List E
  | _, _, .var v, _ => (.hd (tlk (Var.idx v) .x), [])
  | _, _, .zero, _ => (.nl, [])
  | _, _, .succ n, b => ((.cn .nl (comp n b).1), (comp n b).2)
  | _, _, .tt, _ => (.cn .nl .nl, [])
  | _, _, .ff, _ => (.nl, [])
  | _, _, .ite c x y, b =>
    (.ifn (comp c b).1 (comp y ((b + (comp c b).2.length) + (comp x (b + (comp c b).2.length)).2.length)).1
      (comp x (b + (comp c b).2.length)).1,
     (comp c b).2 ++ ((comp x (b + (comp c b).2.length)).2 ++
       (comp y ((b + (comp c b).2.length) + (comp x (b + (comp c b).2.length)).2.length)).2))
  | _, _, .nil, _ => (.nl, [])
  | _, _, .cons a l, b => (.cn (comp a b).1 (comp l (b + (comp a b).2.length)).1, (comp a b).2 ++ (comp l (b + (comp a b).2.length)).2)
  | _, _, .pair a l, b => (.cn (comp a b).1 (comp l (b + (comp a b).2.length)).1, (comp a b).2 ++ (comp l (b + (comp a b).2.length)).2)
  | _, _, .fst p, b => (.hd (comp p b).1, (comp p b).2)
  | _, _, .snd p, b => (.tl (comp p b).1, (comp p b).2)
  | _, _, .lett a t, b =>
    (.call b (.cn (comp a ((b + 1) + (comp t (b + 1)).2.length)).1 .x),
     (comp t (b + 1)).1 :: ((comp t (b + 1)).2 ++ (comp a ((b + 1) + (comp t (b + 1)).2.length)).2))
  | _, _, .natcase n z s, b =>
    (.call b (.cn (comp n (((b + 3) + (comp z (b + 3)).2.length) + (comp s ((b + 3) + (comp z (b + 3)).2.length)).2.length)).1 .x),
     dNC b :: (comp z (b + 3)).1 :: (comp s ((b + 3) + (comp z (b + 3)).2.length)).1 :: ((comp z (b + 3)).2 ++
       ((comp s ((b + 3) + (comp z (b + 3)).2.length)).2 ++
         (comp n (((b + 3) + (comp z (b + 3)).2.length) + (comp s ((b + 3) + (comp z (b + 3)).2.length)).2.length)).2)))
  | _, _, .listcase l z s, b =>
    (.call b (.cn (comp l (((b + 3) + (comp z (b + 3)).2.length) + (comp s ((b + 3) + (comp z (b + 3)).2.length)).2.length)).1 .x),
     dLC b :: (comp z (b + 3)).1 :: (comp s ((b + 3) + (comp z (b + 3)).2.length)).1 :: ((comp z (b + 3)).2 ++
       ((comp s ((b + 3) + (comp z (b + 3)).2.length)).2 ++
         (comp l (((b + 3) + (comp z (b + 3)).2.length) + (comp s ((b + 3) + (comp z (b + 3)).2.length)).2.length)).2)))
  | _, _, .natrec n z s, b =>
    (.call b (.cn (comp n (((b + 3) + (comp z (b + 3)).2.length) + (comp s ((b + 3) + (comp z (b + 3)).2.length)).2.length)).1 .x),
     dNR b :: (comp z (b + 3)).1 :: (comp s ((b + 3) + (comp z (b + 3)).2.length)).1 :: ((comp z (b + 3)).2 ++
       ((comp s ((b + 3) + (comp z (b + 3)).2.length)).2 ++
         (comp n (((b + 3) + (comp z (b + 3)).2.length) + (comp s ((b + 3) + (comp z (b + 3)).2.length)).2.length)).2)))
  | _, _, .listrec l z s, b =>
    (.call b (.cn (comp l (((b + 3) + (comp z (b + 3)).2.length) + (comp s ((b + 3) + (comp z (b + 3)).2.length)).2.length)).1 .x),
     dLR b :: (comp z (b + 3)).1 :: (comp s ((b + 3) + (comp z (b + 3)).2.length)).1 :: ((comp z (b + 3)).2 ++
       ((comp s ((b + 3) + (comp z (b + 3)).2.length)).2 ++
         (comp l (((b + 3) + (comp z (b + 3)).2.length) + (comp s ((b + 3) + (comp z (b + 3)).2.length)).2.length)).2)))

/-- the program P holds the bodies Bs from index b on. -/
def InP (P : List E) : Nat -> List E -> Prop
  | _, [] => True
  | b, e :: Bs => nthE P b = e /\ InP P (b + 1) Bs

theorem e_len (b k : Nat) : b + (k + 1) = (b + 1) + k := by lib_nat

theorem inP_app (P : List E) : forall (A B : List E) (b : Nat), InP P b (A ++ B) -> InP P b A /\ InP P (b + A.length) B
  | [], B, b, h => ⟨True.intro, h⟩
  | e :: A, B, b, h => by
    have ⟨h1, h2⟩ := inP_app P A B (b + 1) h.2
    refine ⟨⟨h.1, h1⟩, ?_⟩
    show InP P (b + (A.length + 1)) B
    rw [e_len]
    exact h2

theorem comp_test : (comp (G := []) (.lett .zero (.var .z)) 0).1 = .call 0 (.cn .nl .x) := rfl

end Found.Pnp2969

#print axioms Found.Pnp2969.e_len
#print axioms Found.Pnp2969.inP_app
#print axioms Found.Pnp2969.comp_test
