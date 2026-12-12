/-
  T321. found/RootBundle -- the group of the chain, the Lie algebra sl(2) and the
  exponential map, principal bundles, connections, curvature and the non-abelian
  Bianchi identity, as a root of the chain.

  The group is not derived anew; it is what the one-source chain (OneMove) already has:
    * composition: maps in a row (links 9-12, comp_assoc by rfl);
    * identity: id (link 1), carried as the pair diag id (link 4);
    * inverse: a pair (f, g) of maps flipped by the swap sw (links 1-8);
    * inverse laws: the two triangle equalities of the pair, g (f x) = x and f (g x) = x.
  `group_from_chain` collects the four. Nothing is assumed beyond them.
  Then: integers (link 23) -> 2x2 integer matrices -> the Lie algebra sl(2) with the
  commutator bracket and the exponential of a nilpotent element; the principal bundle
  (site, group element) with the group acting on the right; connections (a pair per
  edge), gauge change and curvature (the Yang-Mills case: F' = k^-1 F k); and the
  Bianchi identity, non-abelian: on a cube with arbitrary invertible transports on its
  twelve edges, the six face holonomies carried to one corner multiply to the identity.
  With the frame group it is the second Bianchi identity of general relativity; with
  U(1) it is dF = 0.
  Written with ASCII forms only (the paper's listing font).
  CIC dependence: the unit laws hold by rfl through definitional eta (functions and
  structures).
-/
import found.user.OneMove

namespace Found.RootBundle

open OneMove

/-! ## The group of the chain -/

variable {X : Type}

/-- The two triangle equalities of a pair of maps (f, g): g after f and f after g are id. -/
def Inv (p : Pair (X -> X) (X -> X)) : Prop :=
  (forall x, p2 p (p1 p x) = x) /\ (forall x, p1 p (p2 p x) = x)

/-- Composition (first p, then q), on both members of the pairs. -/
def gcomp (p q : Pair (X -> X) (X -> X)) : Pair (X -> X) (X -> X) :=
  Pair.mk (fun x => p1 q (p1 p x)) (fun x => p2 p (p2 q x))

/-- The group of the chain: associativity and the unit laws by rfl, the inverse laws from the
triangle equalities of the pair, and composition keeps the triangle equalities. -/
theorem group_from_chain (p q r : Pair (X -> X) (X -> X)) :
    gcomp (gcomp p q) r = gcomp p (gcomp q r) /\
    gcomp (diag idf) p = p /\ gcomp p (diag idf) = p /\
    (Inv p -> (forall x, p1 (gcomp p (sw p)) x = x) /\ (forall x, p1 (gcomp (sw p) p) x = x)) /\
    (Inv p -> Inv q -> Inv (gcomp p q)) :=
  And.intro rfl (And.intro rfl (And.intro rfl (And.intro
    (fun h => And.intro h.1 h.2)
    (fun hp hq => And.intro
      (fun x => Eq.trans (congrArg (p2 p) (hq.1 (p1 p x))) (hp.1 x))
      (fun x => Eq.trans (congrArg (p1 q) (hp.2 (p2 q x))) (hq.2 x))))))

/-! ## Lie algebra sl(2) and the exponential map, on 2x2 integer matrices -/

structure M2 where
  a : Int
  b : Int
  c : Int
  d : Int

def mmul (x y : M2) : M2 :=
  M2.mk (x.a * y.a + x.b * y.c) (x.a * y.b + x.b * y.d) (x.c * y.a + x.d * y.c) (x.c * y.b + x.d * y.d)

def msub (x y : M2) : M2 := M2.mk (x.a - y.a) (x.b - y.b) (x.c - y.c) (x.d - y.d)

def msmul (k : Int) (x : M2) : M2 := M2.mk (k * x.a) (k * x.b) (k * x.c) (k * x.d)

/-- The commutator bracket. -/
def br (x y : M2) : M2 := msub (mmul x y) (mmul y x)

def he : M2 := M2.mk 0 1 0 0
def hf : M2 := M2.mk 0 0 1 0
def hh : M2 := M2.mk 1 0 0 (-1)

theorem sl2_he : br hh he = msmul 2 he := rfl
theorem sl2_hf : br hh hf = msmul (-2) hf := rfl
theorem sl2_ef : br he hf = hh := rfl

/-- The exponential of the nilpotent `t e` (its square is zero): `1 + t e`. -/
def expE (t : Int) : M2 := M2.mk 1 t 0 1

theorem he_sq : mmul he he = M2.mk 0 0 0 0 := rfl

/-! Four facts of integer multiplication, by cases on the integer. -/
theorem i_mul_zero (s : Int) : s * 0 = 0 := by cases s <;> rfl
theorem i_zero_mul (t : Int) : 0 * t = 0 := by
  cases t with
  | ofNat m => exact congrArg Int.ofNat (Nat.zero_mul m)
  | negSucc m => exact congrArg Int.negOfNat (Nat.zero_mul (Nat.succ m))
theorem i_one_mul (t : Int) : 1 * t = t := by
  cases t with
  | ofNat m => exact congrArg Int.ofNat (Nat.one_mul m)
  | negSucc m => exact congrArg Int.negOfNat (Nat.one_mul (Nat.succ m))
theorem i_mul_one (s : Int) : s * 1 = s := by
  cases s with
  | ofNat n => exact congrArg Int.ofNat (Nat.mul_one n)
  | negSucc n => exact congrArg Int.negOfNat (Nat.mul_one (Nat.succ n))

/-- One-parameter group law: exp(s e) exp(t e) = exp((t + s) e). -/
theorem expE_add (s t : Int) : mmul (expE s) (expE t) = expE (t + s) := by
  show M2.mk (1 * 1 + s * 0) (1 * t + s * 1) (0 * 1 + 1 * 0) (0 * t + 1 * 1) = M2.mk 1 (t + s) 0 1
  rw [i_mul_zero s, i_one_mul t, i_mul_one s, i_zero_mul t]
  rfl

/-! ## Principal bundle and connection -/

/-- The right action on the principal bundle over the sites `S`: (site, group element). -/
def act {S : Type} (p : Pair S (Pair (X -> X) (X -> X))) (h : Pair (X -> X) (X -> X)) :
    Pair S (Pair (X -> X) (X -> X)) := Pair.mk (p1 p) (gcomp (p2 p) h)

theorem act_fibre {S : Type} (p : Pair S (Pair (X -> X) (X -> X))) (h : Pair (X -> X) (X -> X)) :
    p1 (act p h) = p1 p := rfl

/-- The action is free: if h moves no point of the fibre, h acts as the identity. -/
theorem act_free {S : Type} (p : Pair S (Pair (X -> X) (X -> X))) (h : Pair (X -> X) (X -> X))
    (hp : Inv (p2 p)) (e : forall x, p1 (p2 (act p h)) x = p1 (p2 p) x) :
    forall y, p1 h y = y := by
  intro y
  have t2 : p1 h (p1 (p2 p) (p2 (p2 p) y)) = p1 (p2 p) (p2 (p2 p) y) := e (p2 (p2 p) y)
  have r : p1 (p2 p) (p2 (p2 p) y) = y := hp.2 y
  rw [r] at t2
  exact t2

/-- Gauge change by k at every site: first k(x)^-1, then U(x,y), then k(y). -/
def gauge {S : Type} (k : S -> Pair (X -> X) (X -> X)) (U : S -> S -> Pair (X -> X) (X -> X)) :
    S -> S -> Pair (X -> X) (X -> X) :=
  fun x y => gcomp (gcomp (sw (k x)) (U x y)) (k y)

/-- Curvature on the plaquette x1 x2 x3 x4: the holonomy around it. -/
def curv {S : Type} (U : S -> S -> Pair (X -> X) (X -> X)) (x1 x2 x3 x4 : S) : Pair (X -> X) (X -> X) :=
  gcomp (gcomp (gcomp (U x1 x2) (U x2 x3)) (U x3 x4)) (U x4 x1)

/-- Curvature changes covariantly: F' = k(x1)^-1 F k(x1) (the Yang-Mills case). -/
theorem curv_gauge {S : Type} (k : S -> Pair (X -> X) (X -> X)) (hk : forall s, Inv (k s))
    (U : S -> S -> Pair (X -> X) (X -> X)) (x1 x2 x3 x4 : S) (v : X) :
    p1 (curv (gauge k U) x1 x2 x3 x4) v = p1 (gcomp (gcomp (sw (k x1)) (curv U x1 x2 x3 x4)) (k x1)) v := by
  show p1 (k x1) (p1 (U x4 x1) (p2 (k x4) (p1 (k x4) (p1 (U x3 x4) (p2 (k x3) (p1 (k x3) (p1 (U x2 x3) (p2 (k x2) (p1 (k x2) (p1 (U x1 x2) (p2 (k x1) (v)))))))))))) = p1 (k x1) (p1 (U x4 x1) (p1 (U x3 x4) (p1 (U x2 x3) (p1 (U x1 x2) (p2 (k x1) v)))))
  rw [(hk x2).1, (hk x3).1, (hk x4).1]

/-! ## The Bianchi identity (non-abelian) -/

/-- The cube 0..7 (0 = (0,0,0), 1 = (1,0,0), 2 = (0,1,0), 3 = (1,1,0), 4 = (0,0,1), ...) with
transports on its twelve edges: x-edges ua 0->1, ub 2->3, uc 4->5, ud 6->7; y-edges ue 0->2,
uf 1->3, ug 4->6, uh 5->7; z-edges ui 0->4, uj 1->5, uk 2->6, ul 3->7 (each a pair with its
triangle equalities; p1 walks the edge forwards, p2 backwards). Faces as loops: bottom 0-1-3-2,
front 0-1-5-4 at 0, right 1-3-7-5 at 1, back 3-2-6-7 at 3, left 2-0-4-6 at 2, top 4-5-7-6 at 4.
Bianchi: the bottom holonomy equals the product of the other five, each carried to the corner 0
along the paths p1 = 0-4-5-1, p3 = p1 1-5-7-3, p2 = p3 3-7-6-2, and 0-4 for the top:
  bottom = front * p1 right p1^-1 * p3 back p3^-1 * p2 left p2^-1 * (0-4) top (0-4)^-1.
As one walk -- bottom^-1, then the right side -- it is the word
  e b F A a j C I i c J f l H J j h L B k d L l D K E i g K k G I
(capital = edge walked backwards), and it acts as the identity on every point. -/
theorem bianchi (ua ub uc ud ue uf ug uh ui uj uk ul : Pair (X -> X) (X -> X))
    (ha : Inv ua) (hb : Inv ub) (hc : Inv uc) (hd : Inv ud) (he : Inv ue) (hf : Inv uf) (hg : Inv ug) (hh : Inv uh) (hi : Inv ui) (hj : Inv uj) (hk : Inv uk) (hl : Inv ul) (x : X) :
    p2 ui (p2 ug (p1 uk (p2 uk (p1 ug (p1 ui (p2 ue (p2 uk (p2 ud (p1 ul (p2 ul (p1 ud (p1 uk (p2 ub (p2 ul (p1 uh (p1 uj (p2 uj (p2 uh (p1 ul (p1 uf (p2 uj (p1 uc (p1 ui (p2 ui (p2 uc (p1 uj (p1 ua (p2 ua (p2 uf (p1 ub (p1 ue (x)))))))))))))))))))))))))))))))) = x := by
  repeat (first | rw [ha.1] | rw [ha.2] | rw [hb.1] | rw [hb.2] | rw [hc.1] | rw [hc.2] | rw [hd.1] | rw [hd.2] | rw [he.1] | rw [he.2] | rw [hf.1] | rw [hf.2] | rw [hg.1] | rw [hg.2] | rw [hh.1] | rw [hh.2] | rw [hi.1] | rw [hi.2] | rw [hj.1] | rw [hj.2] | rw [hk.1] | rw [hk.2] | rw [hl.1] | rw [hl.2])

end Found.RootBundle

#print axioms Found.RootBundle.group_from_chain
#print axioms Found.RootBundle.sl2_he
#print axioms Found.RootBundle.sl2_hf
#print axioms Found.RootBundle.sl2_ef
#print axioms Found.RootBundle.he_sq
#print axioms Found.RootBundle.i_mul_zero
#print axioms Found.RootBundle.i_zero_mul
#print axioms Found.RootBundle.i_one_mul
#print axioms Found.RootBundle.i_mul_one
#print axioms Found.RootBundle.expE_add
#print axioms Found.RootBundle.act_fibre
#print axioms Found.RootBundle.act_free
#print axioms Found.RootBundle.curv_gauge
#print axioms Found.RootBundle.bianchi
