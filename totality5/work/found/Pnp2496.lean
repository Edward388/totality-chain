/-
  T330 piece 2496. found/Pnp2496 -- W37 tool (cc), step 5: the mod-2 part of a depth-2 MOD_6 formula over F_4.
  Walls avoided: W47 (IP is cheap for depth-2 MOD_6; the target here is AND), W48, W49; nothing is approximated (W46).
  A bottom gate g = (L, k) of a depth-2 MOD_6 formula reads the count c = k + #{true literals of L} and outputs
  [c != 0 mod 6] = par c || [c != 0 mod 3] (gv). Over F_4 the parity of c is a sum of 3|L| + 1 terms (pT, sum_pT: a
  literal x_i is w^(x_i) + w^(2 x_i)), the mod-3 part is w^M + w^(2M) for the linear form M = m3 c (qT, sum_qT, m3_lin),
  and OR is a + b + ab; products of term lists are term lists (mulL, sum_mulL). So every bottom gate is a sum of
  9|L| + 5 terms, the mod-2 part of a top MOD_6 gate (the XOR of the bottom gates and par k0) is a sum of
  1 + sum_g (9|L_g| + 5) terms, and if it computes AND_n then 3^n <= 2^n (1 + wt G) (par_and).
    * par, m3, Lit, lv, cntL, BG, cnt, gv, qa, qb, litT, catT, pT, qT, zipS, mulTm, mulL, gT;
    * par_add, par_cons, m3_add, m3_cons, len_qa, m3_lin, u_add, mulC, prod_upd, prod_zs, mul_o, sum_lit, sum_app,
      sum_cat, sum_pT, add_z, sum_qT, mul4, prod_zip, val_mul, distR, sum_map, distL, sum_mulL, emb_or, all_app, all_litT,
      all_cat, all_pT, all_qT, len_zip, all_map, all_mulL, all_gT, sum_gT, len_app', len_mapT, len_mulL, len_cat, len_gT,
      xorB, topP, gTs, wt, sum_gTs, all_gTs, len_gTs, par_and.
  CIC dependence: none.
-/
import found.Pnp2495
import lib.Semi
namespace Found.Pnp2496
set_option autoImplicit false
open Found.Pnp2492 (F4 add mul S3 pw u prodU Tm val sumT AllLen and_sparse andF)
open Found.Pnp2493 (addS dS lin nzB emb emb_xor emb_nz pw_lin dS_lin andB emb_and pw_add)
open Found.Pnp2495 (zs updS upd_lin lin_split len_zs len_upd addS_assoc)
open LibAccEwAF2 (asgB)

def par : Nat -> Bool
  | 0 => false
  | N + 1 => !(par N)

def m3 : Nat -> S3
  | 0 => .s0
  | N + 1 => addS (m3 N) .s1

abbrev Lit := Prod Bool Nat

/-- The value of a literal: x_i if the sign is true, its negation otherwise. -/
def lv (x : List Bool) (l : Lit) : Bool := cond l.1 (asgB x l.2) (!(asgB x l.2))

def cntL (x : List Bool) : List Lit -> Nat
  | [] => 0
  | l :: L => cond (lv x l) (cntL x L + 1) (cntL x L)

/-- A bottom gate: literals and a constant count. -/
abbrev BG := Prod (List Lit) Nat

def cnt (g : BG) (x : List Bool) : Nat := g.2 + cntL x g.1

/-- The MOD_6 bottom gate. -/
def gv (g : BG) (x : List Bool) : Bool := par (cnt g x) || nzB (m3 (cnt g x))

def qa (n : Nat) : List Lit -> List S3
  | [] => zs n
  | l :: L => updS (qa n L) l.2 (cond l.1 .s1 .s2)

def qb : List Lit -> S3
  | [] => .s0
  | l :: L => addS (cond l.1 .s0 .s1) (qb L)

theorem par_add (k : Nat) : forall N : Nat, par (k + N) = xor (par k) (par N)
  | 0 => by show par k = xor (par k) false; cases par k <;> rfl
  | N + 1 => by
    show (!(par (k + N))) = xor (par k) (!(par N))
    rw [par_add k N]; cases par k <;> cases par N <;> rfl

theorem par_cons (x : List Bool) (l : Lit) (L : List Lit) : par (cntL x (l :: L)) = xor (lv x l) (par (cntL x L)) := by
  show par (cond (lv x l) (cntL x L + 1) (cntL x L)) = _
  cases lv x l with
  | true => show (!(par (cntL x L))) = xor true (par (cntL x L)); cases par (cntL x L) <;> rfl
  | false => show par (cntL x L) = xor false (par (cntL x L)); cases par (cntL x L) <;> rfl

theorem m3_add (k : Nat) : forall N : Nat, m3 (k + N) = addS (m3 k) (m3 N)
  | 0 => by show m3 k = addS (m3 k) .s0; cases m3 k <;> rfl
  | N + 1 => by
    show addS (m3 (k + N)) .s1 = addS (m3 k) (addS (m3 N) .s1)
    rw [m3_add k N, addS_assoc]

theorem m3_cons (x : List Bool) (l : Lit) (L : List Lit) :
    m3 (cntL x (l :: L)) = addS (cond (lv x l) .s1 .s0) (m3 (cntL x L)) := by
  show m3 (cond (lv x l) (cntL x L + 1) (cntL x L)) = _
  cases lv x l with
  | true => show addS (m3 (cntL x L)) .s1 = addS .s1 (m3 (cntL x L)); cases m3 (cntL x L) <;> rfl
  | false => show m3 (cntL x L) = addS .s0 (m3 (cntL x L)); cases m3 (cntL x L) <;> rfl

theorem len_qa (n : Nat) : forall L : List Lit, (qa n L).length = n
  | [] => len_zs n
  | l :: L => (len_upd _ l.2 _).trans (len_qa n L)

/-- **The mod-3 count is a linear form.** -/
theorem m3_lin (x : List Bool) : forall L : List Lit, m3 (cntL x L) = lin (qa x.length L) (qb L) x
  | [] => by
    show Found.Pnp2496.m3 0 = lin (zs x.length) .s0 x
    rw [lin_split, Found.Pnp2495.lin_zs]; rfl
  | l :: L => by
    rw [m3_cons, m3_lin x L, lin_split, lin_split (qa x.length (l :: L))]
    show _ = addS (lin (updS (qa x.length L) l.2 (cond l.1 .s1 .s2)) .s0 x) (addS (cond l.1 .s0 .s1) (qb L))
    rw [upd_lin _ x l.2 _ (len_qa x.length L)]
    show addS (cond (cond l.1 (asgB x l.2) (!(asgB x l.2))) .s1 .s0) _ = _
    generalize lin (qa x.length L) .s0 x = A; generalize qb L = B
    cases l.1 <;> cases asgB x l.2 <;> cases A <;> cases B <;> rfl

theorem u_add (h j : S3) (c : Bool) : u (addS h j) c = mul (u h c) (u j c) := by
  cases c
  · rfl
  · exact pw_add h j

theorem mulC (p q r : F4) : mul p (mul q r) = mul q (mul p r) := by
  cases p <;> cases q <;> cases r <;> rfl

theorem prod_upd : forall (a : List S3) (x : List Bool) (i : Nat) (j : S3), a.length = x.length ->
    prodU (updS a i j) x = mul (u j (asgB x i)) (prodU a x)
  | [], [], i, j, _ => by cases i <;> cases j <;> rfl
  | [], _ :: _, _, _, h => Nat.noConfusion h
  | _ :: _, [], _, _, h => Nat.noConfusion h
  | h :: a, c :: x, 0, j, _ => by
    show mul (u (addS h j) c) (prodU a x) = mul (u j c) (mul (u h c) (prodU a x))
    rw [u_add]; generalize prodU a x = P; cases h <;> cases j <;> cases c <;> cases P <;> rfl
  | h :: a, c :: x, i + 1, j, hl => by
    show mul (u h c) (prodU (updS a i j) x) = mul (u j (asgB x i)) (mul (u h c) (prodU a x))
    rw [prod_upd a x i j (Nat.succ.inj hl), mulC]

theorem prod_zs : forall x : List Bool, prodU (zs x.length) x = .o
  | [] => rfl
  | c :: x => by
    show mul (u .s0 c) (prodU (zs x.length) x) = .o
    rw [prod_zs x]; cases c <;> rfl

/-- The three terms of a literal: the constant, w^(x_i) and w^(2 x_i). -/
def litT (n : Nat) (l : Lit) : List Tm :=
  [(cond l.1 .z .o, zs n), (.o, updS (zs n) l.2 .s1), (.o, updS (zs n) l.2 .s2)]

def catT (n : Nat) : List Lit -> List Tm
  | [] => []
  | l :: L => litT n l ++ catT n L

theorem mul_o (c : F4) : mul c .o = c := by cases c <;> rfl

theorem sum_lit (x : List Bool) (l : Lit) : sumT (litT x.length l) x = emb (lv x l) := by
  show add (mul (cond l.1 .z .o) (prodU (zs x.length) x))
    (add (mul .o (prodU (updS (zs x.length) l.2 .s1) x)) (add (mul .o (prodU (updS (zs x.length) l.2 .s2) x)) .z)) = _
  rw [prod_upd _ x l.2 .s1 (len_zs x.length), prod_upd _ x l.2 .s2 (len_zs x.length), prod_zs]
  show _ = emb (cond l.1 (asgB x l.2) (!(asgB x l.2)))
  cases l.1 <;> cases asgB x l.2 <;> rfl

theorem sum_app (x : List Bool) : forall P Q : List Tm, sumT (P ++ Q) x = add (sumT P x) (sumT Q x)
  | [], Q => by show sumT Q x = add .z (sumT Q x); cases sumT Q x <;> rfl
  | t :: P, Q => by
    show add (val t x) (sumT (P ++ Q) x) = add (add (val t x) (sumT P x)) (sumT Q x)
    rw [sum_app x P Q]; generalize val t x = A; generalize sumT P x = B; generalize sumT Q x = C
    cases A <;> cases B <;> cases C <;> rfl

theorem sum_cat (x : List Bool) : forall L : List Lit, sumT (catT x.length L) x = emb (par (cntL x L))
  | [] => rfl
  | l :: L => by
    show sumT (litT x.length l ++ catT x.length L) x = _
    rw [sum_app, sum_lit, sum_cat x L, par_cons, emb_xor]

def pT (n : Nat) (g : BG) : List Tm := (emb (par g.2), zs n) :: catT n g.1

theorem sum_pT (x : List Bool) (g : BG) : sumT (pT x.length g) x = emb (par (cnt g x)) := by
  show add (mul (emb (par g.2)) (prodU (zs x.length) x)) (sumT (catT x.length g.1) x) = emb (par (g.2 + cntL x g.1))
  rw [prod_zs, mul_o, sum_cat, par_add, emb_xor]

def qT (n : Nat) (g : BG) : List Tm :=
  [(pw (addS (m3 g.2) (qb g.1)), qa n g.1), (pw (dS (addS (m3 g.2) (qb g.1))), (qa n g.1).map dS)]

theorem add_z (b : F4) : add b .z = b := by cases b <;> rfl

theorem sum_qT (x : List Bool) (g : BG) : sumT (qT x.length g) x = emb (nzB (m3 (cnt g x))) := by
  have e : m3 (cnt g x) = lin (qa x.length g.1) (addS (m3 g.2) (qb g.1)) x := by
    show m3 (g.2 + cntL x g.1) = _
    rw [m3_add, m3_lin, lin_split (qa x.length g.1) (qb g.1) x,
      lin_split (qa x.length g.1) (addS (m3 g.2) (qb g.1)) x]
    generalize lin (qa x.length g.1) .s0 x = A; generalize m3 g.2 = B; generalize qb g.1 = C
    cases A <;> cases B <;> cases C <;> rfl
  rw [e, emb_nz, pw_lin, dS_lin, pw_lin]
  show add (mul (pw (addS (m3 g.2) (qb g.1))) (prodU (qa x.length g.1) x))
    (add (mul (pw (dS (addS (m3 g.2) (qb g.1)))) (prodU ((qa x.length g.1).map dS) x)) .z) = _
  rw [add_z]

def zipS : List S3 -> List S3 -> List S3
  | [], [] => []
  | [], _ :: _ => []
  | _ :: _, [] => []
  | j :: a, h :: b => addS j h :: zipS a b

def mulTm (t s : Tm) : Tm := (mul t.1 s.1, zipS t.2 s.2)

def mulL : List Tm -> List Tm -> List Tm
  | [], _ => []
  | t :: P, Q => Q.map (mulTm t) ++ mulL P Q

theorem mul4 (a b c d : F4) : mul (mul a b) (mul c d) = mul (mul a c) (mul b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem prod_zip : forall (a b : List S3) (x : List Bool), a.length = x.length -> b.length = x.length ->
    prodU (zipS a b) x = mul (prodU a x) (prodU b x)
  | [], [], [], _, _ => rfl
  | [], [], _ :: _, h, _ => Nat.noConfusion h
  | [], _ :: _, _, h1, h2 => Nat.noConfusion (h1.trans h2.symm)
  | _ :: _, [], _, h1, h2 => Nat.noConfusion (h2.trans h1.symm)
  | _ :: _, _ :: _, [], h, _ => Nat.noConfusion h
  | j :: a, h :: b, c :: x, h1, h2 => by
    show mul (u (addS j h) c) (prodU (zipS a b) x) = mul (mul (u j c) (prodU a x)) (mul (u h c) (prodU b x))
    rw [u_add, prod_zip a b x (Nat.succ.inj h1) (Nat.succ.inj h2), mul4]

theorem val_mul (t s : Tm) (x : List Bool) (ht : t.2.length = x.length) (hs : s.2.length = x.length) :
    val (mulTm t s) x = mul (val t x) (val s x) := by
  show mul (mul t.1 s.1) (prodU (zipS t.2 s.2) x) = mul (mul t.1 (prodU t.2 x)) (mul s.1 (prodU s.2 x))
  rw [prod_zip _ _ x ht hs, mul4]

theorem distR (a b c : F4) : mul a (add b c) = add (mul a b) (mul a c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem sum_map (x : List Bool) (t : Tm) (ht : t.2.length = x.length) :
    forall Q : List Tm, AllLen x.length Q -> sumT (Q.map (mulTm t)) x = mul (val t x) (sumT Q x)
  | [], _ => by show Found.Pnp2492.F4.z = mul (val t x) .z; cases val t x <;> rfl
  | s :: Q, h => by
    show add (val (mulTm t s) x) (sumT (Q.map (mulTm t)) x) = mul (val t x) (add (val s x) (sumT Q x))
    rw [val_mul t s x ht h.1, sum_map x t ht Q h.2, distR]

theorem distL (a b c : F4) : mul (add a b) c = add (mul a c) (mul b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem sum_mulL (x : List Bool) (Q : List Tm) (hQ : AllLen x.length Q) :
    forall P : List Tm, AllLen x.length P -> sumT (mulL P Q) x = mul (sumT P x) (sumT Q x)
  | [], _ => by show Found.Pnp2492.F4.z = mul .z (sumT Q x); rfl
  | t :: P, h => by
    show sumT (Q.map (mulTm t) ++ mulL P Q) x = mul (add (val t x) (sumT P x)) (sumT Q x)
    rw [sum_app, sum_map x t h.1 Q hQ, sum_mulL x Q hQ P h.2, distL]

theorem emb_or (a b : Bool) : emb (a || b) = add (add (emb a) (emb b)) (mul (emb a) (emb b)) := by
  cases a <;> cases b <;> rfl

def gT (n : Nat) (g : BG) : List Tm := pT n g ++ qT n g ++ mulL (pT n g) (qT n g)

theorem all_app (n : Nat) : forall P Q : List Tm, AllLen n P -> AllLen n Q -> AllLen n (P ++ Q)
  | [], _, _, h => h
  | _ :: P, Q, h1, h2 => ⟨h1.1, all_app n P Q h1.2 h2⟩

theorem all_litT (n : Nat) (l : Lit) : AllLen n (litT n l) :=
  ⟨len_zs n, (len_upd _ _ _).trans (len_zs n), (len_upd _ _ _).trans (len_zs n), True.intro⟩

theorem all_cat (n : Nat) : forall L : List Lit, AllLen n (catT n L)
  | [] => True.intro
  | l :: L => all_app n _ _ (all_litT n l) (all_cat n L)

theorem all_pT (n : Nat) (g : BG) : AllLen n (pT n g) := ⟨len_zs n, all_cat n g.1⟩

theorem all_qT (n : Nat) (g : BG) : AllLen n (qT n g) :=
  ⟨len_qa n g.1, (Found.Pnp2493.len_map _).trans (len_qa n g.1), True.intro⟩

theorem len_zip : forall (a b : List S3) (n : Nat), a.length = n -> b.length = n -> (zipS a b).length = n
  | [], [], _, h, _ => h
  | [], _ :: _, _, h1, h2 => Nat.noConfusion (h1.trans h2.symm)
  | _ :: _, [], _, h1, h2 => Nat.noConfusion (h2.trans h1.symm)
  | _ :: _, _ :: _, 0, h, _ => Nat.noConfusion h
  | _ :: a, _ :: b, n + 1, h1, h2 => congrArg Nat.succ (len_zip a b n (Nat.succ.inj h1) (Nat.succ.inj h2))

theorem all_map (n : Nat) (t : Tm) (ht : t.2.length = n) : forall Q : List Tm, AllLen n Q -> AllLen n (Q.map (mulTm t))
  | [], _ => True.intro
  | s :: Q, h => ⟨len_zip t.2 s.2 n ht h.1, all_map n t ht Q h.2⟩

theorem all_mulL (n : Nat) (Q : List Tm) (hQ : AllLen n Q) : forall P : List Tm, AllLen n P -> AllLen n (mulL P Q)
  | [], _ => True.intro
  | t :: P, h => all_app n _ _ (all_map n t h.1 Q hQ) (all_mulL n Q hQ P h.2)

theorem all_gT (n : Nat) (g : BG) : AllLen n (gT n g) :=
  all_app n _ _ (all_app n _ _ (all_pT n g) (all_qT n g)) (all_mulL n _ (all_qT n g) _ (all_pT n g))

theorem sum_gT (x : List Bool) (g : BG) : sumT (gT x.length g) x = emb (gv g x) := by
  show sumT (pT x.length g ++ qT x.length g ++ mulL (pT x.length g) (qT x.length g)) x = emb (par (cnt g x) || nzB (m3 (cnt g x)))
  rw [sum_app, sum_app, sum_mulL x _ (all_qT x.length g) _ (all_pT x.length g), sum_pT, sum_qT, emb_or]

theorem len_app' : forall P Q : List Tm, (P ++ Q).length = P.length + Q.length
  | [], Q => (Nat.zero_add Q.length).symm
  | _ :: P, Q => by
    show (P ++ Q).length + 1 = P.length + 1 + Q.length
    rw [len_app' P Q]; generalize P.length = a; generalize Q.length = b; lib_nat

theorem len_mapT (t : Tm) : forall Q : List Tm, (Q.map (mulTm t)).length = Q.length
  | [] => rfl
  | _ :: Q => congrArg Nat.succ (len_mapT t Q)

theorem len_mulL (Q : List Tm) : forall P : List Tm, (mulL P Q).length = P.length * Q.length
  | [] => (Nat.zero_mul Q.length).symm
  | t :: P => by
    show (Q.map (mulTm t) ++ mulL P Q).length = (P.length + 1) * Q.length
    rw [len_app', len_mapT t Q, len_mulL Q P]
    generalize P.length = a; generalize Q.length = b; lib_nat

theorem len_cat (n : Nat) : forall L : List Lit, (catT n L).length = 3 * L.length
  | [] => rfl
  | l :: L => by
    show (litT n l ++ catT n L).length = 3 * (L.length + 1)
    rw [len_app', len_cat n L]; show 3 + 3 * L.length = _; generalize L.length = a; lib_nat

theorem len_gT (n : Nat) (g : BG) : (gT n g).length = 9 * g.1.length + 5 := by
  show (pT n g ++ qT n g ++ mulL (pT n g) (qT n g)).length = _
  rw [len_app', len_app', len_mulL]
  show (catT n g.1).length + 1 + 2 + ((catT n g.1).length + 1) * 2 = _
  rw [len_cat]; generalize g.1.length = a; lib_nat

/-- The XOR of the bottom gates. -/
def xorB : List BG -> List Bool -> Bool
  | [], _ => false
  | g :: G, x => xor (gv g x) (xorB G x)

/-- The mod-2 part of a top MOD_6 gate with constant k0. -/
def topP (G : List BG) (k0 : Nat) (x : List Bool) : Bool := xor (par k0) (xorB G x)

def gTs (n : Nat) : List BG -> List Tm
  | [] => []
  | g :: G => gT n g ++ gTs n G

def wt : List BG -> Nat
  | [] => 0
  | g :: G => 9 * g.1.length + 5 + wt G

theorem sum_gTs (x : List Bool) : forall G : List BG, sumT (gTs x.length G) x = emb (xorB G x)
  | [] => rfl
  | g :: G => by
    show sumT (gT x.length g ++ gTs x.length G) x = emb (xor (gv g x) (xorB G x))
    rw [sum_app, sum_gT, sum_gTs x G, emb_xor]

theorem all_gTs (n : Nat) : forall G : List BG, AllLen n (gTs n G)
  | [] => True.intro
  | g :: G => all_app n _ _ (all_gT n g) (all_gTs n G)

theorem len_gTs (n : Nat) : forall G : List BG, (gTs n G).length = wt G
  | [] => rfl
  | g :: G => by
    show (gT n g ++ gTs n G).length = _
    rw [len_app', len_gT, len_gTs n G]; rfl

/-- **The mod-2 part of a depth-2 MOD_6 formula computing AND_n has 3^n <= 2^n (1 + wt G).** -/
theorem par_and (n : Nat) (G : List BG) (k0 : Nat)
    (h : forall x : List Bool, x.length = n -> topP G k0 x = andB x) : 3 ^ n <= 2 ^ n * (1 + wt G) := by
  have hl : ((emb (par k0), zs n) :: gTs n G).length = 1 + wt G := by
    show (gTs n G).length + 1 = 1 + wt G
    rw [len_gTs]; exact Nat.add_comm _ _
  rw [← hl]
  apply and_sparse n ((emb (par k0), zs n) :: gTs n G)
    (show (zs n).length = n /\ AllLen n (gTs n G) from ⟨len_zs n, all_gTs n G⟩)
  intro x hx
  rw [← hx]
  show add (mul (emb (par k0)) (prodU (zs x.length) x)) (sumT (gTs x.length G) x) = andF x
  rw [prod_zs, mul_o, sum_gTs, ← emb_xor, ← emb_and]
  exact congrArg emb (h x hx)

end Found.Pnp2496

#print axioms Found.Pnp2496.par_add
#print axioms Found.Pnp2496.par_cons
#print axioms Found.Pnp2496.m3_add
#print axioms Found.Pnp2496.m3_cons
#print axioms Found.Pnp2496.len_qa
#print axioms Found.Pnp2496.m3_lin
#print axioms Found.Pnp2496.u_add
#print axioms Found.Pnp2496.mulC
#print axioms Found.Pnp2496.prod_upd
#print axioms Found.Pnp2496.prod_zs
#print axioms Found.Pnp2496.mul_o
#print axioms Found.Pnp2496.sum_lit
#print axioms Found.Pnp2496.sum_app
#print axioms Found.Pnp2496.sum_cat
#print axioms Found.Pnp2496.sum_pT
#print axioms Found.Pnp2496.add_z
#print axioms Found.Pnp2496.sum_qT
#print axioms Found.Pnp2496.mul4
#print axioms Found.Pnp2496.prod_zip
#print axioms Found.Pnp2496.val_mul
#print axioms Found.Pnp2496.distR
#print axioms Found.Pnp2496.sum_map
#print axioms Found.Pnp2496.distL
#print axioms Found.Pnp2496.sum_mulL
#print axioms Found.Pnp2496.emb_or
#print axioms Found.Pnp2496.all_app
#print axioms Found.Pnp2496.all_litT
#print axioms Found.Pnp2496.all_cat
#print axioms Found.Pnp2496.all_pT
#print axioms Found.Pnp2496.all_qT
#print axioms Found.Pnp2496.len_zip
#print axioms Found.Pnp2496.all_map
#print axioms Found.Pnp2496.all_mulL
#print axioms Found.Pnp2496.all_gT
#print axioms Found.Pnp2496.sum_gT
#print axioms Found.Pnp2496.len_app'
#print axioms Found.Pnp2496.len_mapT
#print axioms Found.Pnp2496.len_mulL
#print axioms Found.Pnp2496.len_cat
#print axioms Found.Pnp2496.len_gT
#print axioms Found.Pnp2496.sum_gTs
#print axioms Found.Pnp2496.all_gTs
#print axioms Found.Pnp2496.len_gTs
#print axioms Found.Pnp2496.par_and
