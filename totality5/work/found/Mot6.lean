/-
  T333 piece Mot6. found/Mot6 -- the product of two projective varieties (Segre), the ground for
  correspondences (definition ladder toward the standard conjectures and motives).

  For X in P^n and Y in P^m the product X x Y sits in P^((n+1)(m+1)-1) with coordinates
  z_(i,j) = x_i y_j (index i (m+1) + j). Its generators are the 2 x 2 minors
  z_ij z_kl - z_il z_kj, and for every degree-e part f_e of a generator f of X and every
  monomial y^b of degree e the polynomial f_e(x) y^b rewritten in the z (pair the variable lists of
  each term with the list of b), and symmetrically for Y. A term x^a y^b becomes the z-monomial
  of the paired index list; zvec pads it to length (n+1)(m+1). All generators are homogeneous
  (allD_segX, allD_segY, allD_minor with Mot5.homog_of_terms; the variety prodV is assembled in
  Mot7).
    * rep, idxL, bump, padZ, raw, zvec, zipP, filtD, degs, segX, segY, minor, pairs, minors, prodGens;
    * tdeg_rep, tdeg_bump, tdeg_pad, tdeg_raw, tdeg_zvec, len_app', len_idxL, len_zipP, filtD_deg,
      allD_of_mem, mem_map', allD_segX, allD_segY, allD_minor.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Mot5

namespace Found.Mot6

open DetChain (CRing)
open Found.Mot1 (Mon Pol tdeg Homog)
open Found.Mot2 (PVar)
open Found.Mot4 (monsDeg)
open Found.Mot5 (AllD homog_of_terms)

/-- a copies of i. -/
def rep (i : Nat) : Nat -> List Nat
  | 0 => []
  | a + 1 => i :: rep i a

/-- The variable indices of a monomial, each repeated by its exponent (first index i). -/
def idxL (i : Nat) : Mon -> List Nat
  | [] => []
  | a :: l => rep i a ++ idxL (i + 1) l

/-- Add one to position k (extending by zeros when needed). -/
def bump : Nat -> Mon -> Mon
  | 0, [] => [1]
  | 0, a :: l => (a + 1) :: l
  | k + 1, [] => 0 :: bump k []
  | k + 1, a :: l => a :: bump k l

def padZ : Nat -> Mon -> Mon
  | 0, l => l
  | w + 1, [] => 0 :: padZ w []
  | w + 1, a :: l => a :: padZ w l

def raw : List Nat -> Mon
  | [] => []
  | k :: ps => bump k (raw ps)

/-- The exponent vector of the product of the variables listed in ps, padded to length w. -/
def zvec (w : Nat) (ps : List Nat) : Mon := padZ w (raw ps)

/-- Pair two index lists into product indices i (m+1) + j. -/
def zipP (m1 : Nat) : List Nat -> List Nat -> List Nat
  | i :: a, j :: b => (i * m1 + j) :: zipP m1 a b
  | [], _ => []
  | _ :: _, [] => []

/-- The terms of total degree e. -/
def filtD {R : Type} (e : Nat) : Pol R -> Pol R
  | [] => []
  | t :: p => selP (Nat.beq (tdeg t.2) e) (t :: filtD e p) (filtD e p)
where selP : Bool -> Pol R -> Pol R -> Pol R
  | true, a, _ => a
  | false, _, b => b

/-- The total degrees of the terms. -/
def degs {R : Type} (p : Pol R) : List Nat := p.map (fun t => tdeg t.2)

section
variable {R : Type} (K : CRing R)

/-- f_e(x) y^b in the z-coordinates. -/
def segX (w m1 e : Nat) (f : Pol R) (b : Mon) : Pol R :=
  (filtD e f).map (fun t => (t.1, zvec w (zipP m1 (idxL 0 t.2) (idxL 0 b))))

/-- x^a g_e(y) in the z-coordinates. -/
def segY (w m1 e : Nat) (g : Pol R) (a : Mon) : Pol R :=
  (filtD e g).map (fun t => (t.1, zvec w (zipP m1 (idxL 0 a) (idxL 0 t.2))))

/-- The minor z_ij z_kl - z_il z_kj. -/
def minor (w m1 i j k l : Nat) : Pol R :=
  [(K.one, zvec w [i * m1 + j, k * m1 + l]), (K.neg K.one, zvec w [i * m1 + l, k * m1 + j])]

def pairs : Nat -> Nat -> List (Nat × Nat)
  | 0, _ => []
  | a + 1, b => (List.range b).map (fun j => (a, j)) ++ pairs a b

def minors (w m1 n1 : Nat) : List (Pol R) :=
  (pairs n1 m1).flatMap (fun p => (pairs n1 m1).map (fun q => minor K w m1 p.1 p.2 q.1 q.2))

def prodGens (X Y : PVar K) : List (Pol R) :=
  minors K ((X.n + 1) * (Y.n + 1)) (Y.n + 1) (X.n + 1) ++
  (X.gens.flatMap (fun f => (degs f).flatMap (fun e =>
    (monsDeg (Y.n + 1) e).map (fun b => segX ((X.n + 1) * (Y.n + 1)) (Y.n + 1) e f b)))) ++
  (Y.gens.flatMap (fun g => (degs g).flatMap (fun e =>
    (monsDeg (X.n + 1) e).map (fun a => segY ((X.n + 1) * (Y.n + 1)) (Y.n + 1) e g a))))

end

theorem tdeg_rep (i : Nat) : forall a : Nat, (rep i a).length = a
  | 0 => rfl
  | a + 1 => congrArg Nat.succ (tdeg_rep i a)

theorem tdeg_bump : forall (k : Nat) (v : Mon), tdeg (bump k v) = tdeg v + 1
  | 0, [] => rfl
  | 0, a :: l => by
    show (a + 1) + tdeg l = (a + tdeg l) + 1
    rw [Nat.add_right_comm]
  | k + 1, [] => by
    show 0 + tdeg (bump k []) = 0 + 1
    rw [tdeg_bump k []]
    rfl
  | k + 1, a :: l => by
    show a + tdeg (bump k l) = (a + tdeg l) + 1
    rw [tdeg_bump k l, Nat.add_assoc]

theorem tdeg_pad : forall (w : Nat) (v : Mon), tdeg (padZ w v) = tdeg v
  | 0, _ => rfl
  | w + 1, [] => by
    show 0 + tdeg (padZ w []) = 0
    rw [tdeg_pad w []]
    rfl
  | w + 1, a :: l => by
    show a + tdeg (padZ w l) = a + tdeg l
    rw [tdeg_pad w l]

theorem tdeg_raw : forall ps : List Nat, tdeg (raw ps) = ps.length
  | [] => rfl
  | k :: ps => by
    show tdeg (bump k (raw ps)) = ps.length + 1
    rw [tdeg_bump, tdeg_raw ps]

theorem tdeg_zvec (w : Nat) (ps : List Nat) : tdeg (zvec w ps) = ps.length :=
  (tdeg_pad w (raw ps)).trans (tdeg_raw ps)

theorem len_app' {A : Type} : forall (a b : List A), (a ++ b).length = a.length + b.length
  | [], b => (Nat.zero_add _).symm
  | _ :: a, b => by
    show (a ++ b).length + 1 = (a.length + 1) + b.length
    rw [len_app' a b, Nat.add_right_comm]

theorem len_idxL : forall (i : Nat) (v : Mon), (idxL i v).length = tdeg v
  | _, [] => rfl
  | i, a :: l => by
    show (rep i a ++ idxL (i + 1) l).length = a + tdeg l
    rw [len_app', tdeg_rep, len_idxL (i + 1) l]

theorem len_zipP (m1 : Nat) : forall (a b : List Nat), a.length = b.length -> (zipP m1 a b).length = a.length
  | [], _, _ => rfl
  | _ :: _, [], h => Nat.noConfusion h
  | _ :: a, _ :: b, h => congrArg Nat.succ (len_zipP m1 a b (Nat.succ.inj h))

theorem filtD_deg {R : Type} (e : Nat) : forall (p : Pol R) (t : R × Mon), t ∈ filtD e p -> tdeg t.2 = e
  | [], _, h => nomatch h
  | s :: p, t, h => by
    cases hs : Nat.beq (tdeg s.2) e with
    | true =>
      have h' : t ∈ s :: filtD e p := by
        have q : filtD e (s :: p) = filtD.selP (Nat.beq (tdeg s.2) e) (s :: filtD e p) (filtD e p) := rfl
        rw [q, hs] at h
        exact h
      cases h' with
      | head => exact Found.Pnp2.beq_eq _ _ hs
      | tail _ h2 => exact filtD_deg e p t h2
    | false =>
      have q : filtD e (s :: p) = filtD.selP (Nat.beq (tdeg s.2) e) (s :: filtD e p) (filtD e p) := rfl
      rw [q, hs] at h
      exact filtD_deg e p t h

/-- AllD from a membership statement on the terms. -/
theorem allD_of_mem {R : Type} (d : Nat) : forall p : Pol R, (forall t, t ∈ p -> tdeg t.2 = d) -> AllD d p
  | [], _ => True.intro
  | t :: p, h => And.intro (h t (List.Mem.head p)) (allD_of_mem d p (fun s hs => h s (List.Mem.tail t hs)))

theorem mem_map' {A B : Type} (h : A -> B) (y : B) : forall l : List A, y ∈ l.map h -> Exists fun x => x ∈ l /\ h x = y
  | [], hy => nomatch hy
  | a :: l, hy => by
    cases hy with
    | head => exact Exists.intro a (And.intro (List.Mem.head l) rfl)
    | tail _ h2 =>
      have ⟨x, hx, e⟩ := mem_map' h y l h2
      exact Exists.intro x (And.intro (List.Mem.tail a hx) e)

section
variable {R : Type} (K : CRing R)

theorem allD_segX (w m1 e : Nat) (f : Pol R) (b : Mon) (hb : tdeg b = e) : AllD e (segX w m1 e f b) := by
  apply allD_of_mem
  intro t ht
  have ⟨s, hs, est⟩ := mem_map' _ t (filtD e f) ht
  rw [<- est]
  show tdeg (zvec w (zipP m1 (idxL 0 s.2) (idxL 0 b))) = e
  have h1 : (idxL 0 s.2).length = e := (len_idxL 0 s.2).trans (filtD_deg e f s hs)
  have h2 : (idxL 0 b).length = e := (len_idxL 0 b).trans hb
  rw [tdeg_zvec, len_zipP m1 _ _ (h1.trans h2.symm), h1]

theorem allD_segY (w m1 e : Nat) (g : Pol R) (a : Mon) (ha : tdeg a = e) : AllD e (segY w m1 e g a) := by
  apply allD_of_mem
  intro t ht
  have ⟨s, hs, est⟩ := mem_map' _ t (filtD e g) ht
  rw [<- est]
  show tdeg (zvec w (zipP m1 (idxL 0 a) (idxL 0 s.2))) = e
  have h1 : (idxL 0 a).length = e := (len_idxL 0 a).trans ha
  have h2 : (idxL 0 s.2).length = e := (len_idxL 0 s.2).trans (filtD_deg e g s hs)
  rw [tdeg_zvec, len_zipP m1 _ _ (h1.trans h2.symm), h1]

theorem allD_minor (w m1 i j k l : Nat) : AllD 2 (minor K w m1 i j k l) :=
  And.intro (tdeg_zvec w _) (And.intro (tdeg_zvec w _) True.intro)

end

end Found.Mot6

#print axioms Found.Mot6.tdeg_rep
#print axioms Found.Mot6.tdeg_bump
#print axioms Found.Mot6.tdeg_pad
#print axioms Found.Mot6.tdeg_raw
#print axioms Found.Mot6.tdeg_zvec
#print axioms Found.Mot6.len_app'
#print axioms Found.Mot6.len_idxL
#print axioms Found.Mot6.len_zipP
#print axioms Found.Mot6.filtD_deg
#print axioms Found.Mot6.allD_of_mem
#print axioms Found.Mot6.mem_map'
#print axioms Found.Mot6.allD_segX
#print axioms Found.Mot6.allD_segY
#print axioms Found.Mot6.allD_minor
