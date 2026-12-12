/-
  T330 piece 210. found/Pnp210 -- a parity-equation calculus refutes Tseitin constraints in
  linear size (contrast with the resolution bounds of Pnp207--209).

    * a line is a coefficient list c and a bit b, read as xor of (a k && c_k) = b; dot, xl;
    * XP A L: derivations from the lines A by adding two lines; size; sound;
    * allF, getB, dot_unit, allF_of: a derived line (c, true) with all coefficients false is
      recognised syntactically, and refutes A (xp_refutes);
    * incList u E: the vertex line of u, whose value is the parity at u (dot_inc, sat_vertex);
    * sum_line: the sum of the vertex lines of u <= k has size 2k+1 and value the sum of the
      parities; tseitin_xp: on a loop-free graph with all edges inside [0, m), m >= 1, and odd
      total charge, the vertex lines have a refutation of size 2m - 1;
    * q_xp: for the hypercube Q_d the refutation has size 2^{d+1} - 1.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp209

namespace Found.Pnp210

open Found.Pnp62 (beq_refl)
open Found.Pnp189 (bx bx_false Edges NoLoop edgeAt incB parL beq_ne)
open Found.Pnp190 (viol InV xorU handshake)
open Found.Pnp204 (p2 Q)

abbrev XL := List Bool × Bool

def dot (a : Nat -> Bool) : List Bool -> Nat -> Bool
  | [], _ => false
  | c :: cs, k => bx (a k && c) (dot a cs (k + 1))

def xl : List Bool -> List Bool -> List Bool
  | [], d => d
  | c :: cs, [] => c :: cs
  | c :: cs, e :: ds => bx c e :: xl cs ds

theorem and_bx (x c e : Bool) : (x && bx c e) = bx (x && c) (x && e) := by
  cases x <;> cases c <;> cases e <;> rfl

theorem dot_xl (a : Nat -> Bool) : forall (c d : List Bool) (k : Nat), dot a (xl c d) k = bx (dot a c k) (dot a d k)
  | [], _, _ => rfl
  | c :: cs, [], k => (bx_false _).symm
  | c :: cs, e :: ds, k => by
    show bx (a k && bx c e) (dot a (xl cs ds) (k + 1)) =
      bx (bx (a k && c) (dot a cs (k + 1))) (bx (a k && e) (dot a ds (k + 1)))
    rw [and_bx, dot_xl a cs ds (k + 1), Found.Pnp189.bx_swap4]

def sat (a : Nat -> Bool) (L : XL) : Prop := bx (dot a L.1 0) L.2 = false

def InX (L : XL) : List XL -> Prop
  | [] => False
  | M :: A => L = M \/ InX L A

inductive XP (A : List XL) : XL -> Type where
  | ax (L : XL) (h : InX L A) : XP A L
  | add (L1 L2 : XL) (p1 : XP A L1) (p2 : XP A L2) : XP A (xl L1.1 L2.1, bx L1.2 L2.2)

def XP.size {A : List XL} : {L : XL} -> XP A L -> Nat
  | _, .ax _ _ => 1
  | _, .add _ _ p1 p2 => p1.size + p2.size + 1

theorem sound (A : List XL) (a : Nat -> Bool) (hA : forall L, InX L A -> sat a L) :
    forall (L : XL), XP A L -> sat a L
  | _, .ax L h => hA L h
  | _, .add L1 L2 p1 p2 => by
    have s1 := sound A a hA L1 p1
    have s2 := sound A a hA L2 p2
    show bx (dot a (xl L1.1 L2.1) 0) (bx L1.2 L2.2) = false
    rw [dot_xl, Found.Pnp189.bx_swap4]
    have e1 : bx (dot a L1.1 0) L1.2 = false := s1
    have e2 : bx (dot a L2.1 0) L2.2 = false := s2
    rw [e1, e2]
    rfl

def allF : List Bool -> Bool
  | [] => true
  | c :: cs => !c && allF cs

def getB : List Bool -> Nat -> Bool
  | [], _ => false
  | c :: _, 0 => c
  | _ :: cs, i + 1 => getB cs i

theorem dot_allF (a : Nat -> Bool) : forall (c : List Bool) (k : Nat), allF c = true -> dot a c k = false
  | [], _, _ => rfl
  | c :: cs, k, h => by
    have h' : (!c && allF cs) = true := h
    cases c with
    | true => exact Bool.noConfusion h'
    | false =>
      show bx (a k && false) (dot a cs (k + 1)) = false
      rw [dot_allF a cs (k + 1) h']
      cases a k <;> rfl

/-- A derived line with no variables and value true refutes the axioms. -/
theorem xp_refutes (A : List XL) (c : List Bool) (p : XP A (c, true)) (hc : allF c = true)
    (a : Nat -> Bool) (hA : forall L, InX L A -> sat a L) : False := by
  have s := sound A a hA (c, true) p
  have s' : bx (dot a c 0) true = false := s
  rw [dot_allF a c 0 hc] at s'
  exact Bool.noConfusion s'

theorem dot_low (a : Nat -> Bool) : forall (c : List Bool) (k : Nat), (forall x, k <= x -> a x = false) -> dot a c k = false
  | [], _, _ => rfl
  | c :: cs, k, h => by
    show bx (a k && c) (dot a cs (k + 1)) = false
    rw [h k (Nat.le_refl k), dot_low a cs (k + 1) (fun x hx => h x (Nat.le_of_succ_le hx))]
    rfl

theorem dot_unit : forall (c : List Bool) (k i : Nat), dot (fun x => Nat.beq x (k + i)) c k = getB c i
  | [], _, _ => rfl
  | c :: cs, k, 0 => by
    show bx (Nat.beq k (k + 0) && c) (dot (fun x => Nat.beq x (k + 0)) cs (k + 1)) = c
    rw [Nat.add_zero, beq_refl, dot_low _ cs (k + 1) (fun x hx => beq_ne x k (fun q => by
      rw [q] at hx; exact Nat.not_succ_le_self k hx))]
    cases c <;> rfl
  | c :: cs, k, i + 1 => by
    have ne : Not (k = k + (i + 1)) := fun q =>
      Nat.lt_irrefl k (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right k i)) (Nat.le_of_eq q.symm))
    show bx (Nat.beq k (k + (i + 1)) && c) (dot (fun x => Nat.beq x (k + (i + 1))) cs (k + 1)) = getB cs i
    rw [beq_ne _ _ ne]
    have q : k + (i + 1) = k + 1 + i := (Nat.succ_add k i).symm
    rw [q]
    exact dot_unit cs (k + 1) i

theorem allF_of : forall c : List Bool, (forall i, getB c i = false) -> allF c = true
  | [], _ => rfl
  | c :: cs, h => by
    have h0 : c = false := h 0
    show (!c && allF cs) = true
    rw [h0, allF_of cs (fun i => h (i + 1))]
    rfl

/-- A line whose value is false under every assignment has all coefficients false. -/
theorem allF_of_dot (c : List Bool) (h : forall a : Nat -> Bool, dot a c 0 = false) : allF c = true :=
  allF_of c (fun i => by
    have t := dot_unit c 0 i
    rw [h] at t
    exact t.symm)

/-! ## Tseitin vertex lines -/

def incList (u : Nat) : Edges -> List Bool
  | [] => []
  | e :: E => incB u e :: incList u E

theorem dot_inc (a : Nat -> Bool) (u : Nat) : forall (E : Edges) (k : Nat), dot a (incList u E) k = parL a u k E
  | [], _ => rfl
  | e :: E, k => by
    show bx (a k && incB u e) (dot a (incList u E) (k + 1)) = bx (a k && incB u e) (parL a u (k + 1) E)
    rw [dot_inc a u E (k + 1)]

section
variable (E : Edges) (chi : Nat -> Bool)

def axs : Nat -> List XL
  | 0 => []
  | m + 1 => (incList m E, chi m) :: axs m

theorem sat_vertex (a : Nat -> Bool) (u : Nat) : sat a (incList u E, chi u) <-> viol E chi a u = false := by
  show bx (dot a (incList u E) 0) (chi u) = false <-> bx (parL a u 0 E) (chi u) = false
  rw [dot_inc]

theorem in_axs : forall (M u : Nat), u < M -> InX (incList u E, chi u) (axs E chi M)
  | 0, u, h => absurd h (Nat.not_lt_zero u)
  | M + 1, u, h => by
    cases Found.Pnp115.lt_succ_cases h with
    | inl lt => exact Or.inr (in_axs M u lt)
    | inr eq => rw [eq]; exact Or.inl rfl

def sumC : Nat -> List Bool
  | 0 => incList 0 E
  | k + 1 => xl (sumC k) (incList (k + 1) E)

def sumP (M : Nat) : forall k, k < M -> XP (axs E chi M) (sumC E k, xorU chi (k + 1))
  | 0, h => XP.ax (incList 0 E, chi 0) (in_axs E chi M 0 h)
  | k + 1, h => XP.add (sumC E k, xorU chi (k + 1)) (incList (k + 1) E, chi (k + 1))
      (sumP M k (Nat.lt_of_succ_lt h)) (XP.ax _ (in_axs E chi M (k + 1) h))

theorem size_sumP (M : Nat) : forall (k : Nat) (h : k < M), (sumP E chi M k h).size = k + k + 1
  | 0, _ => rfl
  | k + 1, h => by
    show (sumP E chi M k (Nat.lt_of_succ_lt h)).size + 1 + 1 = k + 1 + (k + 1) + 1
    rw [size_sumP M k (Nat.lt_of_succ_lt h), Nat.add_right_comm k 1 (k + 1)]
    rfl

theorem dot_sumC (a : Nat -> Bool) : forall k, dot a (sumC E k) 0 = xorU (fun u => parL a u 0 E) (k + 1)
  | 0 => by
    show dot a (incList 0 E) 0 = bx false (parL a 0 0 E)
    rw [dot_inc]
    rfl
  | k + 1 => by
    show dot a (xl (sumC E k) (incList (k + 1) E)) 0 = bx (xorU (fun u => parL a u 0 E) (k + 1)) (parL a (k + 1) 0 E)
    rw [dot_xl, dot_sumC a k, dot_inc]

/-- The vertex lines of a Tseitin instance with odd charge have a refutation of size 2m - 1. -/
theorem tseitin_xp (m : Nat) (hl : NoLoop E) (hv : InV E (m + 1)) (hodd : xorU chi (m + 1) = true) :
    Exists fun c : List Bool => allF c = true /\ Exists fun p : XP (axs E chi (m + 1)) (c, true) => p.size = m + m + 1 :=
  Exists.intro (sumC E m) (And.intro
    (allF_of_dot _ (fun a => by rw [dot_sumC]; exact handshake a (m + 1) E hl hv))
    (Exists.intro (hodd ▸ sumP E chi (m + 1) m (Nat.lt_succ_self m)) (by
      have t := size_sumP E chi (m + 1) m (Nat.lt_succ_self m)
      revert t
      generalize sumP E chi (m + 1) m (Nat.lt_succ_self m) = p
      generalize xorU chi (m + 1) = b at hodd p
      cases hodd
      exact id)))

end

theorem q_inv (d : Nat) : InV (Q d) (p2 d) := fun j x y h =>
  have t := Found.Pnp205.q_edges d j (x, y) h
  And.intro (Nat.lt_trans t.1 t.2) t.2

/-- Hypercube Tseitin constraints with odd charge are refuted in size 2^{d+1} - 1 by adding lines. -/
theorem q_xp (chi : Nat -> Bool) (d m : Nat) (hm : p2 d = m + 1) (hodd : xorU chi (m + 1) = true) :
    Exists fun c : List Bool => allF c = true /\
      Exists fun p : XP (axs (Q d) chi (m + 1)) (c, true) => p.size = m + m + 1 :=
  tseitin_xp (Q d) chi m (Found.Pnp205.q_noloop d) (hm ▸ q_inv d) hodd

end Found.Pnp210

#print axioms Found.Pnp210.and_bx
#print axioms Found.Pnp210.dot_xl
#print axioms Found.Pnp210.sound
#print axioms Found.Pnp210.dot_allF
#print axioms Found.Pnp210.xp_refutes
#print axioms Found.Pnp210.dot_low
#print axioms Found.Pnp210.dot_unit
#print axioms Found.Pnp210.allF_of
#print axioms Found.Pnp210.allF_of_dot
#print axioms Found.Pnp210.dot_inc
#print axioms Found.Pnp210.sat_vertex
#print axioms Found.Pnp210.in_axs
#print axioms Found.Pnp210.size_sumP
#print axioms Found.Pnp210.dot_sumC
#print axioms Found.Pnp210.tseitin_xp
#print axioms Found.Pnp210.q_inv
#print axioms Found.Pnp210.q_xp
