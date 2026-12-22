/-
  T330 piece 2557. found/Pnp2557 -- W59 (linear AND bound), step P1: characters of Z_6^t with values in F_7.
  Following Alford, Granville and Pomerance (Annals 139, 1994, Theorem 1.1; the van Emde Boas-Kruyswijk bound),
  we use the prime q = 7 = 6 + 1 and the element 3 of order 6 in F_7. om e = 3^e mod 7 depends only on e mod 6
  (table tb), and om (a + b) = om a om b mod 7 (om_add). A character is a list c of exponents; chi c h =
  om (sum_i c_i h_i) for a vector h : Nat -> Nat (dot). The list allC t of all 6^t characters (len_allC) satisfies
  the orthogonality relation sum_c chi c h = 6^t [h = 0 mod 6 on the first t coordinates] mod 7 (orth).
    * E, e_refl, e_symm, e_trans, e_add, e_mul, e_md, le6, tb, om, tbl, om_add, dot, sh, dot_add, sumL, sumL_app,
      sumL_mul, sumL_congr, m6, allC, len_m6, len_allC, zz, s6, om_sum, sum_m6, orth.
  CIC dependence: none.
-/
import lib.ModN
import lib.Semi
namespace Found.Pnp2557
set_option autoImplicit false
open LibMod (md)

/-- Equality mod 7. -/
def E (a b : Nat) : Prop := md 7 a = md 7 b

theorem p7 : 0 < 7 := Nat.zero_lt_succ 6
theorem p6 : 0 < 6 := Nat.zero_lt_succ 5

theorem e_refl (a : Nat) : E a a := rfl
theorem e_symm {a b : Nat} (h : E a b) : E b a := h.symm
theorem e_trans {a b c : Nat} (h1 : E a b) (h2 : E b c) : E a c := h1.trans h2

theorem e_add {a a' b b' : Nat} (ha : E a a') (hb : E b b') : E (a + b) (a' + b') := by
  show md 7 (a + b) = md 7 (a' + b')
  rw [LibMod.md_add p7 a b, LibMod.md_add p7 a' b']
  rw [show md 7 a = md 7 a' from ha, show md 7 b = md 7 b' from hb]

theorem e_mul {a a' b b' : Nat} (ha : E a a') (hb : E b b') : E (a * b) (a' * b') := by
  show md 7 (a * b) = md 7 (a' * b')
  rw [LibMod.md_mul p7 a b, LibMod.md_mul p7 a' b']
  rw [show md 7 a = md 7 a' from ha, show md 7 b = md 7 b' from hb]

theorem e_md (a : Nat) : E (md 7 a) a := LibMod.md_md p7 a

theorem le6 (k : Nat) : Not (k + 6 < 6) := fun h =>
  Nat.not_succ_le_self 6 (Nat.le_trans (Nat.succ_le_succ (Nat.le_add_left 6 k)) h)

def tb : Nat -> Nat
  | 0 => 1
  | 1 => 3
  | 2 => 2
  | 3 => 6
  | 4 => 4
  | 5 => 5
  | _ + 6 => 1

/-- 3^e mod 7. -/
def om (e : Nat) : Nat := tb (md 6 e)

theorem tbl : forall r s : Nat, r < 6 -> s < 6 -> tb (md 6 (r + s)) = md 7 (tb r * tb s)
  | 0, s, _, hs => match s, hs with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | 4, _ => rfl
    | 5, _ => rfl
    | _ + 6, h => absurd h (le6 _)
  | 1, s, _, hs => match s, hs with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | 4, _ => rfl
    | 5, _ => rfl
    | _ + 6, h => absurd h (le6 _)
  | 2, s, _, hs => match s, hs with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | 4, _ => rfl
    | 5, _ => rfl
    | _ + 6, h => absurd h (le6 _)
  | 3, s, _, hs => match s, hs with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | 4, _ => rfl
    | 5, _ => rfl
    | _ + 6, h => absurd h (le6 _)
  | 4, s, _, hs => match s, hs with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | 4, _ => rfl
    | 5, _ => rfl
    | _ + 6, h => absurd h (le6 _)
  | 5, s, _, hs => match s, hs with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | 4, _ => rfl
    | 5, _ => rfl
    | _ + 6, h => absurd h (le6 _)
  | _ + 6, _, h, _ => absurd h (le6 _)

theorem om_add (a b : Nat) : E (om (a + b)) (om a * om b) := by
  show md 7 (tb (md 6 (a + b))) = md 7 (tb (md 6 a) * tb (md 6 b))
  rw [LibMod.md_add p6 a b, tbl _ _ (LibMod.md_lt p6 a) (LibMod.md_lt p6 b)]
  exact LibMod.md_md p7 _

/-- sum_i c_i h_i. -/
def dot : List Nat -> (Nat -> Nat) -> Nat
  | [], _ => 0
  | c0 :: c, h => c0 * h 0 + dot c (fun i => h (i + 1))

def sh (h : Nat -> Nat) (i : Nat) : Nat := h (i + 1)

theorem dot_add : forall (c : List Nat) (h g : Nat -> Nat), dot c (fun i => h i + g i) = dot c h + dot c g
  | [], _, _ => rfl
  | c0 :: c, h, g => by
    show c0 * (h 0 + g 0) + dot c (fun i => h (i + 1) + g (i + 1)) =
      (c0 * h 0 + dot c (fun i => h (i + 1))) + (c0 * g 0 + dot c (fun i => g (i + 1)))
    rw [dot_add c (fun i => h (i + 1)) (fun i => g (i + 1))]
    lib_nat

def sumL {A : Type} (f : A -> Nat) : List A -> Nat
  | [] => 0
  | a :: l => f a + sumL f l

theorem sumL_app {A : Type} (f : A -> Nat) : forall l m : List A, sumL f (l ++ m) = sumL f l + sumL f m
  | [], m => (Nat.zero_add _).symm
  | a :: l, m => by
    show f a + sumL f (l ++ m) = (f a + sumL f l) + sumL f m
    rw [sumL_app f l m, Nat.add_assoc]

theorem sumL_mul {A : Type} (x : Nat) (f : A -> Nat) : forall l : List A, sumL (fun a => x * f a) l = x * sumL f l
  | [] => (Nat.mul_zero x).symm
  | a :: l => by
    show x * f a + sumL (fun a => x * f a) l = x * (f a + sumL f l)
    rw [sumL_mul x f l, Nat.left_distrib]

theorem sumL_congr {A : Type} (f g : A -> Nat) : forall l : List A, (forall a, E (f a) (g a)) -> E (sumL f l) (sumL g l)
  | [], _ => rfl
  | a :: l, h => e_add (h a) (sumL_congr f g l h)

def m6 (k : Nat) (L : List (List Nat)) : List (List Nat) := L.map (fun c => k :: c)

/-- All 6^t characters. -/
def allC : Nat -> List (List Nat)
  | 0 => [[]]
  | t + 1 => m6 0 (allC t) ++ (m6 1 (allC t) ++ (m6 2 (allC t) ++ (m6 3 (allC t) ++ (m6 4 (allC t) ++ m6 5 (allC t)))))

theorem len_m6 (k : Nat) : forall L : List (List Nat), (m6 k L).length = L.length
  | [] => rfl
  | _ :: L => congrArg Nat.succ (len_m6 k L)

theorem len_app {A : Type} : forall l m : List A, (l ++ m).length = l.length + m.length
  | [], m => (Nat.zero_add _).symm
  | _ :: l, m => by
    show (l ++ m).length + 1 = l.length + 1 + m.length
    rw [len_app l m, Nat.add_right_comm]

theorem len_allC : forall t : Nat, (allC t).length = 6 ^ t
  | 0 => rfl
  | t + 1 => by
    show (m6 0 (allC t) ++ (m6 1 (allC t) ++ (m6 2 (allC t) ++ (m6 3 (allC t) ++ (m6 4 (allC t) ++ m6 5 (allC t)))))).length = 6 ^ (t + 1)
    rw [len_app, len_app, len_app, len_app, len_app, len_m6, len_m6, len_m6, len_m6, len_m6, len_m6, len_allC t,
      Nat.pow_succ]
    lib_nat

/-- 1 if h is 0 mod 6 on the first t coordinates, else 0. -/
def zz : Nat -> (Nat -> Nat) -> Nat
  | 0, _ => 1
  | t + 1, h => cond (Nat.beq (md 6 (h 0)) 0) (zz t (sh h)) 0

/-- sum_{k < 6} om (k r). -/
def s6 (r : Nat) : Nat := om (0 * r) + (om (1 * r) + (om (2 * r) + (om (3 * r) + (om (4 * r) + om (5 * r)))))

theorem s6r : forall r : Nat, r < 6 -> E (s6 r) (6 * cond (Nat.beq r 0) 1 0)
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | _ + 6, h => absurd h (le6 _)

theorem om_mr (k a : Nat) : om (k * a) = om (k * md 6 a) := by
  show tb (md 6 (k * a)) = tb (md 6 (k * md 6 a))
  rw [LibMod.md_mul_r p6]

theorem om_sum (a : Nat) : E (s6 a) (6 * cond (Nat.beq (md 6 a) 0) 1 0) := by
  have e : s6 a = s6 (md 6 a) := by
    show om (0 * a) + (om (1 * a) + (om (2 * a) + (om (3 * a) + (om (4 * a) + om (5 * a))))) =
      om (0 * md 6 a) + (om (1 * md 6 a) + (om (2 * md 6 a) + (om (3 * md 6 a) + (om (4 * md 6 a) + om (5 * md 6 a)))))
    rw [om_mr 0 a, om_mr 1 a, om_mr 2 a, om_mr 3 a, om_mr 4 a, om_mr 5 a]
  rw [e]
  exact s6r _ (LibMod.md_lt p6 a)

theorem sum_m6 (k : Nat) (h : Nat -> Nat) : forall L : List (List Nat),
    E (sumL (fun c => om (dot c h)) (m6 k L)) (om (k * h 0) * sumL (fun c => om (dot c (sh h))) L)
  | [] => by show E 0 (om (k * h 0) * 0); rw [Nat.mul_zero]; exact e_refl 0
  | c :: L => by
    show E (om (k * h 0 + dot c (sh h)) + sumL (fun c => om (dot c h)) (m6 k L))
      (om (k * h 0) * (om (dot c (sh h)) + sumL (fun c => om (dot c (sh h))) L))
    rw [Nat.left_distrib]
    exact e_add (om_add _ _) (sum_m6 k h L)

/-- **Orthogonality**: sum over all characters of chi c h is 6^t times [h = 0 mod 6] mod 7. -/
theorem orth : forall (t : Nat) (h : Nat -> Nat), E (sumL (fun c => om (dot c h)) (allC t)) (6 ^ t * zz t h)
  | 0, _ => by show E (om 0 + 0) (1 * 1); exact e_refl 1
  | t + 1, h => by
    have ih := orth t (sh h)
    show E (sumL (fun c => om (dot c h)) (m6 0 (allC t) ++ (m6 1 (allC t) ++ (m6 2 (allC t) ++ (m6 3 (allC t) ++
      (m6 4 (allC t) ++ m6 5 (allC t)))))))
      (6 ^ (t + 1) * cond (Nat.beq (md 6 (h 0)) 0) (zz t (sh h)) 0)
    rw [sumL_app, sumL_app, sumL_app, sumL_app, sumL_app]
    refine e_trans (e_add (sum_m6 0 h _) (e_add (sum_m6 1 h _) (e_add (sum_m6 2 h _) (e_add (sum_m6 3 h _)
      (e_add (sum_m6 4 h _) (sum_m6 5 h _)))))) ?_
    have e1 : om (0 * h 0) * sumL (fun c => om (dot c (sh h))) (allC t) +
        (om (1 * h 0) * sumL (fun c => om (dot c (sh h))) (allC t) +
        (om (2 * h 0) * sumL (fun c => om (dot c (sh h))) (allC t) +
        (om (3 * h 0) * sumL (fun c => om (dot c (sh h))) (allC t) +
        (om (4 * h 0) * sumL (fun c => om (dot c (sh h))) (allC t) +
        om (5 * h 0) * sumL (fun c => om (dot c (sh h))) (allC t))))) =
        s6 (h 0) * sumL (fun c => om (dot c (sh h))) (allC t) := by
      show _ = (om (0 * h 0) + (om (1 * h 0) + (om (2 * h 0) + (om (3 * h 0) + (om (4 * h 0) + om (5 * h 0)))))) * _
      lib_nat
    rw [e1]
    refine e_trans (e_mul (om_sum (h 0)) ih) ?_
    cases Nat.beq (md 6 (h 0)) 0 with
    | true =>
      show E (6 * 1 * (6 ^ t * zz t (sh h))) (6 ^ t * 6 * zz t (sh h))
      have e2 : 6 * 1 * (6 ^ t * zz t (sh h)) = 6 ^ t * 6 * zz t (sh h) := by lib_nat
      rw [e2]; exact e_refl _
    | false =>
      show E (6 * 0 * (6 ^ t * zz t (sh h))) (6 ^ t * 6 * 0)
      rw [Nat.mul_zero, Nat.mul_zero, Nat.zero_mul]; exact e_refl 0

end Found.Pnp2557

#print axioms Found.Pnp2557.p7
#print axioms Found.Pnp2557.p6
#print axioms Found.Pnp2557.e_refl
#print axioms Found.Pnp2557.e_symm
#print axioms Found.Pnp2557.e_trans
#print axioms Found.Pnp2557.e_add
#print axioms Found.Pnp2557.e_mul
#print axioms Found.Pnp2557.e_md
#print axioms Found.Pnp2557.le6
#print axioms Found.Pnp2557.tbl
#print axioms Found.Pnp2557.om_add
#print axioms Found.Pnp2557.dot_add
#print axioms Found.Pnp2557.sumL_app
#print axioms Found.Pnp2557.sumL_mul
#print axioms Found.Pnp2557.sumL_congr
#print axioms Found.Pnp2557.len_m6
#print axioms Found.Pnp2557.len_app
#print axioms Found.Pnp2557.len_allC
#print axioms Found.Pnp2557.s6r
#print axioms Found.Pnp2557.om_mr
#print axioms Found.Pnp2557.om_sum
#print axioms Found.Pnp2557.sum_m6
#print axioms Found.Pnp2557.orth
