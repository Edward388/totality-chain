/-
  T330 piece 2467. found/Pnp2467 -- W37 tool (b), step 2: products of character sums over F_3.
  Walls avoided: as Pnp2466 (B6/W38, W39, W8). The pointwise product of the characters of S and T is the character of
  S xor T (tmul_chi), so the product of a sum of r characters and a sum of r' characters is a sum of r r' characters
  (sum_prod, len_prod). With Pnp2466.nz_sum this bounds the Walsh support of the square of a sum of r characters by r^2.
    * tmul, xorS, z lemmas, tmul_sc, tmul_chi, tmul_zero, tmul_zero_r, tmul_add, tmul_add_r, tadd_assoc, mulP, prodL,
      sum_app, sum_mulP, sum_prod, len_app, len_mulP, len_prod, sq_bound.
  CIC dependence: none.
-/
import found.Pnp2466
import lib.Semi
namespace Found.Pnp2467
set_option autoImplicit false
open Found.Pnp2466
open Found.Pnp2466.Z3

/-- Pointwise product of tables. -/
def tmul : (n : Nat) -> Tab n -> Tab n -> Tab n
  | 0, a, b => zmul a b
  | n + 1, (a, b), (c, d) => (tmul n a c, tmul n b d)

def xorS (S T : Nat -> Bool) (i : Nat) : Bool := xor (S i) (T i)

theorem z_scm : forall c d a b : Z3, zmul (zmul c a) (zmul d b) = zmul (zmul c d) (zmul a b) := by
  intro c d a b; cases c <;> cases d <;> cases a <;> cases b <;> rfl

theorem z_dist : forall a b c : Z3, zmul (zadd a b) c = zadd (zmul a c) (zmul b c) := by
  intro a b c; cases a <;> cases b <;> cases c <;> rfl

theorem z_dist_r : forall a b c : Z3, zmul c (zadd a b) = zadd (zmul c a) (zmul c b) := by
  intro a b c; cases a <;> cases b <;> cases c <;> rfl

theorem z_assoc : forall a b c : Z3, zadd (zadd a b) c = zadd a (zadd b c) := by
  intro a b c; cases a <;> cases b <;> cases c <;> rfl

theorem z_a1 : forall a : Z3, zmul a1 a = a := by intro a; cases a <;> rfl

theorem z_22 : forall a : Z3, zmul a2 (zmul a2 a) = a := by intro a; cases a <;> rfl

theorem tsc_one : forall (n : Nat) (t : Tab n), tsc a1 n t = t
  | 0, a => z_a1 a
  | n + 1, (a, b) => by show (tsc a1 n a, tsc a1 n b) = (a, b); rw [tsc_one n a, tsc_one n b]

theorem tsc_22 : forall (n : Nat) (t : Tab n), tsc a2 n (tsc a2 n t) = t
  | 0, a => z_22 a
  | n + 1, (a, b) => by show (tsc a2 n (tsc a2 n a), tsc a2 n (tsc a2 n b)) = (a, b); rw [tsc_22 n a, tsc_22 n b]

theorem tmul_sc (c d : Z3) : forall (n : Nat) (t u : Tab n),
    tmul n (tsc c n t) (tsc d n u) = tsc (zmul c d) n (tmul n t u)
  | 0, a, b => z_scm c d a b
  | n + 1, (a, b), (e, f) => by
    show (tmul n (tsc c n a) (tsc d n e), tmul n (tsc c n b) (tsc d n f)) =
      (tsc (zmul c d) n (tmul n a e), tsc (zmul c d) n (tmul n b f))
    rw [tmul_sc c d n a e, tmul_sc c d n b f]

theorem tmul_sc1 (n : Nat) (t u : Tab n) : tmul n (tsc a2 n t) u = tsc a2 n (tmul n t u) := by
  have e := tmul_sc a2 a1 n t u
  rw [tsc_one] at e
  exact e

theorem tmul_sc2 (n : Nat) (t u : Tab n) : tmul n t (tsc a2 n u) = tsc a2 n (tmul n t u) := by
  have e := tmul_sc a1 a2 n t u
  rw [tsc_one] at e
  exact e

/-- **Product of characters**: chi_S chi_T = chi_(S xor T). -/
theorem tmul_chi : forall (n : Nat) (S T : Nat -> Bool), tmul n (chiT n S) (chiT n T) = chiT n (xorS S T)
  | 0, _, _ => rfl
  | n + 1, S, T => by
    have ih := tmul_chi n (sh S) (sh T)
    show (tmul n (chiT n (sh S)) (chiT n (sh T)),
        tmul n (cond (S 0) (tsc a2 n (chiT n (sh S))) (chiT n (sh S))) (cond (T 0) (tsc a2 n (chiT n (sh T))) (chiT n (sh T)))) =
      (chiT n (xorS (sh S) (sh T)), cond (xor (S 0) (T 0)) (tsc a2 n (chiT n (xorS (sh S) (sh T)))) (chiT n (xorS (sh S) (sh T))))
    rw [ih]
    cases S 0 <;> cases T 0
    · show (chiT n (xorS (sh S) (sh T)), tmul n (chiT n (sh S)) (chiT n (sh T))) = _
      rw [ih]; rfl
    · show (chiT n (xorS (sh S) (sh T)), tmul n (chiT n (sh S)) (tsc a2 n (chiT n (sh T)))) = _
      rw [tmul_sc2, ih]; rfl
    · show (chiT n (xorS (sh S) (sh T)), tmul n (tsc a2 n (chiT n (sh S))) (chiT n (sh T))) = _
      rw [tmul_sc1, ih]; rfl
    · show (chiT n (xorS (sh S) (sh T)), tmul n (tsc a2 n (chiT n (sh S))) (tsc a2 n (chiT n (sh T)))) = _
      rw [tmul_sc1, tmul_sc2, tsc_22, ih]; rfl

theorem tmul_zero : forall (n : Nat) (t : Tab n), tmul n (zero n) t = zero n
  | 0, _ => rfl
  | n + 1, (a, b) => by show (tmul n (zero n) a, tmul n (zero n) b) = (zero n, zero n); rw [tmul_zero n a, tmul_zero n b]

theorem tmul_zero_r : forall (n : Nat) (t : Tab n), tmul n t (zero n) = zero n
  | 0, a => by cases a <;> rfl
  | n + 1, (a, b) => by show (tmul n a (zero n), tmul n b (zero n)) = (zero n, zero n); rw [tmul_zero_r n a, tmul_zero_r n b]

theorem tmul_add : forall (n : Nat) (t u v : Tab n), tmul n (tadd n t u) v = tadd n (tmul n t v) (tmul n u v)
  | 0, a, b, c => z_dist a b c
  | n + 1, (a, a'), (b, b'), (c, c') => by
    show (tmul n (tadd n a b) c, tmul n (tadd n a' b') c') = (tadd n (tmul n a c) (tmul n b c), tadd n (tmul n a' c') (tmul n b' c'))
    rw [tmul_add n a b c, tmul_add n a' b' c']

theorem tmul_add_r : forall (n : Nat) (t u v : Tab n), tmul n v (tadd n t u) = tadd n (tmul n v t) (tmul n v u)
  | 0, a, b, c => z_dist_r a b c
  | n + 1, (a, a'), (b, b'), (c, c') => by
    show (tmul n c (tadd n a b), tmul n c' (tadd n a' b')) = (tadd n (tmul n c a) (tmul n c b), tadd n (tmul n c' a') (tmul n c' b'))
    rw [tmul_add_r n a b c, tmul_add_r n a' b' c']

theorem tadd_assoc : forall (n : Nat) (a b c : Tab n), tadd n (tadd n a b) c = tadd n a (tadd n b c)
  | 0, a, b, c => z_assoc a b c
  | n + 1, (a, a'), (b, b'), (c, c') => by
    show (tadd n (tadd n a b) c, tadd n (tadd n a' b') c') = (tadd n a (tadd n b c), tadd n a' (tadd n b' c'))
    rw [tadd_assoc n a b c, tadd_assoc n a' b' c']

/-- Products of one term with a list. -/
def mulP (p : Prod Z3 (Nat -> Bool)) : List (Prod Z3 (Nat -> Bool)) -> List (Prod Z3 (Nat -> Bool))
  | [] => []
  | q :: M => (zmul p.1 q.1, xorS p.2 q.2) :: mulP p M

/-- All products of two lists. -/
def prodL : List (Prod Z3 (Nat -> Bool)) -> List (Prod Z3 (Nat -> Bool)) -> List (Prod Z3 (Nat -> Bool))
  | [], _ => []
  | p :: L, M => mulP p M ++ prodL L M

theorem sum_app (n : Nat) : forall A B : List (Prod Z3 (Nat -> Bool)), sumChi n (A ++ B) = tadd n (sumChi n A) (sumChi n B)
  | [], B => (zero_add' n (sumChi n B)).symm
  | p :: A, B => by
    show tadd n (tsc p.1 n (chiT n p.2)) (sumChi n (A ++ B)) = tadd n (tadd n (tsc p.1 n (chiT n p.2)) (sumChi n A)) (sumChi n B)
    rw [sum_app n A B, tadd_assoc]

theorem sum_mulP (n : Nat) (p : Prod Z3 (Nat -> Bool)) : forall M : List (Prod Z3 (Nat -> Bool)),
    sumChi n (mulP p M) = tmul n (tsc p.1 n (chiT n p.2)) (sumChi n M)
  | [] => (tmul_zero_r n _).symm
  | q :: M => by
    show tadd n (tsc (zmul p.1 q.1) n (chiT n (xorS p.2 q.2))) (sumChi n (mulP p M)) =
      tmul n (tsc p.1 n (chiT n p.2)) (tadd n (tsc q.1 n (chiT n q.2)) (sumChi n M))
    rw [sum_mulP n p M, tmul_add_r, tmul_sc, tmul_chi]

/-- **Products of character sums are character sums.** -/
theorem sum_prod (n : Nat) : forall L M : List (Prod Z3 (Nat -> Bool)),
    sumChi n (prodL L M) = tmul n (sumChi n L) (sumChi n M)
  | [], M => (tmul_zero n _).symm
  | p :: L, M => by
    show sumChi n (mulP p M ++ prodL L M) = tmul n (tadd n (tsc p.1 n (chiT n p.2)) (sumChi n L)) (sumChi n M)
    rw [sum_app, sum_mulP, sum_prod n L M, tmul_add]

theorem len_app {X : Type} : forall A B : List X, (A ++ B).length = A.length + B.length
  | [], B => (Nat.zero_add _).symm
  | _ :: A, B => by
    show (A ++ B).length + 1 = A.length + 1 + B.length
    rw [len_app A B]; generalize A.length = a; generalize B.length = b; lib_nat

theorem len_mulP (p : Prod Z3 (Nat -> Bool)) : forall M : List (Prod Z3 (Nat -> Bool)), (mulP p M).length = M.length
  | [] => rfl
  | _ :: M => congrArg Nat.succ (len_mulP p M)

theorem len_prod : forall L M : List (Prod Z3 (Nat -> Bool)), (prodL L M).length = L.length * M.length
  | [], M => (Nat.zero_mul _).symm
  | p :: L, M => by
    show (mulP p M ++ prodL L M).length = (L.length + 1) * M.length
    rw [len_app, len_mulP, len_prod L M]
    generalize L.length = a; generalize M.length = b; lib_nat

/-- **The square of a sum of r characters has Walsh support at most r^2.** -/
theorem sq_bound (n : Nat) (L : List (Prod Z3 (Nat -> Bool))) :
    nz n (W n (tmul n (sumChi n L) (sumChi n L))) <= L.length * L.length := by
  rw [← sum_prod, ← len_prod]
  exact nz_sum n (prodL L L)

end Found.Pnp2467

#print axioms Found.Pnp2467.z_scm
#print axioms Found.Pnp2467.z_dist
#print axioms Found.Pnp2467.z_dist_r
#print axioms Found.Pnp2467.z_assoc
#print axioms Found.Pnp2467.z_a1
#print axioms Found.Pnp2467.z_22
#print axioms Found.Pnp2467.tsc_one
#print axioms Found.Pnp2467.tsc_22
#print axioms Found.Pnp2467.tmul_sc
#print axioms Found.Pnp2467.tmul_sc1
#print axioms Found.Pnp2467.tmul_sc2
#print axioms Found.Pnp2467.tmul_chi
#print axioms Found.Pnp2467.tmul_zero
#print axioms Found.Pnp2467.tmul_zero_r
#print axioms Found.Pnp2467.tmul_add
#print axioms Found.Pnp2467.tmul_add_r
#print axioms Found.Pnp2467.tadd_assoc
#print axioms Found.Pnp2467.sum_app
#print axioms Found.Pnp2467.sum_mulP
#print axioms Found.Pnp2467.sum_prod
#print axioms Found.Pnp2467.len_app
#print axioms Found.Pnp2467.len_mulP
#print axioms Found.Pnp2467.len_prod
#print axioms Found.Pnp2467.sq_bound
