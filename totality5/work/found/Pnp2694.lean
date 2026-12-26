/-
  T330 piece 2694. found/Pnp2694 -- H67 path (i), piece K6f-2: reading the truth table at a computed point.
  The gap-MCSP circuit gets the table T (2^n bits, in the order of LibAccRestrict.allBits, as in Pnp2512.tabN)
  as its inputs and must read T at points that it computes. idx y is the position of the point y in that order
  (first bit most significant), and the table of f has f y at position idx y (rdW_tab). The multiplexer mxI k base ys
  is one formula over the inputs base, ..., base + 2^k - 1 and the k bit formulas ys: it takes the value of the
  input at base + idx (values of ys) (ev_mxI), with fewer than 3 * 2^k gates when the bit formulas are variables
  (gates_mxI). So one lookup costs O(N) gates for a table of N = 2^n bits.
    * idx, two_mul', idx_lt, mapL_app, mapL_comp, len_mapL, rdW_tab, mxI, or_false', len_map', ev_mxI, gates_mxI.
  CIC dependence: none.
-/
import found.Pnp2693
import found.Pnp2512
namespace Found.Pnp2694
set_option autoImplicit false
open Found.Pnp314 (FmV evV gatesV)
open Found.Pnp679 (rdW)
open Found.Pnp2512 (mapL)

/-- The position of a point in the table order (first bit most significant). -/
def idx : List Bool -> Nat
  | [] => 0
  | b :: y => cond b (2 ^ y.length) 0 + idx y

theorem two_mul' (x : Nat) : x * 2 = x + x := by
  show x * 1 + x = x + x
  rw [Nat.mul_one]

theorem idx_lt : forall y : List Bool, idx y < 2 ^ y.length
  | [] => Nat.zero_lt_one
  | b :: y => by
    show cond b (2 ^ y.length) 0 + idx y < 2 ^ y.length * 2
    rw [two_mul']
    cases b with
    | false =>
      show 0 + idx y < 2 ^ y.length + 2 ^ y.length
      rw [Nat.zero_add]
      exact Nat.lt_of_lt_of_le (idx_lt y) (Nat.le_add_left _ _)
    | true => exact Nat.add_lt_add_left (idx_lt y) _

theorem mapL_app {A B : Type} (f : A -> B) : forall l m : List A, mapL f (l ++ m) = mapL f l ++ mapL f m
  | [], _ => rfl
  | a :: l, m => congrArg (f a :: ·) (mapL_app f l m)

theorem mapL_comp {A B C : Type} (f : B -> C) (g : A -> B) : forall l : List A,
    mapL f (LibAccFqRounds.mapL g l) = mapL (fun a => f (g a)) l
  | [] => rfl
  | a :: l => congrArg (f (g a) :: ·) (mapL_comp f g l)

theorem len_mapL {A B : Type} (f : A -> B) : forall l : List A, (mapL f l).length = l.length
  | [] => rfl
  | _ :: l => congrArg (· + 1) (len_mapL f l)

/-- **The table of f has f y at position idx y.** -/
theorem rdW_tab : forall (n : Nat) (f : List Bool -> Bool) (y : List Bool), y.length = n ->
    rdW (mapL f (LibAccRestrict.allBits n)) (idx y) = f y
  | 0, f, [], _ => rfl
  | 0, _, _ :: _, h => Nat.noConfusion h
  | _ + 1, _, [], h => Nat.noConfusion h
  | n + 1, f, b :: y, h => by
    have hy : y.length = n := Nat.succ.inj h
    have e : mapL f (LibAccRestrict.allBits (n + 1)) =
        mapL (fun a => f (false :: a)) (LibAccRestrict.allBits n) ++ mapL (fun a => f (true :: a)) (LibAccRestrict.allBits n) := by
      show mapL f (LibAccFqRounds.mapL _ (LibAccRestrict.allBits n) ++ LibAccFqRounds.mapL _ (LibAccRestrict.allBits n)) = _
      rw [mapL_app, mapL_comp, mapL_comp]
    have hl : (mapL (fun a => f (false :: a)) (LibAccRestrict.allBits n)).length = 2 ^ n := by
      rw [len_mapL, LibAccRestrict.len_allBits]
    rw [e]
    cases b with
    | false =>
      show rdW _ (0 + idx y) = f (false :: y)
      rw [Nat.zero_add, Found.Pnp679.nthW_app _ _ _ (by rw [hl, <- hy]; exact idx_lt y)]
      exact rdW_tab n (fun a => f (false :: a)) y hy
    | true =>
      show rdW _ (2 ^ y.length + idx y) = f (true :: y)
      rw [Nat.add_comm, hy, <- hl, Found.Pnp2693.rdW_shift]
      exact rdW_tab n (fun a => f (true :: a)) y hy

/-- The multiplexer: the input at base + (position given by the bit formulas ys). -/
def mxI : Nat -> Nat -> List (FmV (Sum Nat Nat)) -> FmV (Sum Nat Nat)
  | 0, base, _ => .var (.inl base)
  | _ + 1, _, [] => .cst false
  | k + 1, base, yb :: ys => .or (.and (.neg yb) (mxI k base ys)) (.and yb (mxI k (base + 2 ^ k) ys))

theorem or_false' (b : Bool) : (b || false) = b := by cases b <;> rfl

theorem len_map' {A B : Type} (g : A -> B) : forall l : List A, (l.map g).length = l.length
  | [] => rfl
  | _ :: l => congrArg (· + 1) (len_map' g l)

/-- **The multiplexer reads the input at the computed position.** -/
theorem ev_mxI (a : Sum Nat Nat -> Bool) : forall (k base : Nat) (ys : List (FmV (Sum Nat Nat))), ys.length = k ->
    evV a (mxI k base ys) = a (.inl (base + idx (ys.map (evV a))))
  | 0, base, [], _ => rfl
  | 0, _, _ :: _, h => Nat.noConfusion h
  | _ + 1, _, [], h => Nat.noConfusion h
  | k + 1, base, yb :: ys, h => by
    have hy : ys.length = k := Nat.succ.inj h
    have hm : (ys.map (evV a)).length = k := (len_map' (evV a) ys).trans hy
    show ((!(evV a yb) && evV a (mxI k base ys)) || (evV a yb && evV a (mxI k (base + 2 ^ k) ys))) =
      a (.inl (base + (cond (evV a yb) (2 ^ (ys.map (evV a)).length) 0 + idx (ys.map (evV a)))))
    rw [ev_mxI a k base ys hy, ev_mxI a k (base + 2 ^ k) ys hy, hm]
    cases evV a yb with
    | false =>
      show (a (.inl (base + idx (ys.map (evV a)))) || false) = a (.inl (base + (0 + idx (ys.map (evV a)))))
      rw [or_false', Nat.zero_add]
    | true =>
      show a (.inl (base + 2 ^ k + idx (ys.map (evV a)))) = a (.inl (base + (2 ^ k + idx (ys.map (evV a)))))
      rw [Nat.add_assoc]

/-- **The multiplexer has fewer than 3 * 2^k gates.** -/
theorem gates_mxI : forall (k base : Nat) (ys : List (FmV (Sum Nat Nat))), ys.length = k ->
    (forall y, List.Mem y ys -> gatesV y = 0) -> gatesV (mxI k base ys) + 3 ≤ 3 * 2 ^ k
  | 0, _, _, _, _ => Nat.le_refl 3
  | _ + 1, _, [], h, _ => Nat.noConfusion h
  | k + 1, base, yb :: ys, h, hg => by
    have hy : ys.length = k := Nat.succ.inj h
    have hg' : forall y, List.Mem y ys -> gatesV y = 0 := fun y hm => hg y (.tail _ hm)
    have h0 : gatesV yb = 0 := hg yb (.head _)
    have hL := gates_mxI k base ys hy hg'
    have hR := gates_mxI k (base + 2 ^ k) ys hy hg'
    show gatesV yb + gatesV (mxI k base ys) + 1 + (gatesV yb + gatesV (mxI k (base + 2 ^ k) ys) + 1) + 1 + 3 ≤ 3 * (2 ^ k * 2)
    rw [h0]
    generalize gatesV (mxI k base ys) = gl at hL
    generalize gatesV (mxI k (base + 2 ^ k) ys) = gr at hR
    generalize 2 ^ k = q at hL hR
    have e1 : 0 + gl + 1 + (0 + gr + 1) + 1 + 3 = (gl + 3) + (gr + 3) := by lib_nat
    have e2 : 3 * (q * 2) = 3 * q + 3 * q := by lib_nat
    rw [e1, e2]
    exact Nat.add_le_add hL hR

end Found.Pnp2694

#print axioms Found.Pnp2694.two_mul'
#print axioms Found.Pnp2694.idx_lt
#print axioms Found.Pnp2694.mapL_app
#print axioms Found.Pnp2694.mapL_comp
#print axioms Found.Pnp2694.len_mapL
#print axioms Found.Pnp2694.rdW_tab
#print axioms Found.Pnp2694.or_false'
#print axioms Found.Pnp2694.len_map'
#print axioms Found.Pnp2694.ev_mxI
#print axioms Found.Pnp2694.gates_mxI
