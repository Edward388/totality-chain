/-
  T330 piece 2584. found/Pnp2584 -- W53 attack (f), step f2b: MOD_2 of period-6 gates computing AND, over F_4.
  Terms now carry alpha as well: d prod_j (alpha_j + beta_j x_j). A period-6 gate (a, F) is a sum of
  3 + 3n such terms (gd6): the three interpolation terms of G0 (Pnp2578), and for each of the three terms of
  G0 + G1 and each j < n the term c_j x_j times it, with x_j absorbed into the j-th factor (Pnp2583.absorb).
  If c xor (XOR of the gates) is AND_n, then for every z, prod_j z_j is the sum over all terms of
  d prod_j (alpha_j + beta_j z_j) (ext_id6).
    * Ds2, tval2, sumD2, sumZ2, sum_app, pd, m3, m3b, pd_sum, ip_add, d3, h3, fF, gF, gd6, tval_ip, add3z, dist3,
      gate6_id, descs6, allD6, xorG6_id, circ6_id, ext_zero, ext_sumD2, ext_id6, len_app, len_pd, len_gd6,
      len_descs6, len_allD6.
  CIC dependence: none.
-/
import found.Pnp2583
namespace Found.Pnp2584
set_option autoImplicit false
open Found.Pnp2576 (F4 add mul one zero bit prodF prod_congr wp)
open Found.Pnp2577 (ext fac mixF ext_add ext_mul ext_prod ext_congr blt_lt)
open Found.Pnp2578 (lsum ip interp wp_lsum c0 c1 c2)
open Found.Pnp2579 (Gate gval xorG b1 dbl prod_one lsum_dbl bit_xor and_id)
open Found.Pnp2583 (par psum par_lsum bit_per6 swapF swapB absorb g0_per g1_per)

abbrev Ds2 := F4 × (Nat -> F4) × (Nat -> F4)

def tval2 (n : Nat) (d : Ds2) (x : Nat -> Bool) : F4 := mul d.1 (prodF (fac d.2.1 d.2.2 x) n)

def sumD2 (n : Nat) : List Ds2 -> (Nat -> Bool) -> F4
  | [], _ => zero
  | d :: ds, x => add (tval2 n d x) (sumD2 n ds x)

def sumZ2 (n : Nat) : List Ds2 -> (Nat -> F4) -> F4
  | [], _ => zero
  | d :: ds, z => add (mul d.1 (prodF (fun j => add (d.2.1 j) (mul (d.2.2 j) (z j))) n)) (sumZ2 n ds z)

theorem sum_app (n : Nat) (x : Nat -> Bool) : forall l1 l2 : List Ds2, sumD2 n (l1 ++ l2) x = add (sumD2 n l1 x) (sumD2 n l2 x)
  | [], l2 => (Found.Pnp2576.zero_add _).symm
  | d :: l1, l2 => by
    show add (tval2 n d x) (sumD2 n (l1 ++ l2) x) = add (add (tval2 n d x) (sumD2 n l1 x)) (sumD2 n l2 x)
    rw [sum_app n x l1 l2, Found.Pnp2576.add_assoc]

/-- The terms c_j x_j h over j < k, with x_j absorbed. -/
def pd (a : Nat -> Nat) (h : F4 × (Nat -> F4)) : Nat -> List Ds2
  | 0 => []
  | k + 1 => (mul (bit (par (a k))) h.1, swapF (fun _ => one) k, swapB h.2 k) :: pd a h k

theorem m3 (c d P : F4) : mul (mul c d) P = mul c (mul d P) := Found.Pnp2576.mul_assoc c d P
theorem m3b (b c d P : F4) : mul (mul b c) (mul d P) = mul (mul b d) (mul c P) := by
  cases b with | mk b1 b2 => cases c with | mk c1 c2 => cases d with | mk d1 d2 => cases P with | mk p1 p2 =>
  cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> cases d1 <;> cases d2 <;> cases p1 <;> cases p2 <;> rfl

theorem pd_sum (a : Nat -> Nat) (h : F4 × (Nat -> F4)) (x : Nat -> Bool) (n : Nat) : forall k : Nat, k ≤ n ->
    mul (psum a x k) (mul h.1 (prodF (fac (fun _ => one) h.2 x) n)) = sumD2 n (pd a h k) x
  | 0, _ => Found.Pnp2576.zero_mul _
  | k + 1, hk => by
    show mul (add (psum a x k) (mul (bit (par (a k))) (bit (x k)))) (mul h.1 (prodF (fac (fun _ => one) h.2 x) n)) =
      add (mul (mul (bit (par (a k))) h.1) (prodF (fac (swapF (fun _ => one) k) (swapB h.2 k) x) n)) (sumD2 n (pd a h k) x)
    rw [Found.Pnp2576.distR, pd_sum a h x n k (Nat.le_of_succ_le hk), Found.Pnp2576.add_comm, m3b,
      absorb h.2 x n k hk]

theorem ip_add (f0 f1 f2 g0 g1 g2 : Bool) (v : Nat) : add (ip f0 f1 f2 v) (ip g0 g1 g2 v) =
    add (add (c0 f0 f1 f2) (c0 g0 g1 g2)) (add (mul (add (c1 f0 f1 f2) (c1 g0 g1 g2)) (wp v))
      (mul (add (c2 f0 f1 f2) (c2 g0 g1 g2)) (wp (v + v)))) := by
  show add (add _ (add (mul _ (wp v)) (mul _ (wp (v + v))))) (add _ (add (mul _ (wp v)) (mul _ (wp (v + v))))) = _
  generalize wp v = A
  generalize wp (v + v) = B
  generalize c0 f0 f1 f2 = p0
  generalize c1 f0 f1 f2 = p1
  generalize c2 f0 f1 f2 = p2
  generalize c0 g0 g1 g2 = q0
  generalize c1 g0 g1 g2 = q1
  generalize c2 g0 g1 g2 = q2
  rw [Found.Pnp2576.distR, Found.Pnp2576.distR]
  generalize mul p1 A = u1
  generalize mul q1 A = v1
  generalize mul p2 B = u2
  generalize mul q2 B = v2
  rw [Found.Pnp2577.add4, Found.Pnp2577.add4 u1 u2 v1 v2]

/-- the three interpolation terms with coefficients e0, e1, e2. -/
def d3 (a : Nat -> Nat) (e0 e1 e2 : F4) : List Ds2 :=
  [(e0, fun _ => one, fun _ => zero), (e1, fun _ => one, b1 a), (e2, fun _ => one, b1 (dbl a))]

def h3 (a : Nat -> Nat) (e0 e1 e2 : F4) : List (F4 × (Nat -> F4)) := [(e0, fun _ => zero), (e1, b1 a), (e2, b1 (dbl a))]

def fF (F : Nat -> Bool) (i : Nat) : Bool := F (4 * i)
def gF (F : Nat -> Bool) (i : Nat) : Bool := F (4 * i + 3)

def gd6 (n : Nat) (g : Gate) : List Ds2 :=
  d3 g.1 (c0 (fF g.2 0) (fF g.2 1) (fF g.2 2)) (c1 (fF g.2 0) (fF g.2 1) (fF g.2 2)) (c2 (fF g.2 0) (fF g.2 1) (fF g.2 2)) ++
  (pd g.1 (add (c0 (fF g.2 0) (fF g.2 1) (fF g.2 2)) (c0 (gF g.2 0) (gF g.2 1) (gF g.2 2)), fun _ => zero) n ++
   (pd g.1 (add (c1 (fF g.2 0) (fF g.2 1) (fF g.2 2)) (c1 (gF g.2 0) (gF g.2 1) (gF g.2 2)), b1 g.1) n ++
    pd g.1 (add (c2 (fF g.2 0) (fF g.2 1) (fF g.2 2)) (c2 (gF g.2 0) (gF g.2 1) (gF g.2 2)), b1 (dbl g.1)) n))

theorem tval_ip (n : Nat) (a : Nat -> Nat) (x : Nat -> Bool) (e0 e1 e2 : F4) :
    add (mul e0 (prodF (fac (fun _ => one) (fun _ => zero) x) n)) (add (mul e1 (prodF (fac (fun _ => one) (b1 a) x) n))
      (mul e2 (prodF (fac (fun _ => one) (b1 (dbl a)) x) n))) =
    add e0 (add (mul e1 (wp (lsum a x n))) (mul e2 (wp (lsum a x n + lsum a x n)))) := by
  have p1 : prodF (fac (fun _ => one) (b1 a) x) n = wp (lsum a x n) := (wp_lsum a x n).symm
  have p2 : prodF (fac (fun _ => one) (b1 (dbl a)) x) n = wp (lsum a x n + lsum a x n) := by
    rw [<- lsum_dbl]; exact (wp_lsum (dbl a) x n).symm
  rw [prod_one, Found.Pnp2576.mul_one, p1, p2]

theorem add3z (A B C : F4) : add A (add B (add C zero)) = add A (add B C) := by rw [Found.Pnp2576.add_zero]

theorem dist3 (ps e0 e1 e2 P0 P1 P2 W1 W2 : F4) (h0 : P0 = one) (h1 : P1 = W1) (h2 : P2 = W2) :
    add (mul ps (mul e0 P0)) (add (mul ps (mul e1 P1)) (mul ps (mul e2 P2))) = mul ps (add e0 (add (mul e1 W1) (mul e2 W2))) := by
  rw [h0, h1, h2, Found.Pnp2576.mul_one, Found.Pnp2576.distL, Found.Pnp2576.distL]

theorem gate6_id (n : Nat) (g : Gate) (hp : forall v, g.2 (v + 6) = g.2 v) (x : Nat -> Bool) :
    bit (gval n g x) = sumD2 n (gd6 n g) x := by
  have hf : forall v, fF g.2 (v + 3) = fF g.2 v := g0_per g.2 hp
  have hg : forall v, gF g.2 (v + 3) = gF g.2 v := g1_per g.2 hp
  show bit (g.2 (lsum g.1 x n)) = _
  rw [bit_per6 g.2 hp, par_lsum]
  have e0 : bit (g.2 (4 * lsum g.1 x n)) = ip (fF g.2 0) (fF g.2 1) (fF g.2 2) (lsum g.1 x n) := interp (fF g.2) hf _
  have e1 : bit (g.2 (4 * lsum g.1 x n + 3)) = ip (gF g.2 0) (gF g.2 1) (gF g.2 2) (lsum g.1 x n) := interp (gF g.2) hg _
  rw [e0, e1, ip_add]
  unfold gd6
  rw [sum_app, sum_app, sum_app]
  rw [<- pd_sum g.1 _ x n n (Nat.le_refl n), <- pd_sum g.1 _ x n n (Nat.le_refl n), <- pd_sum g.1 _ x n n (Nat.le_refl n)]
  show add (ip _ _ _ (lsum g.1 x n)) (mul (psum g.1 x n) _) =
    add (add (tval2 n _ x) (add (tval2 n _ x) (add (tval2 n _ x) zero))) _
  rw [add3z]
  show add (ip _ _ _ (lsum g.1 x n)) _ = add (add (mul _ (prodF (fac (fun _ => one) (fun _ => zero) x) n))
    (add (mul _ (prodF (fac (fun _ => one) (b1 g.1) x) n)) (mul _ (prodF (fac (fun _ => one) (b1 (dbl g.1)) x) n)))) _
  rw [tval_ip n g.1 x]
  have p1 : prodF (fac (fun _ => one) (b1 g.1) x) n = wp (lsum g.1 x n) := (wp_lsum g.1 x n).symm
  have p2 : prodF (fac (fun _ => one) (b1 (dbl g.1)) x) n = wp (lsum g.1 x n + lsum g.1 x n) := by
    rw [<- lsum_dbl]; exact (wp_lsum (dbl g.1) x n).symm
  exact congrArg (add _) (dist3 _ _ _ _ _ _ _ _ _ (prod_one x n) p1 p2).symm

def descs6 (n : Nat) : List Gate -> List Ds2
  | [] => []
  | g :: gs => gd6 n g ++ descs6 n gs

def allD6 (n : Nat) (c : Bool) (gs : List Gate) : List Ds2 := (bit c, fun _ => one, fun _ => zero) :: descs6 n gs

theorem xorG6_id (n : Nat) (x : Nat -> Bool) : forall gs : List Gate, (forall g, List.Mem g gs -> forall v, g.2 (v + 6) = g.2 v) ->
    bit (xorG n gs x) = sumD2 n (descs6 n gs) x
  | [], _ => rfl
  | g :: gs, hp => by
    show bit (xor (gval n g x) (xorG n gs x)) = sumD2 n (gd6 n g ++ descs6 n gs) x
    rw [bit_xor, gate6_id n g (hp g (List.Mem.head _)) x, xorG6_id n x gs (fun g' h' => hp g' (List.Mem.tail _ h')), sum_app]

theorem circ6_id (n : Nat) (c : Bool) (gs : List Gate) (hp : forall g, List.Mem g gs -> forall v, g.2 (v + 6) = g.2 v)
    (x : Nat -> Bool) : bit (xor c (xorG n gs x)) = sumD2 n (allD6 n c gs) x := by
  show bit (xor c (xorG n gs x)) = add (mul (bit c) (prodF (fac (fun _ => one) (fun _ => zero) x) n)) (sumD2 n (descs6 n gs) x)
  rw [bit_xor, xorG6_id n x gs hp, prod_one, Found.Pnp2576.mul_one]

theorem ext_zero (z : Nat -> F4) : forall (k : Nat) (y : Nat -> Bool), ext (fun _ => zero) z k y = zero
  | 0, _ => rfl
  | k + 1, y => by
    show add (mul (add one (z k)) (ext (fun _ => zero) z k _)) (mul (z k) (ext (fun _ => zero) z k _)) = zero
    rw [ext_zero z k, ext_zero z k, Found.Pnp2576.mul_zero, Found.Pnp2576.mul_zero]; rfl

theorem ext_sumD2 (n : Nat) (z : Nat -> F4) (x : Nat -> Bool) : forall ds : List Ds2, ext (sumD2 n ds) z n x = sumZ2 n ds z
  | [] => ext_zero z n x
  | d :: ds => by
    rw [ext_congr (sumD2 n (d :: ds)) (fun y => add (mul d.1 (prodF (fac d.2.1 d.2.2 y) n)) (sumD2 n ds y)) z
      (fun _ => rfl) n x, ext_add, ext_mul, ext_prod d.2.1 d.2.2 z n n (Nat.le_refl n) x, ext_sumD2 n z x ds]
    show add (mul d.1 _) _ = add (mul d.1 _) _
    rw [prod_congr (mixF d.2.1 d.2.2 z n x) (fun j => add (d.2.1 j) (mul (d.2.2 j) (z j))) n (fun j hj => by
      show cond (Nat.blt j n) _ _ = _
      rw [blt_lt j n hj]; rfl)]

/-- **A MOD_2 of period-6 gates computing AND gives a sparse F_4 identity.** -/
theorem ext_id6 (n : Nat) (c : Bool) (gs : List Gate) (hp : forall g, List.Mem g gs -> forall v, g.2 (v + 6) = g.2 v)
    (hC : forall x, xor c (xorG n gs x) = LibAccDagAnd.andB x n) (z : Nat -> F4) :
    prodF z n = sumZ2 n (allD6 n c gs) z := by
  have h1 := ext_congr (fun y => prodF (fac (fun _ => zero) (fun _ => one) y) n) (sumD2 n (allD6 n c gs)) z (fun y => by
    rw [<- and_id y n, <- hC y, circ6_id n c gs hp y]) n (fun _ => false)
  rw [ext_prod (fun _ => zero) (fun _ => one) z n n (Nat.le_refl n), ext_sumD2] at h1
  rw [<- h1]
  exact prod_congr z _ n (fun j hj => by
    show z j = cond (Nat.blt j n) (add zero (mul one (z j))) _
    rw [blt_lt j n hj]
    show z j = add zero (mul one (z j))
    rw [Found.Pnp2576.one_mul, Found.Pnp2576.zero_add])

theorem len_app {A : Type} : forall l1 l2 : List A, (l1 ++ l2).length = l1.length + l2.length
  | [], l2 => (Nat.zero_add _).symm
  | _ :: l1, l2 => by
    show (l1 ++ l2).length + 1 = l1.length + 1 + l2.length
    rw [len_app l1 l2]; lib_nat

theorem len_pd (a : Nat -> Nat) (h : F4 × (Nat -> F4)) : forall k : Nat, (pd a h k).length = k
  | 0 => rfl
  | k + 1 => by show (pd a h k).length + 1 = k + 1; rw [len_pd a h k]

theorem len_gd6 (n : Nat) (g : Gate) : (gd6 n g).length = 3 + 3 * n := by
  unfold gd6
  rw [len_app, len_app, len_app, len_pd, len_pd, len_pd]
  show 3 + (n + (n + n)) = 3 + 3 * n
  lib_nat

theorem len_descs6 (n : Nat) : forall gs : List Gate, (descs6 n gs).length = gs.length * (3 + 3 * n)
  | [] => (Nat.zero_mul _).symm
  | g :: gs => by
    show (gd6 n g ++ descs6 n gs).length = (gs.length + 1) * (3 + 3 * n)
    rw [len_app, len_gd6, len_descs6 n gs]; lib_nat

theorem len_allD6 (n : Nat) (c : Bool) (gs : List Gate) : (allD6 n c gs).length = gs.length * (3 + 3 * n) + 1 := by
  show (descs6 n gs).length + 1 = _
  rw [len_descs6]

end Found.Pnp2584

#print axioms Found.Pnp2584.sum_app
#print axioms Found.Pnp2584.m3
#print axioms Found.Pnp2584.m3b
#print axioms Found.Pnp2584.pd_sum
#print axioms Found.Pnp2584.ip_add
#print axioms Found.Pnp2584.tval_ip
#print axioms Found.Pnp2584.add3z
#print axioms Found.Pnp2584.dist3
#print axioms Found.Pnp2584.gate6_id
#print axioms Found.Pnp2584.xorG6_id
#print axioms Found.Pnp2584.circ6_id
#print axioms Found.Pnp2584.ext_zero
#print axioms Found.Pnp2584.ext_sumD2
#print axioms Found.Pnp2584.ext_id6
#print axioms Found.Pnp2584.len_app
#print axioms Found.Pnp2584.len_pd
#print axioms Found.Pnp2584.len_gd6
#print axioms Found.Pnp2584.len_descs6
#print axioms Found.Pnp2584.len_allD6
