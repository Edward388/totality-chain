/-
  T330 piece 201. found/Pnp201 -- the Tseitin formula of the complete graph needs large
  resolution refutations.

    * cnt_congr, cnt_add, cnt_shift: counting over index ranges;
    * bnd_app, bnd_star: crossing edges of an appended list and of a star;
    * bnd_km: on K_m the crossing edges of s number (vertices of s below m) * (the others);
    * sz_eq: for a set inside [0, m) its size is the count below m;
    * km_exp: if 9k <= m*m then K_m expands: ExpIn (Km m) m k;
    * km_size: for m = n + 1 >= 2, odd total charge aside, every resolution refutation of the
      Tseitin formula of K_{n+1} with S distinct clauses has (n*n + n)^b <= S (n*n)^b whenever
      n + b + 1 <= k and 9k <= (n+1)^2 (so S >= (1 + 1/n)^b with b about n^2/9).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp200

namespace Found.Pnp201

open Found.Pnp65 (bv)
open Found.Pnp62 (RProof)
open Found.Pnp100 (dd)
open Found.Pnp93 (nodes)
open Found.Pnp191 (asg)
open Found.Pnp189 (bx bx_false Edges edgeAt)
open Found.Pnp194 (sz)
open Found.Pnp196 (cnt cnt_false crossO crossB bnd)
open Found.Pnp197 (ts)
open Found.Pnp198 (degL)
open Found.Pnp199 (ExpIn ts_size_in)
open Found.Pnp200 (edge_app_l edge_app_r starC edge_star Km km_noloop km_conn deg_km len_app len_star len_km)

theorem cnt_congr (f g : Nat -> Bool) : forall n, (forall j, j < n -> f j = g j) -> cnt f n = cnt g n
  | 0, _ => rfl
  | n + 1, h => by
    show cnt f n + bv (f n) = cnt g n + bv (g n)
    rw [cnt_congr f g n (fun j hj => h j (Nat.lt_succ_of_lt hj)), h n (Nat.lt_succ_self n)]

theorem cnt_add (f : Nat -> Bool) (n : Nat) : forall k, cnt f (n + k) = cnt f n + cnt (fun j => f (n + j)) k
  | 0 => rfl
  | k + 1 => by
    show cnt f (n + k) + bv (f (n + k)) = cnt f n + (cnt (fun j => f (n + j)) k + bv (f (n + k)))
    rw [cnt_add f n k, Nat.add_assoc]

theorem cnt_shift (f : Nat -> Bool) : forall n, cnt f (n + 1) = bv (f 0) + cnt (fun j => f (j + 1)) n
  | 0 => by
    show 0 + bv (f 0) = bv (f 0) + 0
    rw [Nat.zero_add]
    rfl
  | n + 1 => by
    show cnt f (n + 1) + bv (f (n + 1)) = bv (f 0) + (cnt (fun j => f (j + 1)) n + bv (f (n + 1)))
    rw [cnt_shift f n, Nat.add_assoc]

theorem bnd_app (s : List Bool) (A B : Edges) : bnd (A ++ B) s = bnd A s + bnd B s := by
  show cnt (crossB (A ++ B) s) (A ++ B).length = cnt (crossB A s) A.length + cnt (crossB B s) B.length
  rw [len_app, cnt_add]
  rw [cnt_congr (crossB (A ++ B) s) (crossB A s) A.length (fun j hj => by
    show crossO s (edgeAt (A ++ B) j) = crossO s (edgeAt A j)
    rw [edge_app_l B A j hj])]
  rw [cnt_congr (fun j => crossB (A ++ B) s (A.length + j)) (crossB B s) B.length (fun j _ => by
    show crossO s (edgeAt (A ++ B) (A.length + j)) = crossO s (edgeAt B j)
    rw [edge_app_r B A j])]

theorem bnd_star (s : List Bool) (m : Nat) :
    bnd (starC m 0 m) s = cnt (fun i => bx (asg s i) (asg s m)) m := by
  show cnt (crossB (starC m 0 m) s) (starC m 0 m).length = _
  rw [len_star]
  exact cnt_congr _ _ m (fun j hj => by
    show crossO s (edgeAt (starC m 0 m) j) = bx (asg s j) (asg s m)
    rw [edge_star m m 0 j hj, Nat.zero_add]
    rfl)

theorem bx_true (a : Bool) : bx a true = !a := by cases a <;> rfl

theorem bnd_km (s : List Bool) : forall m, bnd (Km m) s = cnt (asg s) m * cnt (fun i => !(asg s i)) m
  | 0 => rfl
  | m + 1 => by
    show bnd (Km m ++ starC m 0 m) s =
      (cnt (asg s) m + bv (asg s m)) * (cnt (fun i => !(asg s i)) m + bv (!(asg s m)))
    rw [bnd_app, bnd_star, bnd_km s m]
    cases hm : asg s m with
    | true =>
      rw [cnt_congr (fun i => bx (asg s i) true) (fun i => !(asg s i)) m (fun j _ => bx_true _)]
      show _ = (cnt (asg s) m + 1) * (cnt (fun i => !(asg s i)) m + 0)
      rw [Nat.succ_mul, Nat.add_zero]
    | false =>
      rw [cnt_congr (fun i => bx (asg s i) false) (asg s) m (fun j _ => bx_false _)]
      show _ = (cnt (asg s) m + 0) * (cnt (fun i => !(asg s i)) m + 1)
      rw [Nat.mul_succ, Nat.add_zero]

theorem sz_eq : forall (s : List Bool) (n : Nat), (forall u, n <= u -> asg s u = false) -> cnt (asg s) n = sz s
  | [], n, _ => by
    rw [cnt_congr (asg []) (fun _ => false) n (fun _ _ => rfl), cnt_false]
    rfl
  | b :: s, 0, h => by
    have hb : b = false := h 0 (Nat.le_refl 0)
    have ih := sz_eq s 0 (fun u _ => h (u + 1) (Nat.zero_le _))
    show 0 = bv b + sz s
    rw [hb, ← ih]
    rfl
  | b :: s, n + 1, h => by
    rw [cnt_shift]
    show bv b + cnt (asg s) n = bv b + sz s
    rw [sz_eq s n (fun u hu => h (u + 1) (Nat.succ_le_succ hu))]

theorem in_out (s : List Bool) : forall n, cnt (asg s) n + cnt (fun i => !(asg s i)) n = n
  | 0 => rfl
  | n + 1 => by
    show cnt (asg s) n + bv (asg s n) + (cnt (fun i => !(asg s i)) n + bv (!(asg s n))) = n + 1
    rw [Found.Pnp185.add4', in_out s n]
    cases asg s n <;> rfl

theorem three_mul (k : Nat) : 3 * k = 2 * k + k := Nat.succ_mul 2 k

theorem nine (a b : Nat) : 3 * a * (3 * b) = 9 * (a * b) := by
  have n9 : 3 * 3 = 9 := rfl
  rw [Found.Pnp99.mul_assoc' 3 a (3 * b), ← Found.Pnp99.mul_assoc' a 3 b, Nat.mul_comm a 3,
    Found.Pnp99.mul_assoc' 3 a b, ← Found.Pnp99.mul_assoc' 3 3 (a * b), n9]

theorem cancel9 (k c : Nat) (h : 9 * k <= 9 * c) : k <= c := by
  cases Nat.lt_or_ge c k with
  | inr t => exact t
  | inl t =>
    have u : 9 * c + 9 <= 9 * k := by
      have v := Nat.mul_le_mul_left 9 t
      rw [Nat.mul_succ] at v
      exact v
    have w : 9 * c + 1 <= 9 * c := Nat.le_trans (Nat.add_le_add_left (Nat.le_of_ble_eq_true rfl : 1 <= 9) _)
      (Nat.le_trans u h)
    exact absurd w (Nat.not_succ_le_self _)

/-- The complete graph expands. -/
theorem km_exp (m k : Nat) (hk : 9 * k <= m * m) : ExpIn (Km m) m k := fun s hj h1 h2 => by
  rw [bnd_km]
  have ha : cnt (asg s) m = sz s := sz_eq s m hj
  have hab := in_out s m
  rw [ha] at hab
  rw [ha]
  have hb : m <= 3 * cnt (fun i => !(asg s i)) m := by
    cases Nat.lt_or_ge (3 * cnt (fun i => !(asg s i)) m) m with
    | inr t => exact t
    | inl t =>
      have e : 3 * sz s + 3 * cnt (fun i => !(asg s i)) m = 2 * m + m := by
        rw [← Nat.mul_add, hab, three_mul]
      have q : 3 * sz s + 3 * cnt (fun i => !(asg s i)) m < 2 * m + m :=
        Nat.lt_of_le_of_lt (Nat.add_le_add_right h2 _) (Nat.add_lt_add_left t _)
      rw [e] at q
      exact absurd q (Nat.lt_irrefl _)
  have mm : m * m <= 9 * (sz s * cnt (fun i => !(asg s i)) m) := by
    rw [← nine]
    exact Nat.mul_le_mul h1 hb
  exact cancel9 _ _ (Nat.le_trans hk mm)

theorem len_km2 (n : Nat) : (Km (n + 1)).length + (Km (n + 1)).length = n * n + n := by
  have t := len_km (n + 1)
  have e : (n + 1) * (n + 1) = n * n + n + (n + 1) := by rw [Nat.succ_mul, Nat.mul_succ]
  rw [e, Nat.add_comm _ (n + 1), Nat.add_comm _ (n + 1)] at t
  exact Found.Pnp191.add_cancel _ _ _ t

/-- Tseitin formulas of complete graphs need exponentially many distinct clauses. -/
theorem km_size (chi : Nat -> Bool) (n b k : Nat) (hn : 1 <= n) (hk : n + b + 1 <= k)
    (h9 : 9 * k <= (n + 1) * (n + 1)) (p : RProof (ts (Km (n + 1)) chi (n + 1)) []) :
    (n * n + n) ^ b <= (dd (nodes p)).length * (n * n) ^ b := by
  have hdc : n + n * n = (Km (n + 1)).length + (Km (n + 1)).length := by
    rw [len_km2, Nat.add_comm]
  have hdeg : forall u, u < n + 1 -> degL u (Km (n + 1)) <= n := fun u hu =>
    Nat.le_of_eq (Nat.succ.inj ((deg_km (n + 1) u).1 hu))
  have t := ts_size_in (Km (n + 1)) chi (n + 1) n (n * n) b k hdc hdeg (km_noloop (n + 1))
    (fun t ht => km_conn (n + 1) t ht) (Nat.succ_le_succ hn) (km_exp (n + 1) k h9) hk p
  rw [len_km2] at t
  exact t

end Found.Pnp201

#print axioms Found.Pnp201.cnt_congr
#print axioms Found.Pnp201.cnt_add
#print axioms Found.Pnp201.cnt_shift
#print axioms Found.Pnp201.bnd_app
#print axioms Found.Pnp201.bnd_star
#print axioms Found.Pnp201.bx_true
#print axioms Found.Pnp201.bnd_km
#print axioms Found.Pnp201.sz_eq
#print axioms Found.Pnp201.in_out
#print axioms Found.Pnp201.three_mul
#print axioms Found.Pnp201.nine
#print axioms Found.Pnp201.cancel9
#print axioms Found.Pnp201.km_exp
#print axioms Found.Pnp201.len_km2
#print axioms Found.Pnp201.km_size
