/-
  T330 piece 200. found/Pnp200 -- the complete graph K_m as an edge list.

    * edge_app_l, edge_app_r, edge_app_cases, edge_lt: edges of an appended list;
    * starC m k n: the edges (k, m), ..., (k+n-1, m); Km m: K_m (Km (m+1) = Km m ++ star m);
    * km_edges (every edge (x, y) has x < y < m), km_noloop, km_has (every pair i < j < m is an
      edge), km_conn (K_m is connected);
    * deg_km: every vertex u < m has degree m - 1 (degL u + 1 = m), vertices from m on none;
    * len_km: 2 |Km m| + m = m * m.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp199

namespace Found.Pnp200

open Found.Pnp65 (bv)
open Found.Pnp62 (beq_refl)
open Found.Pnp189 (Edges NoLoop edgeAt incB Walk beq_ne)
open Found.Pnp190 (Conn)
open Found.Pnp198 (degL)

theorem edge_app_l (B : Edges) : forall (A : Edges) (j : Nat), j < A.length -> edgeAt (A ++ B) j = edgeAt A j
  | [], j, h => absurd h (Nat.not_lt_zero j)
  | _ :: _, 0, _ => rfl
  | _ :: A, j + 1, h => edge_app_l B A j (Nat.lt_of_succ_lt_succ h)

theorem edge_app_r (B : Edges) : forall (A : Edges) (j : Nat), edgeAt (A ++ B) (A.length + j) = edgeAt B j
  | [], j => by
    show edgeAt B (0 + j) = edgeAt B j
    rw [Nat.zero_add]
  | e :: A, j => by
    show edgeAt (e :: (A ++ B)) (A.length + 1 + j) = edgeAt B j
    rw [Nat.add_right_comm]
    exact edge_app_r B A j

theorem edge_lt : forall (E : Edges) (j : Nat) (e : Nat × Nat), edgeAt E j = some e -> j < E.length
  | [], _, _, h => by cases h
  | _ :: _, 0, _, _ => Nat.succ_le_succ (Nat.zero_le _)
  | _ :: E, j + 1, e, h => Nat.succ_lt_succ (edge_lt E j e h)

theorem edge_app_cases (B : Edges) : forall (A : Edges) (j : Nat) (e : Nat × Nat), edgeAt (A ++ B) j = some e ->
    edgeAt A j = some e \/ Exists fun j' => edgeAt B j' = some e
  | [], j, _, h => Or.inr (Exists.intro j h)
  | _ :: _, 0, _, h => Or.inl h
  | _ :: A, j + 1, e, h => edge_app_cases B A j e h

def starC (m : Nat) : Nat -> Nat -> Edges
  | _, 0 => []
  | k, n + 1 => (k, m) :: starC m (k + 1) n

theorem edge_star (m : Nat) : forall (n k i : Nat), i < n -> edgeAt (starC m k n) i = some (k + i, m)
  | 0, _, i, h => absurd h (Nat.not_lt_zero i)
  | _ + 1, k, 0, _ => by rw [Nat.add_zero]; rfl
  | n + 1, k, i + 1, h => by
    show edgeAt (starC m (k + 1) n) i = some (k + (i + 1), m)
    rw [edge_star m n (k + 1) i (Nat.lt_of_succ_lt_succ h), Nat.add_right_comm]
    rfl

theorem star_edges (m : Nat) : forall (n k j : Nat) (e : Nat × Nat), edgeAt (starC m k n) j = some e ->
    k <= e.1 /\ e.1 < k + n /\ e.2 = m
  | 0, _, _, _, h => by cases h
  | _ + 1, k, 0, e, h => by
    have he : (k, m) = e := Option.some.inj h
    rw [← he]
    exact And.intro (Nat.le_refl k) (And.intro (Nat.lt_of_lt_of_le (Nat.lt_succ_self k)
      (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le _)) k)) rfl)
  | n + 1, k, j + 1, e, h => by
    have t := star_edges m n (k + 1) j e h
    refine And.intro (Nat.le_of_succ_le t.1) (And.intro ?_ t.2.2)
    have q : k + 1 + n = k + (n + 1) := by rw [Nat.add_right_comm, Nat.add_assoc]
    rw [← q]
    exact t.2.1

def Km : Nat -> Edges
  | 0 => []
  | m + 1 => Km m ++ starC m 0 m

theorem km_edges : forall (m j : Nat) (e : Nat × Nat), edgeAt (Km m) j = some e -> e.1 < e.2 /\ e.2 < m
  | 0, _, _, h => by cases h
  | m + 1, j, e, h => by
    cases edge_app_cases _ (Km m) j e h with
    | inl h1 =>
      have t := km_edges m j e h1
      exact And.intro t.1 (Nat.lt_succ_of_lt t.2)
    | inr h2 =>
      cases h2 with
      | intro j' hj =>
        have t := star_edges m m 0 j' e hj
        rw [Nat.zero_add] at t
        rw [t.2.2]
        exact And.intro t.2.1 (Nat.lt_succ_self m)

theorem km_noloop (m : Nat) : NoLoop (Km m) := fun j x y h q => by
  have t := (km_edges m j (x, y) h).1
  have t' : x < y := t
  rw [q] at t'
  exact Nat.lt_irrefl y t'

theorem km_has : forall (m i j : Nat), i < j -> j < m -> Exists fun idx => edgeAt (Km m) idx = some (i, j)
  | 0, _, j, _, hj => absurd hj (Nat.not_lt_zero j)
  | m + 1, i, j, hij, hj => by
    cases Found.Pnp115.lt_succ_cases hj with
    | inl lt =>
      cases km_has m i j hij lt with
      | intro idx h =>
        refine Exists.intro idx ?_
        show edgeAt (Km m ++ starC m 0 m) idx = some (i, j)
        rw [edge_app_l _ (Km m) idx (edge_lt _ idx _ h)]
        exact h
    | inr eq =>
      refine Exists.intro ((Km m).length + i) ?_
      show edgeAt (Km m ++ starC m 0 m) ((Km m).length + i) = some (i, j)
      rw [edge_app_r, edge_star m m 0 i (eq ▸ hij), Nat.zero_add, eq]

theorem lt_of_le_ne (a b : Nat) (h : a <= b) (hn : Not (b = a)) : a < b := by
  cases Nat.lt_or_ge a b with
  | inl t => exact t
  | inr t => exact absurd (Nat.le_antisymm t h) hn

theorem km_conn (m t : Nat) (_ht : t < m) : Conn (Km m) m t := fun u hu => by
  cases Nat.decEq u t with
  | isTrue e => rw [e]; exact Exists.intro [] (Walk.nil t)
  | isFalse ne =>
    cases Nat.lt_or_ge u t with
    | inl lt =>
      cases km_has m u t lt _ht with
      | intro idx h => exact Exists.intro [idx] (Walk.cons u t t idx [] (Or.inl h) (Walk.nil t))
    | inr ge =>
      cases km_has m t u (lt_of_le_ne t u ge ne) hu with
      | intro idx h => exact Exists.intro [idx] (Walk.cons u t t idx [] (Or.inr h) (Walk.nil t))

/-! ## Degrees and size -/

theorem deg_app (u : Nat) (B : Edges) : forall A : Edges, degL u (A ++ B) = degL u A + degL u B
  | [] => (Nat.zero_add _).symm
  | e :: A => by
    show bv (incB u e) + degL u (A ++ B) = bv (incB u e) + degL u A + degL u B
    rw [deg_app u B A, Nat.add_assoc]

theorem deg_star_m (m : Nat) : forall (n k : Nat), degL m (starC m k n) = n
  | 0, _ => rfl
  | n + 1, k => by
    show bv (Nat.beq k m || Nat.beq m m) + degL m (starC m (k + 1) n) = n + 1
    rw [beq_refl, deg_star_m m n (k + 1), Nat.add_comm]
    cases Nat.beq k m <;> rfl

theorem deg_star_out (m u : Nat) (hu : Not (u = m)) : forall (n k : Nat), (u < k \/ k + n <= u) ->
    degL u (starC m k n) = 0
  | 0, _, _ => rfl
  | n + 1, k, h => by
    have hk : Not (k = u) := fun q => by
      cases h with
      | inl l => rw [q] at l; exact Nat.lt_irrefl u l
      | inr l =>
        rw [q] at l
        exact Nat.lt_irrefl u (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self u)
          (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le n)) u)) l)
    show bv (Nat.beq k u || Nat.beq m u) + degL u (starC m (k + 1) n) = 0
    rw [beq_ne k u hk, beq_ne m u (fun q => hu q.symm)]
    show 0 + degL u (starC m (k + 1) n) = 0
    rw [Nat.zero_add]
    refine deg_star_out m u hu n (k + 1) ?_
    cases h with
    | inl l => exact Or.inl (Nat.lt_succ_of_lt l)
    | inr l =>
      have q : k + 1 + n = k + (n + 1) := by rw [Nat.add_right_comm, Nat.add_assoc]
      rw [q]
      exact Or.inr l

theorem deg_star_in (m u : Nat) (hu : Not (u = m)) : forall (n k : Nat), k <= u -> u < k + n ->
    degL u (starC m k n) = 1
  | 0, k, h1, h2 => absurd (Nat.lt_of_le_of_lt h1 h2) (Nat.lt_irrefl k)
  | n + 1, k, h1, h2 => by
    show bv (Nat.beq k u || Nat.beq m u) + degL u (starC m (k + 1) n) = 1
    rw [beq_ne m u (fun q => hu q.symm)]
    cases Nat.decEq k u with
    | isTrue e =>
      rw [e, beq_refl, deg_star_out m u hu n (u + 1) (Or.inl (Nat.lt_succ_self u))]
      rfl
    | isFalse ne =>
      rw [beq_ne k u ne]
      have q : k + 1 + n = k + (n + 1) := by rw [Nat.add_right_comm, Nat.add_assoc]
      rw [deg_star_in m u hu n (k + 1) (lt_of_le_ne k u h1 (fun t => ne t.symm)) (by rw [q]; exact h2)]
      rfl

theorem deg_km : forall (m u : Nat), (u < m -> degL u (Km m) + 1 = m) /\ (m <= u -> degL u (Km m) = 0)
  | 0, _ => And.intro (fun h => absurd h (Nat.not_lt_zero _)) (fun _ => rfl)
  | m + 1, u => by
    have ih := deg_km m u
    have e : degL u (Km (m + 1)) = degL u (Km m) + degL u (starC m 0 m) := deg_app u _ (Km m)
    refine And.intro (fun h => ?_) (fun h => ?_)
    · rw [e]
      cases Found.Pnp115.lt_succ_cases h with
      | inl lt =>
        rw [deg_star_in m u (fun q => Nat.lt_irrefl m (q ▸ lt)) m 0 (Nat.zero_le u) (by rw [Nat.zero_add]; exact lt)]
        rw [ih.1 lt]
      | inr eq =>
        rw [eq, (deg_km m m).2 (Nat.le_refl m), deg_star_m, Nat.zero_add]
    · rw [e, ih.2 (Nat.le_of_succ_le h),
        deg_star_out m u (fun q => Nat.lt_irrefl m (q ▸ h)) m 0 (Or.inr (by rw [Nat.zero_add]; exact Nat.le_of_succ_le h))]

theorem len_app (B : Edges) : forall A : Edges, (A ++ B).length = A.length + B.length
  | [] => (Nat.zero_add _).symm
  | _ :: A => by
    show (A ++ B).length + 1 = A.length + 1 + B.length
    rw [len_app B A, Nat.add_right_comm]

theorem len_star (m : Nat) : forall (n k : Nat), (starC m k n).length = n
  | 0, _ => rfl
  | n + 1, k => congrArg Nat.succ (len_star m n (k + 1))

theorem len_km : forall m : Nat, (Km m).length + (Km m).length + m = m * m
  | 0 => rfl
  | m + 1 => by
    have ih := len_km m
    show (Km m ++ starC m 0 m).length + (Km m ++ starC m 0 m).length + (m + 1) = (m + 1) * (m + 1)
    rw [len_app, len_star]
    calc (Km m).length + m + ((Km m).length + m) + (m + 1)
        = (Km m).length + (Km m).length + m + m + (m + 1) := by
          rw [Found.Pnp185.add4' (Km m).length m (Km m).length m, ← Nat.add_assoc ((Km m).length + (Km m).length) m m]
      _ = m * m + m + (m + 1) := by rw [ih]
      _ = (m + 1) * (m + 1) := by rw [Nat.succ_mul, Nat.mul_succ]

end Found.Pnp200

#print axioms Found.Pnp200.edge_app_l
#print axioms Found.Pnp200.edge_app_r
#print axioms Found.Pnp200.edge_lt
#print axioms Found.Pnp200.edge_app_cases
#print axioms Found.Pnp200.edge_star
#print axioms Found.Pnp200.star_edges
#print axioms Found.Pnp200.km_edges
#print axioms Found.Pnp200.km_noloop
#print axioms Found.Pnp200.km_has
#print axioms Found.Pnp200.lt_of_le_ne
#print axioms Found.Pnp200.km_conn
#print axioms Found.Pnp200.deg_app
#print axioms Found.Pnp200.deg_star_m
#print axioms Found.Pnp200.deg_star_out
#print axioms Found.Pnp200.deg_star_in
#print axioms Found.Pnp200.deg_km
#print axioms Found.Pnp200.len_app
#print axioms Found.Pnp200.len_star
#print axioms Found.Pnp200.len_km
