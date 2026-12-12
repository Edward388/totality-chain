/-
  T330 piece 205. found/Pnp205 -- the hypercube edge list: ranges, loops, degrees, size.

    * edge_sh, edge_sh_of, edge_mt, mt_edges: edges of shifted lists and matchings;
    * q_edges: every edge (x, y) of Q d has x < y < 2^d; q_noloop;
    * len_Q: 2 |Q d| = d 2^d;
    * deg_zero, cnt_le1, deg_mt_le, deg_sh_hi, deg_sh_lo, deg_q: every vertex has degree at most
      2d (the exact degree is d; the bound is enough below);
    * bnd_crL: the crossing count bnd of Pnp196 equals crL.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp204

namespace Found.Pnp205

open Found.Pnp65 (bv)
open Found.Pnp62 (beq_refl)
open Found.Pnp189 (bx Edges NoLoop edgeAt incB beq_ne)
open Found.Pnp191 (asg)
open Found.Pnp196 (cnt crossB crossO bnd)
open Found.Pnp198 (degL)
open Found.Pnp200 (edge_app_l edge_app_r edge_lt edge_app_cases deg_app len_app)
open Found.Pnp201 (cnt_shift)
open Found.Pnp204 (p2 shE mt Q crL)

theorem p2_pos : forall d, 1 <= p2 d
  | 0 => Nat.le_refl 1
  | d + 1 => Nat.le_trans (p2_pos d) (Nat.le_add_right _ _)

theorem len_sh (c : Nat) : forall E : Edges, (shE c E).length = E.length
  | [] => rfl
  | _ :: E => congrArg Nat.succ (len_sh c E)

theorem len_mt (c : Nat) : forall n, (mt c n).length = n
  | 0 => rfl
  | n + 1 => by
    show (mt c n ++ [(n, n + c)]).length = n + 1
    rw [len_app, len_mt c n]
    rfl

theorem len_Q : forall d, (Q d).length + (Q d).length = d * p2 d
  | 0 => rfl
  | d + 1 => by
    have ih := len_Q d
    show (Q d ++ (shE (p2 d) (Q d) ++ mt (p2 d) (p2 d))).length +
      (Q d ++ (shE (p2 d) (Q d) ++ mt (p2 d) (p2 d))).length = (d + 1) * (p2 d + p2 d)
    rw [len_app, len_app, len_sh, len_mt]
    have h1 : (Q d).length + ((Q d).length + p2 d) = d * p2 d + p2 d := by rw [← Nat.add_assoc, ih]
    rw [h1, Nat.succ_mul, Nat.mul_add, Found.Pnp185.add4' (d * p2 d) (p2 d) (d * p2 d) (p2 d)]

theorem edge_sh (c : Nat) : forall (E : Edges) (j : Nat) (e : Nat × Nat), edgeAt (shE c E) j = some e ->
    Exists fun a => Exists fun b => edgeAt E j = some (a, b) /\ e = (a + c, b + c)
  | [], _, _, h => by cases h
  | x :: _, 0, e, h => by
    have he : (x.1 + c, x.2 + c) = e := Option.some.inj h
    exact Exists.intro x.1 (Exists.intro x.2 (And.intro rfl he.symm))
  | _ :: E, j + 1, e, h => edge_sh c E j e h

theorem edge_sh_of (c : Nat) : forall (E : Edges) (j a b : Nat), edgeAt E j = some (a, b) ->
    edgeAt (shE c E) j = some (a + c, b + c)
  | [], _, _, _, h => by cases h
  | x :: _, 0, a, b, h => by
    have hx : x = (a, b) := Option.some.inj h
    rw [hx]
    rfl
  | _ :: E, j + 1, a, b, h => edge_sh_of c E j a b h

theorem edge_mt (c : Nat) : forall (n j : Nat), j < n -> edgeAt (mt c n) j = some (j, j + c)
  | 0, j, h => absurd h (Nat.not_lt_zero j)
  | n + 1, j, h => by
    show edgeAt (mt c n ++ [(n, n + c)]) j = some (j, j + c)
    cases Found.Pnp115.lt_succ_cases h with
    | inl lt =>
      rw [edge_app_l _ (mt c n) j (by rw [len_mt]; exact lt)]
      exact edge_mt c n j lt
    | inr eq =>
      have e : j = (mt c n).length + 0 := by rw [len_mt, eq]; rfl
      rw [e, edge_app_r, len_mt]
      rfl

theorem mt_edges (c : Nat) : forall (n j : Nat) (e : Nat × Nat), edgeAt (mt c n) j = some e ->
    Exists fun i => i < n /\ e = (i, i + c)
  | 0, _, _, h => by cases h
  | n + 1, j, e, h => by
    cases edge_app_cases _ (mt c n) j e h with
    | inl h1 =>
      cases mt_edges c n j e h1 with
      | intro i hi => exact Exists.intro i (And.intro (Nat.lt_succ_of_lt hi.1) hi.2)
    | inr h2 =>
      cases h2 with
      | intro j' hj =>
        cases j' with
        | zero =>
          have he : (n, n + c) = e := Option.some.inj hj
          exact Exists.intro n (And.intro (Nat.lt_succ_self n) he.symm)
        | succ j'' => cases hj

theorem lt_add_pos (a c : Nat) (hc : 1 <= c) : a < a + c :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_self a) (Nat.add_le_add_left hc a)

theorem q_edges : forall (d j : Nat) (e : Nat × Nat), edgeAt (Q d) j = some e -> e.1 < e.2 /\ e.2 < p2 d
  | 0, _, _, h => by cases h
  | d + 1, j, e, h => by
    cases edge_app_cases _ (Q d) j e h with
    | inl h1 =>
      have t := q_edges d j e h1
      exact And.intro t.1 (Nat.lt_of_lt_of_le t.2 (Nat.le_add_right _ _))
    | inr h2 =>
      cases h2 with
      | intro j' hj =>
        cases edge_app_cases _ (shE (p2 d) (Q d)) j' e hj with
        | inl h3 =>
          cases edge_sh (p2 d) (Q d) j' e h3 with
          | intro a ha =>
            cases ha with
            | intro b hb =>
              have t := q_edges d j' (a, b) hb.1
              rw [hb.2]
              exact And.intro (Nat.add_lt_add_right t.1 _) (Nat.add_lt_add_right t.2 _)
        | inr h4 =>
          cases h4 with
          | intro j'' hj'' =>
            cases mt_edges (p2 d) (p2 d) j'' e hj'' with
            | intro i hi =>
              rw [hi.2]
              exact And.intro (lt_add_pos i _ (p2_pos d)) (Nat.add_lt_add_right hi.1 _)

theorem q_noloop (d : Nat) : NoLoop (Q d) := fun j x y h q => by
  have t : x < y := (q_edges d j (x, y) h).1
  rw [q] at t
  exact Nat.lt_irrefl y t

/-! ## Degrees -/

theorem deg_zero (m u : Nat) (hu : m <= u) : forall (E : Edges),
    (forall j e, edgeAt E j = some e -> e.1 < m /\ e.2 < m) -> degL u E = 0
  | [], _ => rfl
  | e :: E, h => by
    have t := h 0 e rfl
    show bv (Nat.beq e.1 u || Nat.beq e.2 u) + degL u E = 0
    rw [beq_ne e.1 u (fun q => Nat.lt_irrefl m (Nat.lt_of_le_of_lt hu (by rw [← q]; exact t.1))),
      beq_ne e.2 u (fun q => Nat.lt_irrefl m (Nat.lt_of_le_of_lt hu (by rw [← q]; exact t.2))),
      deg_zero m u hu E (fun j e' hj => h (j + 1) e' hj)]
    rfl

theorem cnt_zero_of (g : Nat -> Bool) : forall n, (forall i, i < n -> g i = false) -> cnt g n = 0
  | 0, _ => rfl
  | n + 1, h => by
    show cnt g n + bv (g n) = 0
    rw [cnt_zero_of g n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]
    rfl

theorem cnt_le1 (g : Nat -> Bool) (h : forall i j, g i = true -> g j = true -> i = j) : forall n, cnt g n <= 1
  | 0 => Nat.zero_le 1
  | n + 1 => by
    show cnt g n + bv (g n) <= 1
    cases e : g n with
    | false => exact cnt_le1 g h n
    | true =>
      rw [cnt_zero_of g n (fun i hi => by
        cases ei : g i with
        | false => rfl
        | true => exact absurd (h i n ei e) (fun q => Nat.lt_irrefl n (q ▸ hi)))]
      exact Nat.le_refl _

theorem deg_mt_le (u c : Nat) : forall n,
    degL u (mt c n) <= cnt (fun j => Nat.beq j u) n + cnt (fun j => Nat.beq (j + c) u) n
  | 0 => Nat.le_refl 0
  | n + 1 => by
    show degL u (mt c n ++ [(n, n + c)]) <= cnt (fun j => Nat.beq j u) n + bv (Nat.beq n u) +
      (cnt (fun j => Nat.beq (j + c) u) n + bv (Nat.beq (n + c) u))
    rw [deg_app, Found.Pnp185.add4']
    exact Nat.add_le_add (deg_mt_le u c n) (Found.Pnp194.bv_or_le _ _)

theorem deg_mt2 (u c n : Nat) : degL u (mt c n) <= 2 := by
  refine Nat.le_trans (deg_mt_le u c n) (Nat.add_le_add (cnt_le1 _ (fun i j hi hj => ?_) n) (cnt_le1 _ (fun i j hi hj => ?_) n))
  · exact (Found.Pnp2.beq_eq i u hi).trans (Found.Pnp2.beq_eq j u hj).symm
  · have q : c + i = c + j := by
      rw [Nat.add_comm c i, Nat.add_comm c j]
      exact (Found.Pnp2.beq_eq _ u hi).trans (Found.Pnp2.beq_eq _ u hj).symm
    exact Found.Pnp191.add_cancel c i j q

theorem beq_add (a u : Nat) : forall c, Nat.beq (a + c) (u + c) = Nat.beq a u
  | 0 => rfl
  | c + 1 => beq_add a u c

theorem deg_sh_hi (u c : Nat) : forall E : Edges, degL (u + c) (shE c E) = degL u E
  | [] => rfl
  | e :: E => by
    show bv (Nat.beq (e.1 + c) (u + c) || Nat.beq (e.2 + c) (u + c)) + degL (u + c) (shE c E) =
      bv (Nat.beq e.1 u || Nat.beq e.2 u) + degL u E
    rw [beq_add, beq_add, deg_sh_hi u c E]

theorem deg_sh_lo (u c : Nat) (hu : u < c) : forall E : Edges, degL u (shE c E) = 0
  | [] => rfl
  | e :: E => by
    have n1 : Not (e.1 + c = u) := fun q => Nat.lt_irrefl u (Nat.lt_of_lt_of_le hu (q ▸ Nat.le_add_left c e.1))
    have n2 : Not (e.2 + c = u) := fun q => Nat.lt_irrefl u (Nat.lt_of_lt_of_le hu (q ▸ Nat.le_add_left c e.2))
    show bv (Nat.beq (e.1 + c) u || Nat.beq (e.2 + c) u) + degL u (shE c E) = 0
    rw [beq_ne _ _ n1, beq_ne _ _ n2, deg_sh_lo u c hu E]
    rfl

theorem split_ge : forall (N u : Nat), N <= u -> Exists fun u' => u = u' + N
  | 0, u, _ => Exists.intro u rfl
  | N + 1, 0, h => absurd h (Nat.not_succ_le_zero N)
  | N + 1, u + 1, h => by
    cases split_ge N u (Nat.le_of_succ_le_succ h) with
    | intro u' hu => exact Exists.intro u' (by rw [hu]; rfl)

theorem deg_q : forall (d u : Nat), degL u (Q d) <= 2 * d
  | 0, _ => Nat.le_refl 0
  | d + 1, u => by
    show degL u (Q d ++ (shE (p2 d) (Q d) ++ mt (p2 d) (p2 d))) <= 2 * (d + 1)
    rw [deg_app, deg_app, Nat.mul_succ]
    cases Nat.lt_or_ge u (p2 d) with
    | inl lt =>
      rw [deg_sh_lo u _ lt, Nat.zero_add]
      exact Nat.add_le_add (deg_q d u) (deg_mt2 _ _ _)
    | inr ge =>
      rw [deg_zero (p2 d) u ge (Q d) (fun j e h => And.intro
        (Nat.lt_trans (q_edges d j e h).1 (q_edges d j e h).2) (q_edges d j e h).2), Nat.zero_add]
      cases split_ge _ _ ge with
      | intro u' hu =>
        rw [hu, deg_sh_hi]
        exact Nat.add_le_add (deg_q d u') (deg_mt2 _ _ _)

/-! ## Crossing counts -/

theorem bnd_crL (s : List Bool) : forall E : Edges, bnd E s = crL (asg s) E
  | [] => rfl
  | e :: E => by
    show cnt (crossB (e :: E) s) (E.length + 1) = bv (bx (asg s e.1) (asg s e.2)) + crL (asg s) E
    rw [cnt_shift, ← bnd_crL s E]
    rfl

end Found.Pnp205

#print axioms Found.Pnp205.p2_pos
#print axioms Found.Pnp205.len_sh
#print axioms Found.Pnp205.len_mt
#print axioms Found.Pnp205.len_Q
#print axioms Found.Pnp205.edge_sh
#print axioms Found.Pnp205.edge_sh_of
#print axioms Found.Pnp205.edge_mt
#print axioms Found.Pnp205.mt_edges
#print axioms Found.Pnp205.lt_add_pos
#print axioms Found.Pnp205.q_edges
#print axioms Found.Pnp205.q_noloop
#print axioms Found.Pnp205.deg_zero
#print axioms Found.Pnp205.cnt_zero_of
#print axioms Found.Pnp205.cnt_le1
#print axioms Found.Pnp205.deg_mt_le
#print axioms Found.Pnp205.deg_mt2
#print axioms Found.Pnp205.beq_add
#print axioms Found.Pnp205.deg_sh_hi
#print axioms Found.Pnp205.deg_sh_lo
#print axioms Found.Pnp205.split_ge
#print axioms Found.Pnp205.deg_q
#print axioms Found.Pnp205.bnd_crL
