/-
  T330 piece 204. found/Pnp204 -- the hypercube Q_d as an edge list and its edge
  isoperimetric inequality.

    * p2 d = 2^d; shE c E: E shifted by c; mt c n: the matching (u, u + c), u < n;
      Q (d+1) = Q d ++ shE (2^d) (Q d) ++ mt (2^d) (2^d);
    * crL f E: the number of edges of E with exactly one end in the set f;
      crL_app, crL_sh, crL_mt;
    * cnt_split, in_outF, match_l, match_r: counting tools;
    * iso: for every set f and every x, if x <= |f| and x <= 2^d - |f| (counted below 2^d) then
      x <= crL f (Q d): at least min(|f|, 2^d - |f|) edges cross.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp203

namespace Found.Pnp204

open Found.Pnp65 (bv)
open Found.Pnp189 (bx Edges)
open Found.Pnp196 (cnt)
open Found.Pnp201 (cnt_congr cnt_add)

def p2 : Nat -> Nat
  | 0 => 1
  | d + 1 => p2 d + p2 d

def shE (c : Nat) : Edges -> Edges
  | [] => []
  | e :: E => (e.1 + c, e.2 + c) :: shE c E

def mt (c : Nat) : Nat -> Edges
  | 0 => []
  | n + 1 => mt c n ++ [(n, n + c)]

def Q : Nat -> Edges
  | 0 => []
  | d + 1 => Q d ++ (shE (p2 d) (Q d) ++ mt (p2 d) (p2 d))

def crL (f : Nat -> Bool) : Edges -> Nat
  | [] => 0
  | e :: E => bv (bx (f e.1) (f e.2)) + crL f E

theorem crL_app (f : Nat -> Bool) (B : Edges) : forall A : Edges, crL f (A ++ B) = crL f A + crL f B
  | [] => (Nat.zero_add _).symm
  | e :: A => by
    show bv (bx (f e.1) (f e.2)) + crL f (A ++ B) = bv (bx (f e.1) (f e.2)) + crL f A + crL f B
    rw [crL_app f B A, Nat.add_assoc]

theorem crL_sh (f : Nat -> Bool) (c : Nat) : forall E : Edges, crL f (shE c E) = crL (fun u => f (u + c)) E
  | [] => rfl
  | e :: E => by
    show bv (bx (f (e.1 + c)) (f (e.2 + c))) + crL f (shE c E) = bv (bx (f (e.1 + c)) (f (e.2 + c))) + crL (fun u => f (u + c)) E
    rw [crL_sh f c E]

theorem crL_mt (f : Nat -> Bool) (c : Nat) : forall n, crL f (mt c n) = cnt (fun u => bx (f u) (f (u + c))) n
  | 0 => rfl
  | n + 1 => by
    show crL f (mt c n ++ [(n, n + c)]) = cnt (fun u => bx (f u) (f (u + c))) n + bv (bx (f n) (f (n + c)))
    rw [crL_app, crL_mt f c n]
    rfl

theorem cnt_le_sum (g h1 h2 : Nat -> Bool) (h : forall i, bv (g i) <= bv (h1 i) + bv (h2 i)) :
    forall n, cnt g n <= cnt h1 n + cnt h2 n
  | 0 => Nat.le_refl 0
  | n + 1 => by
    show cnt g n + bv (g n) <= cnt h1 n + bv (h1 n) + (cnt h2 n + bv (h2 n))
    rw [Found.Pnp185.add4']
    exact Nat.add_le_add (cnt_le_sum g h1 h2 h n) (h n)

theorem in_outF (f : Nat -> Bool) : forall n, cnt f n + cnt (fun i => !(f i)) n = n
  | 0 => rfl
  | n + 1 => by
    show cnt f n + bv (f n) + (cnt (fun i => !(f i)) n + bv (!(f n))) = n + 1
    rw [Found.Pnp185.add4', in_outF f n]
    cases f n <;> rfl

theorem match_l (f : Nat -> Bool) (c n : Nat) :
    cnt (fun u => f (u + c)) n <= cnt (fun u => bx (f u) (f (u + c))) n + cnt f n :=
  cnt_le_sum _ _ _ (fun i => by cases f i <;> cases f (i + c) <;> exact Nat.le_of_ble_eq_true rfl) n

theorem match_r (f : Nat -> Bool) (c n : Nat) :
    cnt f n <= cnt (fun u => bx (f u) (f (u + c))) n + cnt (fun u => f (u + c)) n :=
  cnt_le_sum _ _ _ (fun i => by cases f i <;> cases f (i + c) <;> exact Nat.le_of_ble_eq_true rfl) n

theorem cnt_split (f : Nat -> Bool) (N : Nat) : cnt f (N + N) = cnt f N + cnt (fun u => f (u + N)) N := by
  rw [cnt_add]
  rw [cnt_congr (fun j => f (N + j)) (fun u => f (u + N)) N (fun j _ => by rw [Nat.add_comm])]

theorem two_le (x a b : Nat) (ha : x <= a) (hb : x <= b) : x + x <= a + b := Nat.add_le_add ha hb

theorem half_le (x N : Nat) (h : x + x <= N + N) : x <= N := by
  cases Nat.lt_or_ge N x with
  | inr t => exact t
  | inl t => exact absurd (Nat.lt_of_lt_of_le (Nat.add_lt_add t t) h) (Nat.lt_irrefl _)

/-- Edge isoperimetry of the hypercube. -/
theorem iso : forall (d : Nat) (f : Nat -> Bool) (x : Nat), x <= cnt f (p2 d) ->
    x <= cnt (fun i => !(f i)) (p2 d) -> x <= crL f (Q d)
  | 0, f, x, ha, hb => by
    have t := two_le x _ _ ha hb
    rw [in_outF f (p2 0)] at t
    cases x with
    | zero => exact Nat.zero_le _
    | succ y =>
      have t2 : 1 + 1 <= y + 1 + (y + 1) :=
        Nat.add_le_add (Nat.succ_le_succ (Nat.zero_le y)) (Nat.succ_le_succ (Nat.zero_le y))
      exact absurd (Nat.le_trans t2 t) (Nat.not_succ_le_self 1)
  | d + 1, f, x, ha, hb => by
    let N := p2 d
    have hsp : crL f (Q (d + 1)) = crL f (Q d) + (crL (fun u => f (u + N)) (Q d) +
        cnt (fun u => bx (f u) (f (u + N))) N) := by
      show crL f (Q d ++ (shE N (Q d) ++ mt N N)) = _
      rw [crL_app, crL_app, crL_sh, crL_mt]
    rw [hsp]
    have ha' : x <= cnt f N + cnt (fun u => f (u + N)) N := by
      have e := cnt_split f N
      rw [← e]
      exact ha
    have hb' : x <= cnt (fun i => !(f i)) N + cnt (fun u => !(f (u + N))) N := by
      have e := cnt_split (fun i => !(f i)) N
      rw [← e]
      exact hb
    have hAB := in_outF f N
    have hAB1 := in_outF (fun u => f (u + N)) N
    have xN : x <= N := by
      have t := two_le x _ _ ha' hb'
      rw [Found.Pnp185.add4', hAB, hAB1] at t
      exact half_le x N t
    have m1 := match_l f N N
    have m2 := match_r f N N
    have ih0 := iso d f
    have ih1 := iso d (fun u => f (u + N))
    let A := cnt f N
    let B := cnt (fun i => !(f i)) N
    let A1 := cnt (fun u => f (u + N)) N
    let B1 := cnt (fun u => !(f (u + N))) N
    let M := cnt (fun u => bx (f u) (f (u + N))) N
    let K0 := crL f (Q d)
    let K1 := crL (fun u => f (u + N)) (Q d)
    show x <= K0 + (K1 + M)
    cases Nat.lt_or_ge A B with
    | inl c0 =>
      have C0 : A <= K0 := ih0 _ (Nat.le_refl _) (Nat.le_of_lt c0)
      cases Nat.lt_or_ge A1 B1 with
      | inl c1 =>
        have C1 : A1 <= K1 := ih1 _ (Nat.le_refl _) (Nat.le_of_lt c1)
        exact Nat.le_trans ha' (Nat.add_le_add C0 (Nat.le_trans C1 (Nat.le_add_right _ _)))
      | inr c1 =>
        have C1 : B1 <= K1 := ih1 _ c1 (Nat.le_refl _)
        have s1 : N <= M + A + B1 := by
          have t := Nat.add_le_add_right m1 B1
          have e : A1 + B1 = N := hAB1
          rw [e] at t
          exact t
        have s2 : M + A + B1 = A + (B1 + M) := by
          rw [Nat.add_comm M A, Nat.add_assoc, Nat.add_comm M B1]
        rw [s2] at s1
        exact Nat.le_trans xN (Nat.le_trans s1 (Nat.add_le_add C0 (Nat.add_le_add_right C1 _)))
    | inr c0 =>
      have C0 : B <= K0 := ih0 _ c0 (Nat.le_refl _)
      cases Nat.lt_or_ge A1 B1 with
      | inl c1 =>
        have C1 : A1 <= K1 := ih1 _ (Nat.le_refl _) (Nat.le_of_lt c1)
        have s1 : N <= M + A1 + B := by
          have t := Nat.add_le_add_right m2 B
          have e : A + B = N := hAB
          rw [e] at t
          exact t
        have s2 : M + A1 + B = B + (A1 + M) := by
          rw [Nat.add_comm M A1, Nat.add_comm (A1 + M) B]
        rw [s2] at s1
        exact Nat.le_trans xN (Nat.le_trans s1 (Nat.add_le_add C0 (Nat.add_le_add_right C1 _)))
      | inr c1 =>
        have C1 : B1 <= K1 := ih1 _ c1 (Nat.le_refl _)
        exact Nat.le_trans hb' (Nat.add_le_add C0 (Nat.le_trans C1 (Nat.le_add_right _ _)))

end Found.Pnp204

#print axioms Found.Pnp204.crL_app
#print axioms Found.Pnp204.crL_sh
#print axioms Found.Pnp204.crL_mt
#print axioms Found.Pnp204.cnt_le_sum
#print axioms Found.Pnp204.in_outF
#print axioms Found.Pnp204.match_l
#print axioms Found.Pnp204.match_r
#print axioms Found.Pnp204.cnt_split
#print axioms Found.Pnp204.two_le
#print axioms Found.Pnp204.half_le
#print axioms Found.Pnp204.iso
