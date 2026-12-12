/-
  T330 piece 194. found/Pnp194 -- vertex sets and a decidable implication for the Tseitin
  width lower bound.

    * a vertex set is a bit list s (vertex u is in s when asg s u); sz s: its size;
    * satB E chi m s x: the edge assignment asg x satisfies the parity constraints of all
      vertices of s below m; impB: every bit list x of length |E| satisfying s makes the
      clause C true (a Bool, so it can be decided);
    * par_local, viol_read: parities only read the edge variables;
    * uni, sing: union and singleton sets, with asg_uni, sz_uni, asg_sing, sz_sing;
    * miss: a set of size below m misses a vertex below m (for sets of length m);
    * proper_sat: on a connected loop-free graph every set missing a vertex is satisfiable by
      some x of length |E|.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp193

namespace Found.Pnp194

open Found.RootComp (Lit Clause CNF evalClause)
open Found.Pnp8 (allBits InL allBits_len allBits_complete)
open Found.Pnp1 (read)
open Found.Pnp191 (asg read_asg)
open Found.Pnp189 (bx Edges parL NoLoop)
open Found.Pnp190 (viol Conn fix_all_but)

def allU (f : Nat -> Bool) : Nat -> Bool
  | 0 => true
  | m + 1 => allU f m && f m

theorem allU_true (f : Nat -> Bool) : forall m, allU f m = true -> forall u, u < m -> f u = true
  | 0, _, u, h => absurd h (Nat.not_lt_zero u)
  | m + 1, h, u, hu => by
    have h' : (allU f m && f m) = true := h
    cases e : allU f m with
    | false => rw [e] at h'; exact Bool.noConfusion h'
    | true =>
      rw [e] at h'
      cases Found.Pnp115.lt_succ_cases hu with
      | inl lt => exact allU_true f m e u lt
      | inr eq => rw [eq]; exact h'

theorem allU_of (f : Nat -> Bool) : forall m, (forall u, u < m -> f u = true) -> allU f m = true
  | 0, _ => rfl
  | m + 1, h => by
    show (allU f m && f m) = true
    rw [allU_of f m (fun u hu => h u (Nat.lt_succ_of_lt hu)), h m (Nat.lt_succ_self m)]
    rfl

def allL (g : List Bool -> Bool) : List (List Bool) -> Bool
  | [] => true
  | x :: A => g x && allL g A

theorem allL_true (g : List Bool -> Bool) : forall A, allL g A = true -> forall x, InL x A -> g x = true
  | [], _, _, h => nomatch h
  | y :: A, h, x, hx => by
    have h' : (g y && allL g A) = true := h
    cases e : g y with
    | false => rw [e] at h'; exact Bool.noConfusion h'
    | true =>
      rw [e] at h'
      cases hx with
      | inl ex => rw [ex]; exact e
      | inr t => exact allL_true g A h' x t

theorem allL_of (g : List Bool -> Bool) : forall A, (forall x, InL x A -> g x = true) -> allL g A = true
  | [], _ => rfl
  | y :: A, h => by
    show (g y && allL g A) = true
    rw [h y (Or.inl rfl), allL_of g A (fun x hx => h x (Or.inr hx))]
    rfl

def satB (E : Edges) (chi : Nat -> Bool) (m : Nat) (s x : List Bool) : Bool :=
  allU (fun u => !(asg s u) || !(viol E chi (asg x) u)) m

def impB (E : Edges) (chi : Nat -> Bool) (m : Nat) (s : List Bool) (C : Clause) : Bool :=
  allL (fun x => !(satB E chi m s x) || evalClause (asg x) C) (allBits E.length)

theorem sat_viol (E : Edges) (chi : Nat -> Bool) (m : Nat) (s x : List Bool) (h : satB E chi m s x = true)
    (u : Nat) (hu : u < m) (hs : asg s u = true) : viol E chi (asg x) u = false := by
  have t := allU_true _ m h u hu
  rw [hs] at t
  cases e : viol E chi (asg x) u with
  | false => rfl
  | true => rw [e] at t; exact Bool.noConfusion t

theorem imp_use (E : Edges) (chi : Nat -> Bool) (m : Nat) (s : List Bool) (C : Clause) (h : impB E chi m s C = true)
    (x : List Bool) (hx : InL x (allBits E.length)) (hs : satB E chi m s x = true) : evalClause (asg x) C = true := by
  have t := allL_true _ _ h x hx
  rw [hs] at t
  exact t

theorem imp_of (E : Edges) (chi : Nat -> Bool) (m : Nat) (s : List Bool) (C : Clause)
    (h : forall x, InL x (allBits E.length) -> satB E chi m s x = true -> evalClause (asg x) C = true) :
    impB E chi m s C = true :=
  allL_of _ _ (fun x hx => by
    cases e : satB E chi m s x with
    | false => rfl
    | true => show (false || evalClause (asg x) C) = true; exact h x hx e)

/-! ## Parities read only the edge variables -/

theorem par_local (a b : Nat -> Bool) (u : Nat) : forall (E : Edges) (k : Nat),
    (forall i, k <= i -> i < k + E.length -> a i = b i) -> parL a u k E = parL b u k E
  | [], _, _ => rfl
  | e :: E, k, h => by
    show bx (a k && _) (parL a u (k + 1) E) = bx (b k && _) (parL b u (k + 1) E)
    have hk : a k = b k := h k (Nat.le_refl k) (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (Nat.add_le_add_left
      (Nat.succ_le_succ (Nat.zero_le _)) k))
    rw [hk, par_local a b u E (k + 1) (fun i hi1 hi2 => h i (Nat.le_of_succ_le hi1) (by
      have t : k + 1 + E.length = k + (E.length + 1) := by rw [Nat.add_right_comm, Nat.add_assoc]
      rw [t] at hi2
      exact hi2))]

theorem asg_read (a : Nat -> Bool) : forall (n i : Nat), i < n -> asg (read a 0 n) i = a i := by
  intro n
  induction n generalizing a with
  | zero => intro i h; exact absurd h (Nat.not_lt_zero i)
  | succ n ih =>
    intro i h
    show asg (a 0 :: read a (0 + 1) n) i = a i
    rw [Found.Pnp191.read_shift]
    cases i with
    | zero => rfl
    | succ i => exact ih (fun j => a (j + 1)) i (Nat.lt_of_succ_lt_succ h)

theorem len_read (a : Nat -> Bool) : forall (n k : Nat), (read a k n).length = n
  | 0, _ => rfl
  | n + 1, k => congrArg Nat.succ (len_read a n (k + 1))

theorem viol_read (E : Edges) (chi : Nat -> Bool) (a : Nat -> Bool) (u : Nat) :
    viol E chi (asg (read a 0 E.length)) u = viol E chi a u := by
  show bx (parL (asg (read a 0 E.length)) u 0 E) (chi u) = bx (parL a u 0 E) (chi u)
  rw [par_local _ a u E 0 (fun i _ hi => asg_read a E.length i (by rw [Nat.zero_add] at hi; exact hi))]

/-! ## Sets -/

def cntT : List Bool -> Nat
  | [] => 0
  | b :: s => Found.Pnp65.bv b + cntT s

def sz (s : List Bool) : Nat := cntT s

def uni : List Bool -> List Bool -> List Bool
  | [], t => t
  | b :: s, [] => b :: s
  | b :: s, c :: t => (b || c) :: uni s t

theorem asg_uni : forall (s t : List Bool) (u : Nat), asg (uni s t) u = (asg s u || asg t u)
  | [], t, u => rfl
  | b :: s, [], u => by
    show asg (b :: s) u = (asg (b :: s) u || false)
    cases asg (b :: s) u <;> rfl
  | b :: s, c :: t, 0 => rfl
  | b :: s, c :: t, u + 1 => asg_uni s t u

theorem bv_or_le (b c : Bool) : Found.Pnp65.bv (b || c) <= Found.Pnp65.bv b + Found.Pnp65.bv c := by
  cases b <;> cases c <;> exact Nat.le_of_ble_eq_true rfl

theorem sz_uni : forall (s t : List Bool), sz (uni s t) <= sz s + sz t
  | [], t => Nat.le_of_eq (Nat.zero_add _).symm
  | b :: s, [] => Nat.le_refl _
  | b :: s, c :: t => by
    show Found.Pnp65.bv (b || c) + sz (uni s t) <= (Found.Pnp65.bv b + sz s) + (Found.Pnp65.bv c + sz t)
    rw [Found.Pnp185.add4']
    exact Nat.add_le_add (bv_or_le b c) (sz_uni s t)

def sing : Nat -> List Bool
  | 0 => [true]
  | u + 1 => false :: sing u

theorem asg_sing : forall (u w : Nat), asg (sing u) w = Nat.beq u w
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | _ + 1, 0 => rfl
  | u + 1, w + 1 => asg_sing u w

theorem sz_sing : forall u, sz (sing u) = 1
  | 0 => rfl
  | u + 1 => by
    show 0 + sz (sing u) = 1
    rw [sz_sing u]

/-- A set of size below m misses a vertex below m. -/
theorem miss : forall (s : List Bool) (m : Nat), sz s < m -> Exists fun t => t < m /\ asg s t = false := by
  intro s
  induction s with
  | nil => intro m h; exact Exists.intro 0 (And.intro h rfl)
  | cons b s ih =>
    intro m h
    cases m with
    | zero => exact absurd h (Nat.not_lt_zero _)
    | succ m =>
      cases b with
      | false => exact Exists.intro 0 (And.intro (Nat.succ_le_succ (Nat.zero_le m)) rfl)
      | true =>
        have h' : 1 + sz s < m + 1 := h
        rw [Nat.add_comm] at h'
        cases ih m (Nat.lt_of_succ_lt_succ h') with
        | intro t ht => exact Exists.intro (t + 1) (And.intro (Nat.succ_lt_succ ht.1) ht.2)

/-- A set missing a vertex is satisfiable on a connected loop-free graph. -/
theorem proper_sat (E : Edges) (chi : Nat -> Bool) (m : Nat) (hl : NoLoop E)
    (hc : forall t, t < m -> Conn E m t) (s : List Bool) (t : Nat) (ht : t < m) (hs : asg s t = false) :
    Exists fun x => InL x (allBits E.length) /\ satB E chi m s x = true := by
  cases fix_all_but E m t hl (hc t ht) chi m (Nat.le_refl m) with
  | intro a ha =>
    let x := read a 0 E.length
    have hx : InL x (allBits E.length) := by
      have t0 := allBits_complete x
      rw [len_read] at t0
      exact t0
    refine Exists.intro x (And.intro hx (allU_of _ m (fun u hu => ?_)))
    cases e : asg s u with
    | false => rfl
    | true =>
      have hut : Not (u = t) := fun eq => by rw [eq, hs] at e; exact Bool.noConfusion e
      show (false || !(viol E chi (asg x) u)) = true
      rw [viol_read, ha u hu hut]
      rfl

end Found.Pnp194

#print axioms Found.Pnp194.allU_true
#print axioms Found.Pnp194.allU_of
#print axioms Found.Pnp194.allL_true
#print axioms Found.Pnp194.allL_of
#print axioms Found.Pnp194.sat_viol
#print axioms Found.Pnp194.imp_use
#print axioms Found.Pnp194.imp_of
#print axioms Found.Pnp194.par_local
#print axioms Found.Pnp194.asg_read
#print axioms Found.Pnp194.len_read
#print axioms Found.Pnp194.viol_read
#print axioms Found.Pnp194.asg_uni
#print axioms Found.Pnp194.bv_or_le
#print axioms Found.Pnp194.sz_uni
#print axioms Found.Pnp194.asg_sing
#print axioms Found.Pnp194.sz_sing
#print axioms Found.Pnp194.miss
#print axioms Found.Pnp194.proper_sat
