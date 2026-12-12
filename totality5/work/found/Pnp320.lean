/-
  T330 piece 320. found/Pnp320 -- satisfiability of a layered circuit given by its code (route W,
  circuit side).

  A configuration is read by the rule only at bits b < k (read_lt, nbC_lt), and the decoded rule
  agrees with the rule on windows of 3k bits (Pnp319.dec_rule), so the run with the decoded rule
  agrees with the run with the rule at every cell and every bit b < k (run_dec). Satisfiability of
  the circuit given by its code (CSat t k W T js ps: the rule decR t k) is therefore satisfiability
  of the circuit (csat_code), and a language decided within T0 steps is decided by CSat of the code
  of the padded machine (lx_code): the instance is (encR (rule (MZ D)) K, K, Tz + 3, Tz, jsZ, pins).
    * CSat; read_lt, read0, len_nbC, nbC_lt, run_dec, csat_code, lx_code.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp319

namespace Found.Pnp320

open Found.Pnp1 (read)
open Found.Pnp9 (leftIdx)
open Found.Pnp10 (Conf nbC gate stepW runW)
open Found.Pnp11 (PinsOK)
open Found.Pnp20 (Ins)
open Found.Pnp43
open Found.Pnp44 (lay)
open Found.Pnp280 (DecT)
open Found.Pnp287 (AnyTrue AllIn any_congr)
open Found.Pnp294 (pinAll MZ d0 Tz jsZ)
open Found.Pnp314 (runL circuit_ok len_app)
open Found.Pnp316 (CircSat)
open Found.Pnp317 (lx_circ)
open Found.Pnp319 (encR decR dec_rule)

theorem read_lt (f g : Nat -> Bool) : forall (n s : Nat), (forall i, i < n -> f (s + i) = g (s + i)) -> read f s n = read g s n
  | 0, _, _ => rfl
  | n + 1, s, h => by
    show f s :: read f (s + 1) n = g s :: read g (s + 1) n
    have h0 : f s = g s := h 0 (Nat.zero_lt_succ n)
    have h1 : forall i, i < n -> f (s + 1 + i) = g (s + 1 + i) := by
      intro i hi
      rw [Nat.succ_add]
      exact h (i + 1) (Nat.succ_lt_succ hi)
    rw [h0, read_lt f g n (s + 1) h1]

theorem read0 (f g : Nat -> Bool) (n : Nat) (h : forall i, i < n -> f i = g i) : read f 0 n = read g 0 n :=
  read_lt f g n 0 (fun i hi => by
    rw [Nat.zero_add]
    exact h i hi)

theorem len_nbC (C : Conf) (k W j : Nat) : (nbC C k W j).length = k + (k + k) := by
  show (read (C (leftIdx W j)) 0 k ++ (read (C j) 0 k ++ read (C (j + 1)) 0 k)).length = k + (k + k)
  rw [len_app, len_app, Found.Pnp7.length_read, Found.Pnp7.length_read, Found.Pnp7.length_read]

theorem nbC_lt (C D : Conf) (k W j : Nat) (h : forall j b, b < k -> C j b = D j b) : nbC C k W j = nbC D k W j := by
  show read (C (leftIdx W j)) 0 k ++ (read (C j) 0 k ++ read (C (j + 1)) 0 k) =
    read (D (leftIdx W j)) 0 k ++ (read (D j) 0 k ++ read (D (j + 1)) 0 k)
  rw [read0 _ _ k (h (leftIdx W j)), read0 _ _ k (h j), read0 _ _ k (h (j + 1))]

/-- The run with the decoded rule agrees with the run at every bit below k. -/
theorem run_dec (delta : List Bool -> Nat -> Bool) (k W : Nat) (C : Conf) : forall (T j b : Nat), b < k ->
    runW (decR (encR delta k) k) k W T C j b = runW delta k W T C j b
  | 0, _, _, _ => rfl
  | T + 1, j, b, hb => by
    show gate (Nat.beq j W) (decR (encR delta k) k (nbC (runW (decR (encR delta k) k) k W T C) k W j) b) =
      gate (Nat.beq j W) (delta (nbC (runW delta k W T C) k W j) b)
    rw [nbC_lt _ _ k W j (fun j' b' hb' => run_dec delta k W C T j' b' hb'),
      dec_rule delta k _ (len_nbC _ k W j) b hb]

/-- Satisfiability of the layered circuit given by the code t. -/
def CSat (t : List Bool) (k W T : Nat) (js : List (Nat × Nat)) (ps : List (Nat × (Nat × Bool))) : Prop :=
  CircSat (decR t k) k W T js ps

theorem csat_code (delta : List Bool -> Nat -> Bool) (k W T : Nat) (js : List (Nat × Nat)) (hjs : AllIn W k js)
    (ps : List (Nat × (Nat × Bool))) : CSat (encR delta k) k W T js ps <-> CircSat delta k W T js ps := by
  have agree : forall c0 : Conf, forall j, j < W + 1 -> forall b, b < k ->
      runL (decR (encR delta k) k) k W T c0 j b = runL delta k W T c0 j b := fun c0 j _ b hb => by
    rw [circuit_ok, circuit_ok]
    exact run_dec delta k W c0 T j b hb
  apply Iff.intro
  · intro h
    have ⟨c0, hb, hp, ha⟩ := h
    exact Exists.intro c0 (And.intro hb (And.intro hp (any_congr W k _ _ (agree c0) js hjs ha)))
  · intro h
    have ⟨c0, hb, hp, ha⟩ := h
    exact Exists.intro c0 (And.intro hb (And.intro hp
      (any_congr W k _ _ (fun j hj b hb' => (agree c0 j hj b hb').symm) js hjs ha)))

/-- A language decided within T0 steps is decided by satisfiability of a coded layered circuit. -/
theorem lx_code (D : List Ins) (T0 : Nat -> Nat) (L : List Bool -> Bool) (hD : DecT D T0 L) (x : List Bool) :
    L x = true <-> CSat (encR (rule (MZ D)) (K (MZ D))) (K (MZ D)) (Tz T0 x.length + 3) (Tz T0 x.length) (jsZ D)
      (pinAll (lay (MZ D) (d0 D x)) (K (MZ D)) (Tz T0 x.length + 3)) :=
  (lx_circ D T0 L hD x).trans
    (csat_code (rule (MZ D)) (K (MZ D)) (Tz T0 x.length + 3) (Tz T0 x.length) (jsZ D)
      (Found.Pnp317.js_in D (Tz T0 x.length)) _).symm

end Found.Pnp320

#print axioms Found.Pnp320.read_lt
#print axioms Found.Pnp320.read0
#print axioms Found.Pnp320.len_nbC
#print axioms Found.Pnp320.nbC_lt
#print axioms Found.Pnp320.run_dec
#print axioms Found.Pnp320.csat_code
#print axioms Found.Pnp320.lx_code
