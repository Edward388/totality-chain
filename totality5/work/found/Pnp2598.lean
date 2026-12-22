/-
  T330 piece 2598. found/Pnp2598 -- H67 path (i), piece K3b: a NAND counter for the threshold vote.
  The majority step of OPS 2018 Lemma 23 (original checked) needs [at least h of k wires are 1] as a NAND circuit.
  The counter keeps wires c_1 .. c_h with c_j = [count >= j]; one more input wire p updates them by
  c'_j = c_j or (p and c_{j-1}) (c_0 = a wire carrying 1). stepG L p q cs emits 3 gates per j at positions from L:
  u = NAND(p, c_{j-1}), v = NAND(c_j, c_j), c'_j = NAND(u, v). run_step: the new wires newC L cs carry
  updL a b (old values) and old wires keep their values; thr_upd: updL turns the threshold list of z into that of
  z + [a]; wf_step: the gates are well formed.
    * runN_app, app_assoc', app_nil', runN_pre, rdW_pre, stepG, newC, updL, all_lt, all_lt_mono, len_stepG,
      map_congr', map_congrL, mem_lt, run_step, ble_mono, thrF, thr_upd, wf_step, len_newC.
  CIC dependence: none.
-/
import found.Pnp2596
import found.Pnp2597
namespace Found.Pnp2598
set_option autoImplicit false
open Found.Pnp679 (rdW)
open Found.Pnp2512 (NG runN WFC)
open Found.Pnp2596 (rdW_app_lt rdW_app_len len_app1 len_runN)

theorem runN_app : forall (C1 C2 : List NG) (vs : List Bool), runN vs (C1 ++ C2) = runN (runN vs C1) C2
  | [], _, _ => rfl
  | g :: C1, C2, vs => runN_app C1 C2 (vs ++ [!(rdW vs g.1 && rdW vs g.2)])

theorem app_assoc' {A : Type} : forall (a b c : List A), (a ++ b) ++ c = a ++ (b ++ c)
  | [], _, _ => rfl
  | x :: a, b, c => by show x :: ((a ++ b) ++ c) = x :: (a ++ (b ++ c)); rw [app_assoc' a b c]

theorem app_nil' {A : Type} : forall (a : List A), a ++ [] = a
  | [] => rfl
  | x :: a => by show x :: (a ++ []) = x :: a; rw [app_nil' a]

theorem runN_pre : forall (C : List NG) (vs : List Bool), Exists fun suf : List Bool => runN vs C = vs ++ suf
  | [], vs => ⟨[], by show vs = vs ++ []; exact (app_nil' vs).symm⟩
  | g :: C, vs => by
    obtain ⟨suf, e⟩ := runN_pre C (vs ++ [!(rdW vs g.1 && rdW vs g.2)])
    exact ⟨[!(rdW vs g.1 && rdW vs g.2)] ++ suf, by show runN (vs ++ _) C = _; rw [e, app_assoc']⟩

theorem rdW_pre (C : List NG) (vs : List Bool) (i : Nat) (h : i < vs.length) : rdW (runN vs C) i = rdW vs i := by
  obtain ⟨suf, e⟩ := runN_pre C vs
  rw [e]; exact rdW_app_lt vs suf i h

/-- One counter update: 3 gates per threshold wire. -/
def stepG (L p : Nat) : Nat -> List Nat -> List NG
  | _, [] => []
  | q, c :: cs => [(p, q), (c, c), (L, L + 1)] ++ stepG (L + 3) p c cs

def newC : Nat -> List Nat -> List Nat
  | _, [] => []
  | L, _ :: cs => (L + 2) :: newC (L + 3) cs

def updL (a : Bool) : Bool -> List Bool -> List Bool
  | _, [] => []
  | b, v :: vs => (v || (a && b)) :: updL a v vs

def all_lt (L : Nat) : List Nat -> Prop
  | [] => True
  | c :: cs => c < L /\ all_lt L cs

theorem all_lt_mono (L L' : Nat) (h : L ≤ L') : forall cs, all_lt L cs -> all_lt L' cs
  | [], _ => trivial
  | _ :: cs, hc => ⟨Nat.lt_of_lt_of_le hc.1 h, all_lt_mono L L' h cs hc.2⟩

theorem len_stepG (L p : Nat) : forall (q : Nat) (cs : List Nat), (stepG L p q cs).length = 3 * cs.length
  | _, [] => rfl
  | q, c :: cs => by
    show ([(p, q), (c, c), (L, L + 1)] ++ stepG (L + 3) p c cs).length = 3 * (cs.length + 1)
    rw [Found.Pnp2593.len_app' _ _, len_stepG (L + 3) p c cs]; show 3 + 3 * cs.length = _; lib_nat

theorem map_congr' (f g : Nat -> Bool) (h : forall i, f i = g i) : forall l : List Nat, l.map f = l.map g
  | [] => rfl
  | a :: l => by show f a :: l.map f = g a :: l.map g; rw [h a, map_congr' f g h l]

theorem map_congrL (f g : Nat -> Bool) : forall l : List Nat, (forall i, List.Mem i l -> f i = g i) -> l.map f = l.map g
  | [], _ => rfl
  | a :: l, h => by
    show f a :: l.map f = g a :: l.map g
    rw [h a (List.Mem.head _), map_congrL f g l (fun i hi => h i (List.Mem.tail _ hi))]

theorem mem_lt (L : Nat) : forall (cs : List Nat), all_lt L cs -> forall i, List.Mem i cs -> i < L
  | [], _, _, hi => nomatch hi
  | _ :: cs, hc, i, hi => by
    cases hi with
    | head => exact hc.1
    | tail _ h2 => exact mem_lt L cs hc.2 i h2

/-- **The counter update reads the new threshold wires and keeps the old wires.** -/
theorem run_step (p : Nat) : forall (cs : List Nat) (ws : List Bool) (q : Nat), p < ws.length -> q < ws.length ->
    all_lt ws.length cs ->
    (newC ws.length cs).map (rdW (runN ws (stepG ws.length p q cs))) =
      updL (rdW ws p) (rdW ws q) (cs.map (rdW ws))
  | [], _, _, _, _, _ => rfl
  | c :: cs, ws, q, hp, hq, hc => by
    let a := rdW ws p
    let b := rdW ws q
    let V := rdW ws c
    let w1 := ws ++ [!(a && b)]
    let w2 := w1 ++ [!(rdW w1 c && rdW w1 c)]
    let w3 := w2 ++ [!(rdW w2 ws.length && rdW w2 (ws.length + 1))]
    have l1 : w1.length = ws.length + 1 := len_app1 ws _
    have l2 : w2.length = ws.length + 2 := by show (w1 ++ _).length = _; rw [len_app1, l1]
    have l3 : w3.length = ws.length + 3 := by show (w2 ++ _).length = _; rw [len_app1, l2]
    have r1 : runN ws ([(p, q), (c, c), (ws.length, ws.length + 1)] ++ stepG (ws.length + 3) p c cs) =
        runN w3 (stepG (ws.length + 3) p c cs) := by rw [runN_app]; rfl
    have v1c : rdW w1 c = V := rdW_app_lt ws _ c hc.1
    have v2c : rdW w2 c = V := by show rdW (w1 ++ _) c = V; rw [rdW_app_lt w1 _ c (by rw [l1]; exact Nat.lt_succ_of_lt hc.1), v1c]
    have v2L : rdW w2 ws.length = !(a && b) := by
      show rdW (w1 ++ _) ws.length = _
      rw [rdW_app_lt w1 _ ws.length (by rw [l1]; exact Nat.lt_succ_self _)]
      exact rdW_app_len ws _
    have v2L1 : rdW w2 (ws.length + 1) = !(V && V) := by
      show rdW (w1 ++ _) (ws.length + 1) = _
      have : ws.length + 1 = w1.length := l1.symm
      rw [this, rdW_app_len, v1c]
    have v3 : rdW w3 (ws.length + 2) = (V || (a && b)) := by
      show rdW (w2 ++ _) (ws.length + 2) = _
      have : ws.length + 2 = w2.length := l2.symm
      rw [this, rdW_app_len, v2L, v2L1]
      cases a && b <;> cases V <;> rfl
    have v3c : rdW w3 c = V := by show rdW (w2 ++ _) c = V; rw [rdW_app_lt w2 _ c (by rw [l2]; exact Nat.lt_of_lt_of_le hc.1 (Nat.le_add_right _ 2)), v2c]
    have pre3 : forall i, i < ws.length -> rdW w3 i = rdW ws i := fun i hi => by
      show rdW ((ws ++ _ ++ _) ++ _) i = _
      rw [rdW_app_lt _ _ i (by rw [l2]; exact Nat.lt_of_lt_of_le hi (Nat.le_add_right _ 2)),
        rdW_app_lt _ _ i (by rw [l1]; exact Nat.lt_succ_of_lt hi), rdW_app_lt ws _ i hi]
    show List.map (rdW (runN ws ([(p, q), (c, c), (ws.length, ws.length + 1)] ++ stepG (ws.length + 3) p c cs))) ((ws.length + 2) :: newC (ws.length + 3) cs) = _
    rw [r1]
    have ih := run_step p cs w3 c (by rw [l3]; exact Nat.lt_of_lt_of_le hp (Nat.le_add_right _ 3))
      (by rw [l3]; exact Nat.lt_of_lt_of_le hc.1 (Nat.le_add_right _ 3))
      (by rw [l3]; exact all_lt_mono _ _ (Nat.le_add_right _ 3) cs hc.2)
    rw [l3] at ih
    show rdW (runN w3 (stepG (ws.length + 3) p c cs)) (ws.length + 2) ::
      (newC (ws.length + 3) cs).map (rdW (runN w3 (stepG (ws.length + 3) p c cs))) = (rdW ws c || (a && b)) :: updL a V (cs.map (rdW ws))
    rw [ih, rdW_pre _ w3 (ws.length + 2) (by rw [l3]; exact Nat.lt_succ_self _), v3, v3c]
    show (V || (a && b)) :: updL (rdW w3 p) V (cs.map (rdW w3)) = (V || (a && b)) :: updL a V (cs.map (rdW ws))
    rw [pre3 p hp, map_congrL (rdW w3) (rdW ws) cs (fun i hi => pre3 i (mem_lt ws.length cs hc.2 i hi))]

theorem ble_mono : forall (s z : Nat), Nat.ble (s + 1) z = true -> Nat.ble s z = true
  | 0, _, _ => rfl
  | _ + 1, 0, h => Bool.noConfusion h
  | s + 1, z + 1, h => ble_mono s z h

/-- Threshold list [z >= s + 1, ..., z >= s + h]. -/
def thrF (z : Nat) : Nat -> Nat -> List Bool
  | _, 0 => []
  | s, h + 1 => Nat.ble (s + 1) z :: thrF z (s + 1) h

/-- **One update with input a turns the thresholds of z into those of z + [a].** -/
theorem thr_upd (a : Bool) (z : Nat) : forall (h s : Nat),
    updL a (Nat.ble s z) (thrF z s h) = thrF (z + cond a 1 0) s h
  | 0, _ => rfl
  | h + 1, s => by
    show (Nat.ble (s + 1) z || (a && Nat.ble s z)) :: updL a (Nat.ble (s + 1) z) (thrF z (s + 1) h) =
      Nat.ble (s + 1) (z + cond a 1 0) :: thrF (z + cond a 1 0) (s + 1) h
    rw [thr_upd a z h (s + 1)]
    cases a with
    | false =>
      show (Nat.ble (s + 1) z || false) :: _ = Nat.ble (s + 1) z :: _
      cases Nat.ble (s + 1) z <;> rfl
    | true =>
      show (Nat.ble (s + 1) z || Nat.ble s z) :: _ = Nat.ble s z :: _
      cases e : Nat.ble (s + 1) z with
      | false => rfl
      | true => rw [ble_mono s z e]; rfl

theorem wf_step (n p : Nat) : forall (k : Nat) (q : Nat) (cs : List Nat), p < n + k -> q < n + k ->
    all_lt (n + k) cs -> WFC n k (stepG (n + k) p q cs)
  | _, _, [], _, _, _ => trivial
  | k, q, c :: cs, hp, hq, hc => by
    have e1 : n + (k + 1) = n + k + 1 := rfl
    have e2 : n + (k + 1 + 1) = n + k + 2 := rfl
    have e3 : n + k + 3 = n + (k + 3) := rfl
    show ((p < n + k /\ q < n + k) /\ ((c < n + (k + 1) /\ c < n + (k + 1)) /\
      ((n + k < n + (k + 1 + 1) /\ n + k + 1 < n + (k + 1 + 1)) /\ WFC n (k + 1 + 1 + 1) (stepG (n + k + 3) p c cs))))
    refine ⟨⟨hp, hq⟩, ⟨⟨Nat.lt_succ_of_lt hc.1, Nat.lt_succ_of_lt hc.1⟩, ⟨⟨Nat.lt_succ_of_le (Nat.le_succ _), Nat.lt_succ_self _⟩, ?_⟩⟩⟩
    rw [e3]
    exact wf_step n p (k + 3) c cs (Nat.lt_of_lt_of_le hp (Nat.le_add_right _ 3)) (Nat.lt_of_lt_of_le hc.1 (Nat.le_add_right _ 3))
      (all_lt_mono _ _ (Nat.le_add_right _ 3) cs hc.2)

theorem len_newC : forall (L : Nat) (cs : List Nat), (newC L cs).length = cs.length
  | _, [] => rfl
  | L, _ :: cs => by show (newC (L + 3) cs).length + 1 = cs.length + 1; rw [len_newC (L + 3) cs]

end Found.Pnp2598

#print axioms Found.Pnp2598.runN_app
#print axioms Found.Pnp2598.app_assoc'
#print axioms Found.Pnp2598.app_nil'
#print axioms Found.Pnp2598.runN_pre
#print axioms Found.Pnp2598.rdW_pre
#print axioms Found.Pnp2598.all_lt_mono
#print axioms Found.Pnp2598.len_stepG
#print axioms Found.Pnp2598.map_congr'
#print axioms Found.Pnp2598.map_congrL
#print axioms Found.Pnp2598.mem_lt
#print axioms Found.Pnp2598.run_step
#print axioms Found.Pnp2598.ble_mono
#print axioms Found.Pnp2598.thr_upd
#print axioms Found.Pnp2598.wf_step
#print axioms Found.Pnp2598.len_newC
