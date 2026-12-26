/-
  T330 piece 2708. found/Pnp2708 -- H67 path (i), piece K6f-12: one selection step on wires.
  Pnp2636.aminA keeps the current best b against a candidate y when A b <= A y. On the circuit the best has unary
  count wires ub (j <= M) and point bits pb (i < k); the candidate has unary count wires uy and constant bits yb.
  stepC appends after K wires: the comparison leF (Pnp2707) as wire K, then M + 1 count wires and k point wires,
  each a multiplexer muxF on wire K. The new wires carry the chosen candidate: wire K says cb <= cy, wire
  K + 1 + j says Nat.ble j (cond (cb <= cy) cb cy), wire K + 1 + (M + 1) + i is the chosen point bit (step_val).
  The step costs at most 3 M + 1 + 4 (M + 1 + k) (size_step).
    * muxF, ev_muxF, stepC, len_stepC, rb_mux, step_val, size_step.
  CIC dependence: none.
-/
import found.Pnp2707
namespace Found.Pnp2708
set_option autoImplicit false
open Found.Pnp314 (FmV evV gatesV)
open Found.Pnp679 (Circ rdW rdV accC evalC sizeC)
open Found.Pnp2512 (mapL)
open Found.Pnp2696 (V RB)
open Found.Pnp2702 (upto)
open Found.Pnp2707 (leF)

/-- cond s a b as a formula. -/
def muxF (s a b : V) : V := FmV.or (FmV.and s a) (FmV.and (FmV.neg s) b)

theorem ev_muxF (e : Sum Nat Nat -> Bool) (s a b : V) : evV e (muxF s a b) = cond (evV e s) (evV e a) (evV e b) := by
  show (evV e s && evV e a || (!evV e s && evV e b)) = _
  cases evV e s <;> cases evV e a <;> cases evV e b <;> rfl

/-- The selection step after K wires. -/
def stepC (K M k : Nat) (ub uy pb : Nat -> V) (yb : Nat -> Bool) : Circ :=
  [leF ub uy M] ++ (mapL (fun j => muxF (FmV.var (.inr K)) (ub j) (uy j)) (upto (M + 1)) ++
    mapL (fun i => muxF (FmV.var (.inr K)) (pb i) (FmV.cst (yb i))) (upto k))

theorem rb_muxF (K : Nat) (s a b : V) (hs : RB K s) (ha : RB K a) (hb : RB K b) : RB K (muxF s a b) :=
  ⟨⟨hs, ha⟩, ⟨hs, hb⟩⟩

theorem rb_mux (K : Nat) (f : Nat -> V) (hf : forall i, RB K (f i)) :
    forall n g, List.Mem g (mapL f (upto n)) -> RB K g
  | 0, _, h => nomatch h
  | n + 1, g, h => by
    have h' : List.Mem g (mapL f (upto n) ++ [f n]) := by
      have := h; unfold upto at this; rw [Found.Pnp2694.mapL_app] at this; exact this
    cases Found.Pnp2691.mem_app_inv _ _ _ h' with
    | inl hl => exact rb_mux K f hf n g hl
    | inr hr => cases hr with
      | head => exact hf n
      | tail _ h'' => exact nomatch h''

theorem mapL_comp' {A : Type} (e : V -> Bool) (f : A -> V) : forall l : List A, mapL e (mapL f l) = mapL (fun a => e (f a)) l
  | [] => rfl
  | _ :: l => congrArg (_ :: ·) (mapL_comp' e f l)

/-- **The selection step's wires.** -/
theorem step_val (x : Nat -> Bool) (vs : List Bool) (K M k : Nat) (hK : vs.length = K) (ub uy pb : Nat -> V)
    (yb : Nat -> Bool) (cb cy : Nat) (hM : cb ≤ M)
    (hrb : forall j, RB K (ub j)) (hry : forall j, RB K (uy j)) (hrp : forall i, RB K (pb i))
    (hb : forall j, evV (rdV x vs) (ub j) = Nat.ble j cb) (hy : forall j, evV (rdV x vs) (uy j) = Nat.ble j cy) :
    (Exists fun rest => accC x vs (stepC K M k ub uy pb yb) = vs ++ rest) /\
    rdW (accC x vs (stepC K M k ub uy pb yb)) K = Nat.ble cb cy /\
    (forall j, j < M + 1 -> rdW (accC x vs (stepC K M k ub uy pb yb)) (K + 1 + j) = Nat.ble j (cond (Nat.ble cb cy) cb cy)) /\
    (forall i, i < k -> rdW (accC x vs (stepC K M k ub uy pb yb)) (K + 1 + (M + 1) + i) =
      cond (Nat.ble cb cy) (evV (rdV x vs) (pb i)) (yb i)) := by
  unfold stepC
  rw [Found.Pnp679.accC_app]
  have h1 : accC x vs [leF ub uy M] = vs ++ [Nat.ble cb cy] := by
    show accC x (vs ++ [evV (rdV x vs) (leF ub uy M)]) [] = _
    rw [Found.Pnp2707.leF_val (rdV x vs) ub uy cb cy M hM hb hy]
    rfl
  rw [h1]
  have hl1 : (vs ++ [Nat.ble cb cy]).length = K + 1 := by rw [Found.Pnp2621.len_app', hK]; rfl
  have hK1 : K ≤ (vs ++ [Nat.ble cb cy]).length := by rw [hl1]; exact Nat.le_succ K
  have hvK : RB (vs ++ [Nat.ble cb cy]).length (FmV.var (.inr K) : V) := by
    show K < (vs ++ [Nat.ble cb cy]).length
    rw [hl1]; exact Nat.lt_succ_self K
  have hall : forall g, List.Mem g (mapL (fun j => muxF (FmV.var (.inr K)) (ub j) (uy j)) (upto (M + 1)) ++
      mapL (fun i => muxF (FmV.var (.inr K)) (pb i) (FmV.cst (yb i))) (upto k)) -> RB (vs ++ [Nat.ble cb cy]).length g := by
    intro g hg
    cases Found.Pnp2691.mem_app_inv _ _ _ hg with
    | inl hl =>
      exact rb_mux _ (fun j => muxF (FmV.var (.inr K)) (ub j) (uy j)) (fun j => rb_muxF _ _ _ _ hvK
        (Found.Pnp2696.rb_ext K _ hK1 _ (hrb j)) (Found.Pnp2696.rb_ext K _ hK1 _ (hry j))) (M + 1) g hl
    | inr hr =>
      exact rb_mux _ (fun i => muxF (FmV.var (.inr K)) (pb i) (FmV.cst (yb i))) (fun i => rb_muxF _ _ _ _ hvK
        (Found.Pnp2696.rb_ext K _ hK1 _ (hrp i)) True.intro) k g hr
  rw [Found.Pnp2696.acc_flat x _ _ hall, Found.Pnp2694.mapL_app, mapL_comp', mapL_comp']
  have hS : forall f : V, RB K f -> evV (rdV x (vs ++ [Nat.ble cb cy])) f = evV (rdV x vs) f := fun f hf =>
    Found.Pnp2696.ev_ext x vs [Nat.ble cb cy] f (by rw [hK]; exact hf)
  have hsel : evV (rdV x (vs ++ [Nat.ble cb cy])) (FmV.var (.inr K) : V) = Nat.ble cb cy := by
    show rdW (vs ++ [Nat.ble cb cy]) K = _
    rw [<- hK]; exact Found.Pnp2596.rdW_app_len vs _
  have hlenA : (mapL (fun j => evV (rdV x (vs ++ [Nat.ble cb cy])) (muxF (FmV.var (.inr K)) (ub j) (uy j))) (upto (M + 1))).length = M + 1 :=
    Found.Pnp2702.len_mapL_upto _ _
  refine ⟨⟨[Nat.ble cb cy] ++ _, by rw [Found.Owf140.app_assoc']⟩, ?_, ?_, ?_⟩
  · rw [Found.Pnp679.nthW_app _ _ _ (by rw [hl1]; exact Nat.lt_succ_self K), <- hK]
    exact Found.Pnp2596.rdW_app_len vs _
  · intro j hj
    rw [<- hl1, Found.Pnp2317.rdW_app_len, Found.Pnp679.nthW_app _ _ _ (by rw [hlenA]; exact hj),
      Found.Pnp2702.rdW_upto _ (M + 1) j hj, ev_muxF, hsel, hS _ (hrb j), hS _ (hry j), hb, hy]
    cases Nat.ble cb cy <;> rfl
  · intro i hi
    generalize hA : mapL (fun j => evV (rdV x (vs ++ [Nat.ble cb cy])) (muxF (FmV.var (.inr K)) (ub j) (uy j))) (upto (M + 1)) = A at hlenA ⊢
    have e : K + 1 + (M + 1) + i = (vs ++ [Nat.ble cb cy]).length + (A.length + i) := by rw [hl1, hlenA, Nat.add_assoc]
    rw [e, Found.Pnp2317.rdW_app_len, Found.Pnp2317.rdW_app_len, Found.Pnp2702.rdW_upto _ k i hi, ev_muxF, hsel,
      hS _ (hrp i)]
    rfl

theorem size_mux (f : Nat -> V) (c : Nat) (hf : forall i, gatesV (f i) + 1 ≤ c) : forall n, sizeC (mapL f (upto n)) ≤ c * n
  | 0 => Nat.zero_le _
  | n + 1 => by
    show sizeC (mapL f (upto n ++ [n])) ≤ c * (n + 1)
    rw [Found.Pnp2694.mapL_app, Found.Pnp2693.size_app]
    have e : c * (n + 1) = c * n + c := by lib_nat
    rw [e]
    exact Nat.add_le_add (size_mux f c hf n) (by show gatesV (f n) + 1 + 0 ≤ c; rw [Nat.add_zero]; exact hf n)

/-- **The step's size.** -/
theorem size_step (K M k : Nat) (ub uy pb : Nat -> V) (yb : Nat -> Bool) (hb : forall j, gatesV (ub j) = 0)
    (hy : forall j, gatesV (uy j) = 0) (hp : forall i, gatesV (pb i) = 0) :
    sizeC (stepC K M k ub uy pb yb) ≤ 3 * M + 1 + (4 * (M + 1) + 4 * k) := by
  unfold stepC
  rw [Found.Pnp2693.size_app, Found.Pnp2693.size_app]
  apply Nat.add_le_add
  · show gatesV (leF ub uy M) + 1 + 0 ≤ 3 * M + 1
    rw [Nat.add_zero]
    exact Nat.add_le_add_right (Found.Pnp2707.gates_leF ub uy hb hy M) 1
  · apply Nat.add_le_add
    · exact size_mux _ 4 (fun j => by
        show gatesV (FmV.var (.inr K) : V) + gatesV (ub j) + 1 + (gatesV (FmV.var (.inr K) : V) + gatesV (uy j) + 1) + 1 + 1 ≤ 4
        rw [hb, hy]; exact Nat.le_refl 4) (M + 1)
    · exact size_mux _ 4 (fun i => by
        show gatesV (FmV.var (.inr K) : V) + gatesV (pb i) + 1 + (gatesV (FmV.var (.inr K) : V) + gatesV (FmV.cst (yb i) : V) + 1) + 1 + 1 ≤ 4
        rw [hp]; exact Nat.le_refl 4) k

end Found.Pnp2708

#print axioms Found.Pnp2708.ev_muxF
#print axioms Found.Pnp2708.rb_muxF
#print axioms Found.Pnp2708.rb_mux
#print axioms Found.Pnp2708.mapL_comp'
#print axioms Found.Pnp2708.step_val
#print axioms Found.Pnp2708.size_mux
#print axioms Found.Pnp2708.size_step
