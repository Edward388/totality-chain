/-
  T330 piece 2596. found/Pnp2596 -- H67 path (i), piece K3a: relocating a NAND circuit inside a larger wire list.
  To turn the k voters of Pnp2594 into one NAND circuit (OPS 2018 Lemma 23, original checked) the circuits must be
  run one after another in one wire list. mapC rho m m' C relocates the gates of C: a reference i to an old wire goes
  to rho i, and the gate at old position m + t goes to new position m' + t (upd). If rho is faithful (Agr: wire rho i
  of the new list carries wire i of the old list) and C is well formed, running the relocated gates keeps the map
  faithful (run_map); so every wire of C, in particular its output, is read off the new list (run_out).
    * rdW_app_lt, rdW_app_len, len_app1, upd, mapC, finR, Agr, Bnd, agr_step, bnd_step, wfc_shift, len_runN,
      len_mapC, run_map, run_out.
  CIC dependence: none.
-/
import found.Pnp2512
namespace Found.Pnp2596
set_option autoImplicit false
open Found.Pnp679 (rdW)
open Found.Pnp2512 (NG runN WFC)

theorem rdW_app_lt : forall (vs ws : List Bool) (i : Nat), i < vs.length -> rdW (vs ++ ws) i = rdW vs i
  | [], _, i, h => absurd h (Nat.not_lt_zero i)
  | _ :: _, _, 0, _ => rfl
  | _ :: vs, ws, i + 1, h => rdW_app_lt vs ws i (Nat.lt_of_succ_lt_succ h)

theorem rdW_app_len : forall (vs : List Bool) (b : Bool), rdW (vs ++ [b]) vs.length = b
  | [], _ => rfl
  | _ :: vs, b => rdW_app_len vs b

theorem len_app1 : forall (vs : List Bool) (b : Bool), (vs ++ [b]).length = vs.length + 1
  | [], _ => rfl
  | _ :: vs, b => by show (vs ++ [b]).length + 1 = vs.length + 1 + 1; rw [len_app1 vs b]

def upd (rho : Nat -> Nat) (m m' : Nat) : Nat -> Nat := fun i => cond (Nat.beq i m) m' (rho i)

/-- Relocate gates: old wires through rho, the gate at old position m goes to new position m'. -/
def mapC (rho : Nat -> Nat) (m m' : Nat) : List NG -> List NG
  | [] => []
  | g :: C => (rho g.1, rho g.2) :: mapC (upd rho m m') (m + 1) (m' + 1) C

def finR (rho : Nat -> Nat) (m m' : Nat) : List NG -> Nat -> Nat
  | [] => rho
  | _ :: C => finR (upd rho m m') (m + 1) (m' + 1) C

def Agr (vs vs' : List Bool) (rho : Nat -> Nat) : Prop := forall i, i < vs.length -> rdW vs' (rho i) = rdW vs i
def Bnd (m m' : Nat) (rho : Nat -> Nat) : Prop := forall i, i < m -> rho i < m'

theorem bnd_step (m m' : Nat) (rho : Nat -> Nat) (hb : Bnd m m' rho) : Bnd (m + 1) (m' + 1) (upd rho m m') := by
  intro i hi
  show cond (Nat.beq i m) m' (rho i) < m' + 1
  cases e : Nat.beq i m with
  | true => exact Nat.lt_succ_self m'
  | false =>
    exact Nat.lt_succ_of_lt (hb i (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) (Nat.ne_of_beq_eq_false e)))

theorem agr_step (vs vs' : List Bool) (rho : Nat -> Nat) (b : Bool) (hb : Bnd vs.length vs'.length rho)
    (ha : Agr vs vs' rho) : Agr (vs ++ [b]) (vs' ++ [b]) (upd rho vs.length vs'.length) := by
  intro i hi
  rw [len_app1] at hi
  show rdW (vs' ++ [b]) (cond (Nat.beq i vs.length) vs'.length (rho i)) = rdW (vs ++ [b]) i
  cases e : Nat.beq i vs.length with
  | true =>
    have ei : i = vs.length := Nat.eq_of_beq_eq_true e
    show rdW (vs' ++ [b]) vs'.length = _
    rw [rdW_app_len, ei, rdW_app_len]
  | false =>
    have hl : i < vs.length := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) (Nat.ne_of_beq_eq_false e)
    show rdW (vs' ++ [b]) (rho i) = _
    rw [rdW_app_lt vs' [b] (rho i) (hb i hl), rdW_app_lt vs [b] i hl]
    exact ha i hl

theorem wfc_shift (n : Nat) : forall (j : Nat) (C : List NG), WFC n (j + 1) C -> WFC (n + 1) j C
  | _, [], _ => trivial
  | j, g :: C, h => by
    have e : n + (j + 1) = n + 1 + j := by lib_nat
    refine ⟨?_, wfc_shift n (j + 1) C h.2⟩
    have h1 := h.1
    rw [e] at h1; exact h1

theorem len_runN : forall (C : List NG) (vs : List Bool), (runN vs C).length = vs.length + C.length
  | [], _ => rfl
  | g :: C, vs => by
    show (runN (vs ++ [_]) C).length = vs.length + (C.length + 1)
    rw [len_runN C, len_app1]; lib_nat

theorem len_mapC (rho : Nat -> Nat) : forall (m m' : Nat) (C : List NG), (mapC rho m m' C).length = C.length
  | _, _, [] => rfl
  | m, m', _ :: C => by
    show (mapC (upd rho m m') (m + 1) (m' + 1) C).length + 1 = C.length + 1
    rw [len_mapC (upd rho m m') (m + 1) (m' + 1) C]

/-- **Running relocated gates keeps the wire map faithful.** -/
theorem run_map : forall (C : List NG) (vs vs' : List Bool) (rho : Nat -> Nat),
    WFC vs.length 0 C -> Bnd vs.length vs'.length rho -> Agr vs vs' rho ->
    Agr (runN vs C) (runN vs' (mapC rho vs.length vs'.length C)) (finR rho vs.length vs'.length C) /\
      Bnd (runN vs C).length (runN vs' (mapC rho vs.length vs'.length C)).length (finR rho vs.length vs'.length C)
  | [], _, _, _, _, hb, ha => ⟨ha, hb⟩
  | g :: C, vs, vs', rho, hw, hb, ha => by
    have g1 : rdW vs' (rho g.1) = rdW vs g.1 := ha g.1 hw.1.1
    have g2 : rdW vs' (rho g.2) = rdW vs g.2 := ha g.2 hw.1.2
    show Agr (runN (vs ++ [!(rdW vs g.1 && rdW vs g.2)]) C)
        (runN (vs' ++ [!(rdW vs' (rho g.1) && rdW vs' (rho g.2))]) (mapC (upd rho vs.length vs'.length) (vs.length + 1) (vs'.length + 1) C))
        (finR (upd rho vs.length vs'.length) (vs.length + 1) (vs'.length + 1) C) /\
      Bnd (runN (vs ++ [!(rdW vs g.1 && rdW vs g.2)]) C).length
        (runN (vs' ++ [!(rdW vs' (rho g.1) && rdW vs' (rho g.2))]) (mapC (upd rho vs.length vs'.length) (vs.length + 1) (vs'.length + 1) C)).length
        (finR (upd rho vs.length vs'.length) (vs.length + 1) (vs'.length + 1) C)
    rw [g1, g2]
    have l1 := len_app1 vs (!(rdW vs g.1 && rdW vs g.2))
    have l2 := len_app1 vs' (!(rdW vs g.1 && rdW vs g.2))
    have r := run_map C (vs ++ [!(rdW vs g.1 && rdW vs g.2)]) (vs' ++ [!(rdW vs g.1 && rdW vs g.2)])
      (upd rho vs.length vs'.length)
      (by rw [l1]; exact wfc_shift vs.length 0 C hw.2)
      (by rw [l1, l2]; exact bnd_step _ _ rho hb)
      (agr_step vs vs' rho _ hb ha)
    rw [l1, l2] at r
    exact r

/-- **The output wire o of C is read off the relocated run.** -/
theorem run_out (C : List NG) (vs vs' : List Bool) (rho : Nat -> Nat) (hw : WFC vs.length 0 C)
    (hb : Bnd vs.length vs'.length rho) (ha : Agr vs vs' rho) (o : Nat) (ho : o < vs.length + C.length) :
    rdW (runN vs' (mapC rho vs.length vs'.length C)) (finR rho vs.length vs'.length C o) = rdW (runN vs C) o :=
  (run_map C vs vs' rho hw hb ha).1 o (by rw [len_runN]; exact ho)

end Found.Pnp2596

#print axioms Found.Pnp2596.rdW_app_lt
#print axioms Found.Pnp2596.rdW_app_len
#print axioms Found.Pnp2596.len_app1
#print axioms Found.Pnp2596.bnd_step
#print axioms Found.Pnp2596.agr_step
#print axioms Found.Pnp2596.wfc_shift
#print axioms Found.Pnp2596.len_runN
#print axioms Found.Pnp2596.len_mapC
#print axioms Found.Pnp2596.run_map
#print axioms Found.Pnp2596.run_out
