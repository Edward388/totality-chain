import lib.acc.AccDegGate
/-
  lib/acc/AccDegCirc.lean — T46 shared library, P vs NP cell 5' (round 431, exact degree mod 3, part 4). A pure
  MOD_3 circuit: layers (R, w, h), gate i of a layer outputs h i (sum_{t<R} w i t * v t mod 3) from the gates v below
  (lay3, up3); the inputs are the bits (var). circ_deg: if every gate below has degree ≤ k, every gate after the
  layers L has degree ≤ db k L, where db doubles k once per layer; db_pow: db k L = k * 2^|L|. So a depth-d pure
  MOD_3 circuit on input bits has degree ≤ 2^d mod 3 (mod3_deg).
    resp_lay3, deg_lay3, circ_deg, db_pow, resp_var, mod3_deg
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccDegCirc
open LibMod (md)
open LibAccDep2Sep (gsum)
open LibAccDeg3 (Deg Resp)
open LibAccDegGate (resp_gsum sum_deg gate_deg var var_deg)

abbrev Lay3 := Nat × (Nat → Nat → Nat) × (Nat → Nat → Nat)

def lay3 (R : Nat) (w h : Nat → Nat → Nat) (v : Nat → (Nat → Bool) → Nat) : Nat → (Nat → Bool) → Nat :=
  fun i x => h i (md 3 (gsum (fun t => w i t * v t x) R))

def up3 : List Lay3 → (Nat → (Nat → Bool) → Nat) → Nat → (Nat → Bool) → Nat
  | [], v => v
  | (R, w, h) :: L, v => up3 L (lay3 R w h v)

def db : Nat → List Lay3 → Nat
  | k, [] => k
  | k, _ :: L => db (k + k) L

theorem resp_lay3 (R : Nat) (w h : Nat → Nat → Nat) (v : Nat → (Nat → Bool) → Nat) (hv : ∀ t, Resp (v t)) (i : Nat) :
    Resp (lay3 R w h v i) := fun x y e => by
  show h i (md 3 (gsum (fun t => w i t * v t x) R)) = h i (md 3 (gsum (fun t => w i t * v t y) R))
  have q : gsum (fun t => w i t * v t x) R = gsum (fun t => w i t * v t y) R := resp_gsum (w i) v hv R x y e
  rw [q]

theorem deg_lay3 (k R : Nat) (w h : Nat → Nat → Nat) (v : Nat → (Nat → Bool) → Nat) (hv : ∀ t, Resp (v t))
    (dv : ∀ t, Deg k (v t)) (i : Nat) : Deg (k + k) (lay3 R w h v i) :=
  gate_deg k (h i) _ (resp_gsum (w i) v hv R) (sum_deg k (w i) v dv R)

/-- **Degree after the layers.** -/
theorem circ_deg : ∀ (L : List Lay3) (v : Nat → (Nat → Bool) → Nat) (k : Nat), (∀ t, Resp (v t)) → (∀ t, Deg k (v t)) →
    ∀ i, Resp (up3 L v i) ∧ Deg (db k L) (up3 L v i)
  | [], _, _, hv, dv => fun i => ⟨hv i, dv i⟩
  | (R, w, h) :: L, v, k, hv, dv =>
    circ_deg L (lay3 R w h v) (k + k) (resp_lay3 R w h v hv) (deg_lay3 k R w h v hv dv)

theorem db_pow : ∀ (L : List Lay3) (k : Nat), db k L = k * 2 ^ L.length
  | [], k => (Nat.mul_one k).symm
  | _ :: L, k => by
    show db (k + k) L = k * 2 ^ (L.length + 1)
    rw [db_pow L (k + k)]
    show (k + k) * 2 ^ L.length = k * (2 ^ L.length * 2)
    generalize 2 ^ L.length = p
    lib_nat

theorem resp_var (j : Nat) : Resp (var j) := fun x y e => by
  show cond (x j) 1 0 = cond (y j) 1 0
  rw [e j]

/-- **A depth-d pure MOD_3 circuit has degree ≤ 2^d mod 3.** -/
theorem mod3_deg (L : List Lay3) (i : Nat) : Deg (2 ^ L.length) (up3 L var i) := by
  have := (circ_deg L var 1 resp_var var_deg i).2
  rw [db_pow, Nat.one_mul] at this
  exact this

end LibAccDegCirc

#print axioms LibAccDegCirc.resp_lay3
#print axioms LibAccDegCirc.deg_lay3
#print axioms LibAccDegCirc.circ_deg
#print axioms LibAccDegCirc.db_pow
#print axioms LibAccDegCirc.resp_var
#print axioms LibAccDegCirc.mod3_deg
