/-
  lib/acc/AccW5Par.lean — T46 shared library, P vs NP cell 5' (round 1521, S5 cell S5-a: the circuit half of the block
  self-reduction of W5-STCONN). In the layered MOD_6 model of LibAccDepGen (gate i of a layer (R, w, h) outputs
  h i (sum_{t<R} w i t * v t mod 6) from the values v of the layer below), r copies of one circuit side by side:
  copy j has its gates at K*j + g (g < K) and reads the layer below at Kp*j + t.
    parL, parC        one layer / a whole circuit (layers with their gate bounds K) in r parallel copies
    blk_sum           the core block sum: a parallel gate only sees its own copy's block of the layer below
    par_lay           a parallel layer computes the original layer on the shifted values
    upB               a circuit's output below lastK depends only on the inputs below its first gate bound
    par_up            the parallel circuit computes copy j's output at lastK*j + g from the inputs at Kp*j + t
    wl, par_wl        wires of a layer (nonzero weights) and of its r copies: r times as many
    up_app            a circuit followed by another computes the composition (depth adds)
  Lean 4 core only, hand proofs, no axioms.
-/
import lib.acc.AccDepGen
import lib.acc.AccPairColR
import lib.acc.AccDep3Fail
import lib.acc.AccBlkSum
namespace LibAccW5Par
set_option autoImplicit false
open LibMod (md dv)
open LibAccDep2Sep (gsum gsum_congr)
open LibAccDepGen (Lay lay up up_congr)

/-- r copies of one layer: gate K*j + g reads Kp*j + t (t < R) with weight w g t. -/
def wP (K Kp R : Nat) (w : Nat → Nat → Nat) (i t : Nat) : Nat :=
  cond (Nat.beq (dv Kp t) (dv K i)) (cond (Nat.blt (md Kp t) R) (w (md K i) (md Kp t)) 0) 0

def parL (r K Kp : Nat) : Lay → Lay
  | (R, w, h) => (Kp * r, wP K Kp R w, fun i s => h (md K i) s)

theorem gz (f : Nat → Nat) (hf : ∀ i, f i = 0) : ∀ N, gsum f N = 0
  | 0 => rfl
  | N + 1 => by show gsum f N + f N = 0; rw [gz f hf N, hf N]

theorem gc (c : Nat) : ∀ N, gsum (fun _ => c) N = N * c
  | 0 => (Nat.zero_mul c).symm
  | N + 1 => by show gsum (fun _ => c) N + c = (N + 1) * c; rw [gc c N, Nat.succ_mul]

theorem md_kj (K j g : Nat) (hg : g < K) : md K (K * j + g) = g := LibAccBlkSum.blk_md K j g hg
theorem dv_kj (K j g : Nat) (hg : g < K) : dv K (K * j + g) = j := LibAccBlkSum.blk_dv K j g hg

theorem beq_ne {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b with
  | false => rfl
  | true => exact absurd (LibMod.beq_true e) h

theorem blt_t {a b : Nat} (h : a < b) : Nat.blt a b = true := Nat.le_of_lt_succ (Nat.succ_le_succ h) |> fun _ => by
  show Nat.ble (a + 1) b = true
  exact Nat.le_of_lt_succ (Nat.succ_le_succ h) |> fun h2 => Nat.ble_eq_true_of_le h

theorem blt_f {a b : Nat} (h : b ≤ a) : Nat.blt a b = false := by
  cases e : Nat.blt a b with
  | false => rfl
  | true => exact absurd (Nat.le_of_ble_eq_true e) (Nat.not_le_of_lt (Nat.lt_succ_of_le h))

/-- **Core block sum.** F 0 _ = 0: a parallel gate only sees its own block. -/
theorem blk_sum (K Kp R r : Nat) (w : Nat → Nat → Nat) (F : Nat → Nat → Nat) (hF : ∀ t, F 0 t = 0)
    (_hKp : 0 < Kp) (hR : R ≤ Kp) (j g : Nat) (hj : j < r) (hg : g < K) :
    gsum (fun t => F (wP K Kp R w (K * j + g) t) t) (Kp * r) = gsum (fun t => F (w g t) (Kp * j + t)) R := by
  rw [LibAccPairColR.gsum_blocks]
  have hb : ∀ b t, t < Kp → F (wP K Kp R w (K * j + g) (Kp * b + t)) (Kp * b + t)
      = cond (Nat.beq b j) (cond (Nat.blt t R) (F (w g t) (Kp * j + t)) 0) 0 := by
    intro b t ht
    have e1 : md Kp (Kp * b + t) = t := md_kj Kp b t ht
    have e2 : dv Kp (Kp * b + t) = b := dv_kj Kp b t ht
    show F (cond (Nat.beq (dv Kp (Kp * b + t)) (dv K (K * j + g))) (cond (Nat.blt (md Kp (Kp * b + t)) R)
        (w (md K (K * j + g)) (md Kp (Kp * b + t))) 0) 0) (Kp * b + t) = _
    rw [e1, e2, dv_kj K j g hg, md_kj K j g hg]
    cases eb : Nat.beq b j with
    | false => exact hF _
    | true =>
      have bj : b = j := LibMod.beq_true eb
      rw [bj]
      cases Nat.blt t R with
      | false => exact hF _
      | true => rfl
  rw [LibAccPairColR.gsum_single _ j r (fun b _ hb0 => by
      show gsum (fun t => F (wP K Kp R w (K * j + g) (Kp * b + t)) (Kp * b + t)) Kp = 0
      rw [gsum_congr _ (fun _ => 0) Kp (fun t ht => by rw [hb b t ht, beq_ne hb0]; rfl)]
      exact gz _ (fun _ => rfl) Kp) hj]
  show gsum (fun t => F (wP K Kp R w (K * j + g) (Kp * j + t)) (Kp * j + t)) Kp = _
  rw [gsum_congr _ (fun t => cond (Nat.beq j j) (cond (Nat.blt t R) (F (w g t) (Kp * j + t)) 0) 0) Kp
    (fun t ht => hb j t ht), LibMod.beq_self j]
  match Nat.le.dest hR with
  | ⟨k, eK⟩ =>
  have hsp := LibAccDep3Fail.gsum_split (fun t => cond true (cond (Nat.blt t R) (F (w g t) (Kp * j + t)) 0) 0) R k
  rw [eK] at hsp
  rw [hsp]
  have z : gsum (fun i => cond true (cond (Nat.blt (R + i) R) (F (w g (R + i)) (Kp * j + (R + i))) 0) 0) k = 0 :=
    gz _ (fun i => by rw [blt_f (Nat.le_add_right R i)]; rfl) _
  rw [z, Nat.add_zero]
  exact gsum_congr _ _ R (fun t ht => by rw [blt_t ht]; rfl)

theorem par_lay (r K Kp R : Nat) (w h : Nat → Nat → Nat) (v : Nat → Nat) (hKp : 0 < Kp) (hR : R ≤ Kp)
    (j g : Nat) (hj : j < r) (hg : g < K) :
    lay (Kp * r) (wP K Kp R w) (fun i s => h (md K i) s) v (K * j + g) = lay R w h (fun t => v (Kp * j + t)) g := by
  show h (md K (K * j + g)) (md 6 (gsum (fun t => wP K Kp R w (K * j + g) t * v t) (Kp * r)))
    = h g (md 6 (gsum (fun t => w g t * v (Kp * j + t)) R))
  rw [md_kj K j g hg, blk_sum K Kp R r w (fun a t => a * v t) (fun t => Nat.zero_mul _) hKp hR j g hj hg]

/-- a block circuit: layers with their gate bounds. -/
def strip : List (Lay × Nat) → List Lay
  | [] => []
  | (l, _) :: L => l :: strip L

def lastK : Nat → List (Lay × Nat) → Nat
  | Kp, [] => Kp
  | _, (_, K) :: L => lastK K L

def okC : Nat → List (Lay × Nat) → Prop
  | Kp, [] => 0 < Kp
  | Kp, ((R, _, _), K) :: L => 0 < Kp ∧ R ≤ Kp ∧ okC K L

def parC (r : Nat) : Nat → List (Lay × Nat) → List Lay
  | _, [] => []
  | Kp, (l, K) :: L => parL r K Kp l :: parC r K L

theorem upB : ∀ (L : List (Lay × Nat)) (K : Nat) (v v' : Nat → Nat), okC K L → (∀ t, t < K → v t = v' t) →
    ∀ g, g < lastK K L → up (strip L) v g = up (strip L) v' g
  | [], _, _, _, _, e, g, hg => e g hg
  | ((R, w, h), K1) :: L, K, v, v', hok, e, g, _ => by
    show up (strip L) (lay R w h v) g = up (strip L) (lay R w h v') g
    exact up_congr (strip L) _ _ (fun i => by
      show h i (md 6 (gsum (fun t => w i t * v t) R)) = h i (md 6 (gsum (fun t => w i t * v' t) R))
      rw [gsum_congr (fun t => w i t * v t) (fun t => w i t * v' t) R
        (fun t ht => by rw [e t (Nat.lt_of_lt_of_le ht hok.2.1)])]) g

theorem par_up (r : Nat) : ∀ (L : List (Lay × Nat)) (Kp : Nat) (v : Nat → Nat), okC Kp L →
    ∀ j g, j < r → g < lastK Kp L →
    up (parC r Kp L) v (lastK Kp L * j + g) = up (strip L) (fun t => v (Kp * j + t)) g
  | [], _, _, _, _, _, _, _ => rfl
  | ((R, w, h), K) :: L, Kp, v, hok, j, g, hj, hg => by
    show up (parC r K L) (lay (Kp * r) (wP K Kp R w) (fun i s => h (md K i) s) v) (lastK K L * j + g)
      = up (strip L) (lay R w h (fun t => v (Kp * j + t))) g
    rw [par_up r L K _ hok.2.2 j g hj hg]
    have hK : 0 < K := by
      cases L with
      | nil => exact hok.2.2
      | cons a L' => exact hok.2.2.1
    exact upB L K _ _ hok.2.2 (fun t ht => par_lay r K Kp R w h v hok.1 hok.2.1 j t hj ht) g hg

/-- wires of a layer with K gates: the nonzero weights read. -/
def nz (a : Nat) : Nat := cond (Nat.beq a 0) 0 1

def wl (K : Nat) : Lay → Nat
  | (R, w, _) => gsum (fun i => gsum (fun t => nz (w i t)) R) K

theorem par_wl (r K Kp R : Nat) (w h : Nat → Nat → Nat) (hKp : 0 < Kp) (hR : R ≤ Kp) :
    wl (K * r) (parL r K Kp (R, w, h)) = r * wl K (R, w, h) := by
  show gsum (fun i => gsum (fun t => nz (wP K Kp R w i t)) (Kp * r)) (K * r) = r * gsum (fun i => gsum (fun t => nz (w i t)) R) K
  rw [LibAccPairColR.gsum_blocks]
  have e : ∀ b, b < r → gsum (fun t => gsum (fun t1 => nz (wP K Kp R w (K * b + t) t1)) (Kp * r)) K
      = gsum (fun i => gsum (fun t => nz (w i t)) R) K := fun b hb =>
    gsum_congr _ _ K (fun g hg => blk_sum K Kp R r w (fun a _ => nz a) (fun _ => rfl) hKp hR b g hb hg)
  rw [gsum_congr _ (fun _ => gsum (fun i => gsum (fun t => nz (w i t)) R) K) r e]
  rw [gc]

theorem up_app : ∀ (A B : List Lay) (v : Nat → Nat) (i : Nat), up (A ++ B) v i = up B (up A v) i
  | [], _, _, _ => rfl
  | (R, w, h) :: A, B, v, i => up_app A B (lay R w h v) i

end LibAccW5Par

#print axioms LibAccW5Par.gz
#print axioms LibAccW5Par.gc
#print axioms LibAccW5Par.md_kj
#print axioms LibAccW5Par.dv_kj
#print axioms LibAccW5Par.beq_ne
#print axioms LibAccW5Par.blt_t
#print axioms LibAccW5Par.blt_f
#print axioms LibAccW5Par.blk_sum
#print axioms LibAccW5Par.par_lay
#print axioms LibAccW5Par.upB
#print axioms LibAccW5Par.par_up
#print axioms LibAccW5Par.par_wl
#print axioms LibAccW5Par.up_app
