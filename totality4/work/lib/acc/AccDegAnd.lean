import lib.acc.AccParDeg
/-
  lib/acc/AccDegAnd.lean — T46 shared library, P vs NP cell 5' (round 433, exact degree mod 3, part 6: AND gates).
  An AND gate of fan-in A is the product of its A children (prd), so it multiplies the degree by at most A (deg_prd).
  Mixed circuits: each layer is either MOD_3 gates (R, w, h) or AND gates of fan-in A with children idx i s (LayM,
  upM). The degree after the layers is at most dbM 1 L, where a MOD_3 layer doubles the bound and an AND layer
  multiplies it by A (circM_deg). So if a gate of a mixed MOD_3/AND circuit computes parity of n bits mod 3, then
  n ≤ dbM 1 L (mixed_parity); with c MOD_3 layers and AND fan-ins A_1, ..., this is n ≤ 2^c * A_1 * ... .
    resp_prd, deg_prd, resp_layM, circM_deg, mixed_parity
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccDegAnd
open LibMod (md md_of_lt md_lt)
open LibAccDep2Sep (gsum)
open LibAccDeg3 (Deg Resp deg_congr deg_const)
open LibAccDegMul (resp_mul deg_mul)
open LibAccDegGate (deg_up var var_deg)
open LibAccDegCirc (lay3 resp_lay3 deg_lay3 resp_var)
open LibAccParDeg (par par_le1 par_not_deg)

/-- product of A children. -/
def prd (idx : Nat → Nat) (v : Nat → (Nat → Bool) → Nat) : Nat → (Nat → Bool) → Nat
  | 0, _ => 1
  | A + 1, x => prd idx v A x * v (idx A) x

theorem resp_prd (idx : Nat → Nat) (v : Nat → (Nat → Bool) → Nat) (hv : ∀ t, Resp (v t)) : ∀ A, Resp (prd idx v A)
  | 0 => fun _ _ _ => rfl
  | A + 1 => fun x y e => by
    show prd idx v A x * v (idx A) x = prd idx v A y * v (idx A) y
    rw [resp_prd idx v hv A x y e, hv (idx A) x y e]

/-- **An AND of fan-in A multiplies the degree by A.** -/
theorem deg_prd (k : Nat) (idx : Nat → Nat) (v : Nat → (Nat → Bool) → Nat) (hv : ∀ t, Resp (v t)) (dv : ∀ t, Deg k (v t)) :
    ∀ A, Deg (k * A) (prd idx v A)
  | 0 => deg_const 1 0
  | A + 1 => deg_mul (k * A + k) (k * A) k _ _ rfl (resp_prd idx v hv A) (hv (idx A)) (deg_prd k idx v hv dv A) (dv (idx A))

/-- a layer: MOD_3 gates or AND gates. -/
inductive LayM where
  | m (R : Nat) (w h : Nat → Nat → Nat) : LayM
  | a (A : Nat) (idx : Nat → Nat → Nat) : LayM

def layM : LayM → (Nat → (Nat → Bool) → Nat) → Nat → (Nat → Bool) → Nat
  | .m R w h, v => lay3 R w h v
  | .a A idx, v => fun i => prd (idx i) v A

def upM : List LayM → (Nat → (Nat → Bool) → Nat) → Nat → (Nat → Bool) → Nat
  | [], v => v
  | g :: L, v => upM L (layM g v)

def dbM : Nat → List LayM → Nat
  | k, [] => k
  | k, .m _ _ _ :: L => dbM (k + k) L
  | k, .a A _ :: L => dbM (k * A) L

theorem resp_layM (g : LayM) (v : Nat → (Nat → Bool) → Nat) (hv : ∀ t, Resp (v t)) (i : Nat) : Resp (layM g v i) :=
  match g with
  | .m R w h => resp_lay3 R w h v hv i
  | .a A idx => resp_prd (idx i) v hv A

/-- **Degree after mixed layers.** -/
theorem circM_deg : ∀ (L : List LayM) (v : Nat → (Nat → Bool) → Nat) (k : Nat), (∀ t, Resp (v t)) → (∀ t, Deg k (v t)) →
    ∀ i, Resp (upM L v i) ∧ Deg (dbM k L) (upM L v i)
  | [], _, _, hv, dv => fun i => ⟨hv i, dv i⟩
  | .m R w h :: L, v, k, hv, dv =>
    circM_deg L (lay3 R w h v) (k + k) (resp_lay3 R w h v hv) (deg_lay3 k R w h v hv dv)
  | .a A idx :: L, v, k, hv, dv =>
    circM_deg L (fun i => prd (idx i) v A) (k * A) (fun i => resp_prd (idx i) v hv A) (fun i => deg_prd k (idx i) v hv dv A)

/-- **Mixed MOD_3/AND circuits computing parity: n ≤ dbM 1 L.** -/
theorem mixed_parity (L : List LayM) (i n : Nat) (hc : ∀ x, md 3 (upM L var i x) = par n x) : n ≤ dbM 1 L := by
  match Nat.lt_or_ge (dbM 1 L) n with
  | .inr g => exact g
  | .inl l =>
    match Nat.le.dest l with
    | ⟨e, he⟩ =>
      have hd := deg_up _ _ (circM_deg L var 1 resp_var var_deg i).2 e
      have hp : Deg (dbM 1 L + e) (par n) :=
        deg_congr _ (upM L var i) (par n) (fun x => by
          rw [hc x, md_of_lt (by decide : 0 < 3) (Nat.lt_of_le_of_lt (par_le1 n x) (by decide : 1 < 3))]) hd
      rw [← he, Nat.succ_add] at hp
      exact (par_not_deg _ hp).elim

end LibAccDegAnd

#print axioms LibAccDegAnd.resp_prd
#print axioms LibAccDegAnd.deg_prd
#print axioms LibAccDegAnd.resp_layM
#print axioms LibAccDegAnd.circM_deg
#print axioms LibAccDegAnd.mixed_parity
