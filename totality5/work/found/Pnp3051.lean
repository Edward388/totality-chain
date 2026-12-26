/-
  T330 piece 3051. found/Pnp3051 -- H67 route (i), MagU piece MU3a: an explicit code bound for a candidate list.
  An answer list of length at most M has a code of length at most M (8 + 8 + 2) + 2 (bits_code, from vcL_le and
  cvB_le of Pnp2999); a candidate (answers, point) with point code at most P then has a code at most
  BP M P = (B + B + 2) + P, B = M (8 + 8 + 2) + 2 (pair_code); a list of at most K candidates has a code at most
  candW K M P = K (BP + BP + 2) + 2 (list_code). So such a list satisfies CQ (candW K M P) and LenOk M (cq_cands), the
  hypotheses of vb_roundT / cf_roundT (Pnp3045, Pnp3047) with an explicit W.
    * bits_code, BP, pair_code, allLe_mem, candW, list_code, cq_cands.
  CIC dependence: none.
-/
import found.Pnp3049
namespace Found.Pnp3051
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2999 (cvB_le AllLe allLe_of vcL_le)
open Found.Pnp3041 (CQ)
open Found.Pnp3045 (LenOk)
open Found.Pnp3049 (cons_len cq_of_code lenOk_of)

theorem bits_code (M : Nat) (a : List Bool) (h : a.length <= M) :
    (cV (vc (.list .bool) a)).length <= M * (8 + 8 + 2) + 2 :=
  Nat.le_trans (vcL_le vcB 8 a (allLe_of vcB 8 cvB_le a)) (Nat.add_le_add_right (Nat.mul_le_mul_right (8 + 8 + 2) h) 2)

def BP (M P : Nat) : Nat := ((M * (8 + 8 + 2) + 2) + (M * (8 + 8 + 2) + 2) + 2) + P

variable {T : Ty}

theorem pair_code (M P : Nat) (a : List Bool) (q : Ty.D T) (ha : a.length <= M) (hq : (cV (vc T q)).length <= P) :
    (cV (vc (.prod (.list .bool) T) (a, q))).length <= BP M P := by
  show (cV (.cons (vc (.list .bool) a) (vc T q))).length <= _
  rw [cons_len]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add (bits_code M a ha) (bits_code M a ha)) 2) hq

theorem allLe_mem (E : Nat) : forall u : List (List Bool × Ty.D T),
    (forall p, List.Mem p u -> (cV (vc (.prod (.list .bool) T) p)).length <= E) -> AllLe (vc (.prod (.list .bool) T)) E u
  | [], _ => True.intro
  | p :: u, h => ⟨h p (.head _), allLe_mem E u (fun x hx => h x (.tail _ hx))⟩

def candW (K M P : Nat) : Nat := K * (BP M P + BP M P + 2) + 2

/-- **an explicit code bound for a candidate list.** -/
theorem list_code (K M P : Nat) (u : List (List Bool × Ty.D T)) (hK : u.length <= K)
    (hp : forall p, List.Mem p u -> p.1.length <= M /\ (cV (vc T p.2)).length <= P) :
    (cV (vc (.list (.prod (.list .bool) T)) u)).length <= candW K M P :=
  Nat.le_trans (vcL_le (vc (.prod (.list .bool) T)) (BP M P) u
      (allLe_mem (BP M P) u (fun p hpu => pair_code M P p.1 p.2 (hp p hpu).1 (hp p hpu).2)))
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hK) 2)

/-- **the round hypotheses CQ and LenOk for such a list.** -/
theorem cq_cands (K M P : Nat) (u : List (List Bool × Ty.D T)) (hK : u.length <= K)
    (hp : forall p, List.Mem p u -> p.1.length <= M /\ (cV (vc T p.2)).length <= P) :
    CQ (candW K M P) u /\ LenOk M u :=
  ⟨cq_of_code _ u (list_code K M P u hK hp), lenOk_of M u (fun p hpu => (hp p hpu).1)⟩

end Found.Pnp3051

#print axioms Found.Pnp3051.bits_code
#print axioms Found.Pnp3051.pair_code
#print axioms Found.Pnp3051.allLe_mem
#print axioms Found.Pnp3051.list_code
#print axioms Found.Pnp3051.cq_cands
