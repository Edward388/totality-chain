/-
  T330 piece 2288. found/Pnp2288 -- the bitwise verifier on the honest proof string.

  The honest proof string piF is the oracle table followed by the three prover sections and the padding. Its
  length is the table length plus the three section totals plus the padding (len_prv, len_piF). With the offsets
  laid out after the table (o1 = table length, o2 = S1 + o1, o3 = S2 + o2) every position the bitwise verifier
  reads lies inside piF, so the bitwise verifier on piF accepts whenever the block-read test on piF accepts
  (qb_piF). With Pnp2277.pi_yes this is the yes side of the bitwise verifier.
    * len_prv, add4, len_piF, qb_piF.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2287

namespace Found.Pnp2288

set_option autoImplicit false

open DetChain
open Found.Pnp2252 (Complete)
open Found.Pnp2259 (decV nbits)
open Found.Pnp2260 (decP sR)
open Found.Pnp2265 (flatA)
open Found.Pnp2274 (Lsec prv len_secT)
open Found.Pnp2276 (len_tab len_secsF piF Ablk)
open Found.Pnp2282 (Qb)
open Found.Pnp2286 (qb_yes_len)

variable {R : Type} (K : CRing R)

theorem len_prv (deq : R -> Bool) (hdeq : forall a, deq a = true <-> a = K.zero) (d : R) (els : List R)
    (hc : Complete els) (f : Nat) (hl : els.length = 2 ^ f) (m B : Nat) (Pv : List R -> List R -> List R) :
    (prv K deq d els f m B Pv).length = sR (fun i => Lsec f m B (0 + i)) m :=
  len_secsF _ _ (len_secT K deq hdeq d els hc f hl m B Pv) m 0

theorem add4 (a b c e p : Nat) : a + (b + (c + (e + p))) = (c + (b + a)) + e + p := by
  rw [Nat.add_comm b a, Nat.add_comm c (a + b), <- Nat.add_assoc a b (c + (e + p)), <- Nat.add_assoc (a + b) c (e + p),
    <- Nat.add_assoc (a + b + c) e p]

theorem len_piF (deq : R -> Bool) (hdeq : forall a, deq a = true <-> a = K.zero) (d : R) (els : List R)
    (hc : Complete els) (f : Nat) (hl : els.length = 2 ^ f) (n : Nat) (O : List R -> R)
    (m1 B1 m2 B2 m3 B3 : Nat) (P1 P2 P3 : List R -> List R -> List R) (pad : List Bool) :
    (piF K deq d els f n O m1 B1 m2 B2 m3 B3 P1 P2 P3 pad).length =
      (sR (fun i => Lsec f m2 B2 (0 + i)) m2 + (sR (fun i => Lsec f m1 B1 (0 + i)) m1 + 2 ^ nbits f n * f)) +
        sR (fun i => Lsec f m3 B3 (0 + i)) m3 + pad.length := by
  show (Found.Pnp2270.tab K deq d els f n O ++ (prv K deq d els f m1 B1 P1 ++ (prv K deq d els f m2 B2 P2 ++
    (prv K deq d els f m3 B3 P3 ++ pad)))).length = _
  rw [Found.Pnp2269.len_app', Found.Pnp2269.len_app', Found.Pnp2269.len_app', Found.Pnp2269.len_app',
    len_tab K deq hdeq d els hc f hl n O, len_prv K deq hdeq d els hc f hl m1 B1 P1, len_prv K deq hdeq d els hc f hl m2 B2 P2,
    len_prv K deq hdeq d els hc f hl m3 B3 P3]
  exact add4 _ _ _ _ _

/-- On the honest proof string the bitwise verifier accepts whenever the block-read test accepts. -/
theorem qb_piF (deq : R -> Bool) (hdeq : forall a, deq a = true <-> a = K.zero) (inv : R -> R) (d : R) (els : List R)
    (hc : Complete els) (f : Nat) (hl : els.length = 2 ^ f) (ts : List R) (n : Nat) (O : List R -> R)
    (dv1 m1 dv2 m2 dv3 m3 : Nat) (cs1 cs2 cs3 : List ((List R -> R) × List (List R -> R)))
    (P1 P2 P3 : List R -> List R -> List R) (pad r : List Bool)
    (hA : flatA n m1 m2 m3
      (Ablk K deq inv d els f ts (2 ^ nbits f n * f) dv1 m1 cs1 (piF K deq d els f n O m1 (dv1 + 1) m2 (dv2 + 1) m3 (dv3 + 1) P1 P2 P3 pad))
      (Ablk K deq inv d els f ts (sR (fun i => Lsec f m1 (dv1 + 1) (0 + i)) m1 + 2 ^ nbits f n * f) dv2 m2 cs2
        (piF K deq d els f n O m1 (dv1 + 1) m2 (dv2 + 1) m3 (dv3 + 1) P1 P2 P3 pad))
      (Ablk K deq inv d els f ts (sR (fun i => Lsec f m2 (dv2 + 1) (0 + i)) m2 + (sR (fun i => Lsec f m1 (dv1 + 1) (0 + i)) m1 + 2 ^ nbits f n * f))
        dv3 m3 cs3 (piF K deq d els f n O m1 (dv1 + 1) m2 (dv2 + 1) m3 (dv3 + 1) P1 P2 P3 pad))
      (decV (decP d els) f (((n + m3) + m3) + (((n + m2) + m2) + ((n + m1) + m1))) r) = true) :
    Qb K deq inv d els f ts n (2 ^ nbits f n * f) dv1 m1 (sR (fun i => Lsec f m1 (dv1 + 1) (0 + i)) m1 + 2 ^ nbits f n * f) dv2 m2
      (sR (fun i => Lsec f m2 (dv2 + 1) (0 + i)) m2 + (sR (fun i => Lsec f m1 (dv1 + 1) (0 + i)) m1 + 2 ^ nbits f n * f)) dv3 m3
      cs1 cs2 cs3 r (piF K deq d els f n O m1 (dv1 + 1) m2 (dv2 + 1) m3 (dv3 + 1) P1 P2 P3 pad) = true :=
  qb_yes_len K deq hdeq inv d els hc f hl ts n _ dv1 m1 _ dv2 m2 _ dv3 m3 cs1 cs2 cs3 r _ (Nat.le_refl _)
    (Nat.le_of_eq (Nat.add_comm _ _)) (Nat.le_of_eq (Nat.add_comm _ _))
    (by rw [len_piF K deq hdeq d els hc f hl n O]; exact Nat.le_add_right _ _) hA

end Found.Pnp2288

#print axioms Found.Pnp2288.len_prv
#print axioms Found.Pnp2288.add4
#print axioms Found.Pnp2288.len_piF
#print axioms Found.Pnp2288.qb_piF
