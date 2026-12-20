/-
  ym/VGgSplit — T45, G78m 6f-A′-2c: the box moments gg of VBoxRec through the full theta sums of one window.
  f = hq(m), f(c) = (c² − m²)·Q^(c²);  A_N = Σ_{|c| ≤ N} Q^(c²) (th3), t_N = Σ (−1)^c Q^(c²) (th4), V_N, T'_N the same with c²:
    tU_evod    U_(2p+1)(G) = ev_p(G) + od_p(G)      (with ThetaHeat.tS_evod: T_(2p+1)(G) = ev_p(G) − od_p(G))
    tU_ev, sum_od   the even and odd class sums of VBoxRec are ev_p, od_p
    tU_lin, tS_lin, tU_ext, tS_ext  U and T are linear and pointwise extensional
    gg_even2   **gg(i+q, 2i)     = (V − (2i)²·A) + (T' − (2i)²·t)**   at the window N = 2q + 1
    gg_odd2    **gg(i+1+q, 2i+1) = (V − (2i+1)²·A) − (T' − (2i+1)²·t)** at the window N = 2q + 1
  Lean 4 core only, no axioms.
-/
import ym.VBoxRec
import ym.VThEv

namespace VGgSplit

open YMChain LinkIntegral SU2Char VBoxRec ThetaHeat ThetaBound3

variable {R : Type} (K : DetChain.CRing R)

theorem tU_evod (G : Nat → R) : ∀ m, AltDiff.tU K G (2 * m + 1) = K.add (evS K G m) (odS K G m)
  | 0 => rfl
  | m + 1 => by
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by lib_nat]
    show K.add (K.add (AltDiff.tU K G (2 * m + 1)) (K.mul (AltDiff.two K) (G (2 * m + 1 + 1)))) (K.mul (AltDiff.two K) (G (2 * m + 1 + 1 + 1)))
      = K.add (K.add (evS K G m) (K.mul (AltDiff.two K) (G (2 * m + 1 + 1)))) (K.add (odS K G m) (K.mul (AltDiff.two K) (G (2 * m + 1 + 1 + 1))))
    rw [tU_evod G m]
    generalize evS K G m = a
    generalize odS K G m = b
    generalize K.mul (AltDiff.two K) (G (2 * m + 1 + 1)) = c
    generalize K.mul (AltDiff.two K) (G (2 * m + 1 + 1 + 1)) = d
    lib_ring

theorem tU_ev (G : Nat → R) : ∀ p, AltDiff.tU K (fun k => G (2 * k)) p = evS K G p
  | 0 => rfl
  | p + 1 => by
    show K.add (AltDiff.tU K (fun k => G (2 * k)) p) (K.mul (AltDiff.two K) (G (2 * (p + 1))))
      = K.add (evS K G p) (K.mul (AltDiff.two K) (G (2 * p + 1 + 1)))
    rw [tU_ev G p, show 2 * (p + 1) = 2 * p + 1 + 1 by lib_nat]

theorem sum_od (G : Nat → R) : ∀ p, K.mul (AltDiff.two K) (QBinom.sumN K (fun k => G (2 * k + 1)) (p + 1)) = odS K G p
  | 0 => by
    show K.mul (AltDiff.two K) (K.add K.zero (G 1)) = K.mul (AltDiff.two K) (G 1)
    generalize AltDiff.two K = t
    generalize G 1 = g
    lib_ring
  | p + 1 => by
    show K.mul (AltDiff.two K) (K.add (QBinom.sumN K (fun k => G (2 * k + 1)) (p + 1)) (G (2 * (p + 1) + 1)))
      = K.add (odS K G p) (K.mul (AltDiff.two K) (G (2 * p + 1 + 1 + 1)))
    rw [← sum_od G p, show 2 * (p + 1) + 1 = 2 * p + 1 + 1 + 1 by lib_nat]
    generalize AltDiff.two K = t
    generalize QBinom.sumN K (fun k => G (2 * k + 1)) (p + 1) = s
    generalize G (2 * p + 1 + 1 + 1) = g
    lib_ring

theorem tU_lin (a b : Nat → R) (k : R) : ∀ N, AltDiff.tU K (fun c => K.add (a c) (K.neg (K.mul k (b c)))) N
    = K.add (AltDiff.tU K a N) (K.neg (K.mul k (AltDiff.tU K b N)))
  | 0 => rfl
  | N + 1 => by
    show K.add (AltDiff.tU K (fun c => K.add (a c) (K.neg (K.mul k (b c)))) N) (K.mul (AltDiff.two K) (K.add (a (N + 1)) (K.neg (K.mul k (b (N + 1))))))
      = K.add (K.add (AltDiff.tU K a N) (K.mul (AltDiff.two K) (a (N + 1)))) (K.neg (K.mul k (K.add (AltDiff.tU K b N) (K.mul (AltDiff.two K) (b (N + 1))))))
    rw [tU_lin a b k N]
    generalize AltDiff.tU K a N = x
    generalize AltDiff.tU K b N = y
    generalize AltDiff.two K = t
    generalize a (N + 1) = u
    generalize b (N + 1) = v
    lib_ring

theorem tS_lin (a b : Nat → R) (k : R) : ∀ N, AltDiff.tS K (fun c => K.add (a c) (K.neg (K.mul k (b c)))) N
    = K.add (AltDiff.tS K a N) (K.neg (K.mul k (AltDiff.tS K b N)))
  | 0 => rfl
  | N + 1 => by
    show K.add (AltDiff.tS K (fun c => K.add (a c) (K.neg (K.mul k (b c)))) N)
        (K.mul (AltDiff.two K) (K.mul (AltDiff.sg K (N + 1)) (K.add (a (N + 1)) (K.neg (K.mul k (b (N + 1)))))))
      = K.add (K.add (AltDiff.tS K a N) (K.mul (AltDiff.two K) (K.mul (AltDiff.sg K (N + 1)) (a (N + 1)))))
        (K.neg (K.mul k (K.add (AltDiff.tS K b N) (K.mul (AltDiff.two K) (K.mul (AltDiff.sg K (N + 1)) (b (N + 1)))))))
    rw [tS_lin a b k N]
    generalize AltDiff.tS K a N = x
    generalize AltDiff.tS K b N = y
    generalize AltDiff.two K = t
    generalize AltDiff.sg K (N + 1) = s
    generalize a (N + 1) = u
    generalize b (N + 1) = v
    lib_ring

theorem hq_eq (Q : R) (j s : Nat) : hq K Q j s = K.add (VThEv.g2 K Q s) (K.neg (K.mul (cN K (j * j)) (pwR K Q (s * s)))) := by
  unfold hq VThEv.g2
  generalize cN K (s * s) = a
  generalize cN K (j * j) = b
  generalize pwR K Q (s * s) = c
  lib_ring

theorem tU_ext (f h : Nat → R) (e : ∀ c, f c = h c) : ∀ N, AltDiff.tU K f N = AltDiff.tU K h N
  | 0 => e 0
  | N + 1 => by
    show K.add (AltDiff.tU K f N) (K.mul (AltDiff.two K) (f (N + 1))) = K.add (AltDiff.tU K h N) (K.mul (AltDiff.two K) (h (N + 1)))
    rw [tU_ext f h e N, e (N + 1)]

theorem tS_ext (f h : Nat → R) (e : ∀ c, f c = h c) : ∀ N, AltDiff.tS K f N = AltDiff.tS K h N
  | 0 => e 0
  | N + 1 => by
    show K.add (AltDiff.tS K f N) (K.mul (AltDiff.two K) (K.mul (AltDiff.sg K (N + 1)) (f (N + 1))))
      = K.add (AltDiff.tS K h N) (K.mul (AltDiff.two K) (K.mul (AltDiff.sg K (N + 1)) (h (N + 1))))
    rw [tS_ext f h e N, e (N + 1)]

theorem tU_hq (Q : R) (j N : Nat) : AltDiff.tU K (hq K Q j) N
    = K.add (AltDiff.tU K (VThEv.g2 K Q) N) (K.neg (K.mul (cN K (j * j)) (th3 K Q N))) := by
  rw [tU_ext K (hq K Q j) (fun s => K.add (VThEv.g2 K Q s) (K.neg (K.mul (cN K (j * j)) (pwR K Q (s * s))))) (hq_eq K Q j) N]
  exact tU_lin K _ _ _ N

theorem tS_hq (Q : R) (j N : Nat) : AltDiff.tS K (hq K Q j) N
    = K.add (AltDiff.tS K (VThEv.g2 K Q) N) (K.neg (K.mul (cN K (j * j)) (th4 K Q N))) := by
  rw [tS_ext K (hq K Q j) (fun s => K.add (VThEv.g2 K Q s) (K.neg (K.mul (cN K (j * j)) (pwR K Q (s * s))))) (hq_eq K Q j) N]
  exact tS_lin K _ _ _ N

theorem two_ev (G : Nat → R) (q : Nat) : K.mul (AltDiff.two K) (evS K G q)
    = K.add (AltDiff.tU K G (2 * q + 1)) (AltDiff.tS K G (2 * q + 1)) := by
  rw [tU_evod, tS_evod]
  unfold AltDiff.two
  generalize evS K G q = a
  generalize odS K G q = b
  lib_ring

theorem two_od (G : Nat → R) (q : Nat) : K.mul (AltDiff.two K) (odS K G q)
    = K.add (AltDiff.tU K G (2 * q + 1)) (K.neg (AltDiff.tS K G (2 * q + 1))) := by
  rw [tU_evod, tS_evod]
  unfold AltDiff.two
  generalize evS K G q = a
  generalize odS K G q = b
  lib_ring

theorem gg_even2 (Q : R) (i q : Nat) : gg K Q (i + q) (2 * i)
    = K.add (K.add (AltDiff.tU K (VThEv.g2 K Q) (2 * q + 1)) (K.neg (K.mul (cN K (2 * i * (2 * i))) (th3 K Q (2 * q + 1)))))
        (K.add (AltDiff.tS K (VThEv.g2 K Q) (2 * q + 1)) (K.neg (K.mul (cN K (2 * i * (2 * i))) (th4 K Q (2 * q + 1))))) := by
  rw [gg_even]
  unfold GE
  rw [LibNatSub.add_sub_l, tU_ev K (hq K Q (2 * i)), two_ev, tU_hq, tS_hq]

theorem gg_odd2 (Q : R) (i q : Nat) : gg K Q (i + 1 + q) (2 * i + 1)
    = K.add (K.add (AltDiff.tU K (VThEv.g2 K Q) (2 * q + 1)) (K.neg (K.mul (cN K ((2 * i + 1) * (2 * i + 1))) (th3 K Q (2 * q + 1)))))
        (K.neg (K.add (AltDiff.tS K (VThEv.g2 K Q) (2 * q + 1)) (K.neg (K.mul (cN K ((2 * i + 1) * (2 * i + 1))) (th4 K Q (2 * q + 1)))))) := by
  rw [gg_odd]
  unfold GO
  rw [show i + 1 + q = i + (q + 1) by lib_nat, LibNatSub.add_sub_l, sum_od K (hq K Q (2 * i + 1)) q, two_od, tU_hq, tS_hq]

#print axioms VGgSplit.tU_evod
#print axioms VGgSplit.tU_ev
#print axioms VGgSplit.sum_od
#print axioms VGgSplit.tU_lin
#print axioms VGgSplit.tS_lin
#print axioms VGgSplit.hq_eq
#print axioms VGgSplit.tU_ext
#print axioms VGgSplit.tS_ext
#print axioms VGgSplit.tU_hq
#print axioms VGgSplit.tS_hq
#print axioms VGgSplit.two_ev
#print axioms VGgSplit.two_od
#print axioms VGgSplit.gg_even2
#print axioms VGgSplit.gg_odd2

end VGgSplit
