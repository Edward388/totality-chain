/-
  lib/TowMonK.lean — T46 shared library: coefficients of the value of a monomial list (lib/PolWEval monK) at the
  variables of the tower Z[X_0, …, X_(m−1)] (third part of path (a) of the open step L-WITTPOLY; lib/TowMon).
    geqL e s k       s_i ≤ e (k + i) for every i (a Bool)
    subL e s k       e with e (k + i) lowered by s_i
    geqL_ext         geqL only looks at indices ≥ k
    coefT_monK       coefT (monK X s k · Q) e = coefT Q (subL e s k) if geqL e s k, else 0   (k + |s| ≤ m)
    coefT_monK1      the same with Q = 1
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TowMon
import lib.PolWGhost

namespace LibTowMonK
open DetChain LibRing LibZp LibFrobTower LibTowCoef LibTowMon LibPolWEval LibPolWGhost

variable {k : Nat} (hp : Prime1 (k + 1))

/-- s_i ≤ e (k + i) for every i. -/
def geqL (e : Nat → Nat) : List Nat → Nat → Bool
  | [], _ => true
  | a :: s, k => Nat.ble a (e k) && geqL e s (k + 1)

/-- e with e (k + i) lowered by s_i. -/
def subL (e : Nat → Nat) : List Nat → Nat → (Nat → Nat)
  | [], _ => e
  | a :: s, k => subL (setE e k (e k - a)) s (k + 1)

theorem geqL_ext : ∀ (s : List Nat) (k : Nat) (e e' : Nat → Nat), (∀ j, k ≤ j → e j = e' j) → geqL e s k = geqL e' s k
  | [], _, _, _, _ => rfl
  | a :: s, k, e, e', h => by
    show (Nat.ble a (e k) && geqL e s (k + 1)) = (Nat.ble a (e' k) && geqL e' s (k + 1))
    rw [h k (Nat.le_refl k), geqL_ext s (k + 1) e e' (fun j hj => h j (Nat.le_of_succ_le hj))]

theorem beq_gt (j k : Nat) (h : k + 1 ≤ j) : Nat.beq j k = false := beq_lt k j h

/-- **The coefficients of a monomial times Q.** -/
theorem coefT_monK (m : Nat) : ∀ (s : List Nat) (k : Nat), k + s.length ≤ m → ∀ (Q : (tw hp m).T) (e : Nat → Nat),
    coefT hp m ((tw hp m).K.mul (monK (tw hp m).K (fun j => vr hp m j) s k) Q) e =
      cond (geqL e s k) (coefT hp m Q (subL e s k)) 0
  | [], _, _, Q, e => by
    rw [show (tw hp m).K.mul (monK (tw hp m).K (fun j => vr hp m j) [] _) Q = Q by
      show (tw hp m).K.mul (tw hp m).K.one Q = Q; generalize Q = u; lib_ring]
    rfl
  | a :: s, k, hl, Q, e => by
    have e1 : k + (a :: s).length = k + 1 + s.length := by show k + (s.length + 1) = _; lib_nat
    have hl' : k + 1 + s.length ≤ m := e1 ▸ hl
    have hk : k < m := Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right k s.length))
      (Nat.le_trans (Nat.le_of_eq (by lib_nat)) hl')
    rw [show (tw hp m).K.mul (monK (tw hp m).K (fun j => vr hp m j) (a :: s) k) Q =
        (tw hp m).K.mul (pw (tw hp m).K (vr hp m k) a) ((tw hp m).K.mul (monK (tw hp m).K (fun j => vr hp m j) s (k + 1)) Q) by
      show (tw hp m).K.mul ((tw hp m).K.mul (powK (tw hp m).K (vr hp m k) a) _) Q = _
      rw [powK_pw]
      generalize pw (tw hp m).K (vr hp m k) a = P; generalize monK (tw hp m).K (fun j => vr hp m j) s (k + 1) = M
      generalize Q = u; lib_ring]
    rw [coefT_pow hp m k hk a]
    show _ = cond (Nat.ble a (e k) && geqL e s (k + 1)) (coefT hp m Q (subL (setE e k (e k - a)) s (k + 1))) 0
    cases Nat.ble a (e k) with
    | false => rfl
    | true =>
      show coefT hp m _ (setE e k (e k - a)) = cond (geqL e s (k + 1)) _ 0
      rw [coefT_monK m s (k + 1) hl' Q,
        geqL_ext s (k + 1) (setE e k (e k - a)) e (fun j hj => setE_ne e k _ j (beq_gt j k hj))]

/-- **The coefficients of a monomial.** -/
theorem coefT_monK1 (m : Nat) (s : List Nat) (hl : s.length ≤ m) (e : Nat → Nat) :
    coefT hp m (monK (tw hp m).K (fun j => vr hp m j) s 0) e = cond (geqL e s 0) (cond (zb m (subL e s 0)) 1 0) 0 := by
  rw [← coefT_one hp m]
  rw [show monK (tw hp m).K (fun j => vr hp m j) s 0 = (tw hp m).K.mul (monK (tw hp m).K (fun j => vr hp m j) s 0) (tw hp m).K.one by
    generalize monK (tw hp m).K (fun j => vr hp m j) s 0 = u; lib_ring]
  exact coefT_monK hp m s 0 (by rw [Nat.zero_add]; exact hl) _ e

end LibTowMonK

#print axioms LibTowMonK.geqL
#print axioms LibTowMonK.subL
#print axioms LibTowMonK.geqL_ext
#print axioms LibTowMonK.beq_gt
#print axioms LibTowMonK.coefT_monK
#print axioms LibTowMonK.coefT_monK1
