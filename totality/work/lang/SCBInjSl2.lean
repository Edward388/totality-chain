/-
  lang/SCBInjSl2 — SC_MAP step S11-B6a (attack on hard Lefschetz, S4g): injectivity of L^k from the sl2 data alone.
  Over a ring with inverses of the positive integers, let L raise and Λ lower the weight by 2, with
  [L, Λ] = (e − N) on weight e and Λ = 0 in weights 0 and 1. Then for v of weight m with m + k = N:
      Λ L^(j+1) v = L^(j+1) Λ v − c_j L^j v,  c_j = (j + 1)(m + j − N)          (comm, ccs, ccs_val)
  so for k = j + 1, Λ L^k v = L^k Λ v + k L^(k−1) v (eqA). If L^k v = 0 then L^(k+2) Λ v = 0 (lift_zero), so
  Λ v = 0 by induction on the weight, hence L^(k−1) v = 0, and Λ^(k−1) L^(k−1) v = (c_0 ⋯ c_(k−2)) v with an
  invertible scalar (SCBStringR.lam_powR, SCBMuInv.prod_inv) gives v = 0                    (finish, inj_sl2).
  So the injectivity half of hard Lefschetz is a consequence of the sl2 relations, and B(X) needs only the
  surjectivity half (lefB_lef3).
    solve, ccs, ccs_val, lin_sub, comm, eqA, lift_zero, finish, inj_sl2, lefB_lef3
  Lean 4 core plus lang/SCBCasAlg; proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.SCBCasAlg

namespace SCBInjSl2

open DetChain LibRing LibSum SCBDef SCBInv SCBLag SCBStringR SCBMuInv
open SCBEig (ofN ofN_add Inv1 InvNat)

section
variable {R : Type} (K : CRing R)

theorem solve (x y z : R) (h : K.add y (K.neg x) = z) : x = K.add y (K.neg z) := by
  rw [← h]
  lib_ring

/-- c_j = Σ_(t ≤ j) (m + 2t − N). -/
def ccs (m N : Nat) : Nat → R
  | 0 => K.add (ofN K (wr m 0)) (K.neg (ofN K N))
  | j + 1 => K.add (ccs m N j) (K.add (ofN K (wr m (j + 1))) (K.neg (ofN K N)))

theorem ccs_val (m N : Nat) : ∀ j, ccs K m N j = K.mul (ofN K (j + 1)) (K.add (K.add (ofN K m) (ofN K j)) (K.neg (ofN K N)))
  | 0 => by
    show K.add (ofN K m) (K.neg (ofN K N)) = K.mul (K.add K.zero K.one) (K.add (K.add (ofN K m) K.zero) (K.neg (ofN K N)))
    lib_ring
  | j + 1 => by
    show K.add (ccs K m N j) (K.add (ofN K (wr m (j + 1))) (K.neg (ofN K N)))
      = K.mul (K.add (ofN K (j + 1)) K.one) (K.add (K.add (ofN K m) (ofN K (j + 1))) (K.neg (ofN K N)))
    rw [ccs_val m N j, ofW K m (j + 1)]
    have e : ofN K (j + 1) = K.add (ofN K j) K.one := rfl
    rw [e]
    lib_ring

theorem lin_sub (L : (Nat → R) → Nat → R) (hL : Lin1 K L) (A B : Nat → R) (c : R) (i : Nat) :
    L (fun x => K.add (A x) (K.neg (K.mul c (B x)))) i = K.add (L A i) (K.neg (K.mul c (L B i))) := by
  have e1 : L (fun x => K.add (A x) (K.neg (K.mul c (B x)))) i = L (fun x => K.add (A x) (K.mul (K.neg c) (B x))) i :=
    hL.2.2 _ _ (fun x => by lib_ring) i
  exact e1.trans ((hL.1 A (fun x => K.mul (K.neg c) (B x)) i).trans
    ((congrArg (K.add (L A i)) (hL.2.1 (K.neg c) B i)).trans (by lib_ring)))

/-- **Λ L^(j+1) v = L^(j+1) Λ v − c_j L^j v.** -/
theorem comm (wt : Nat → Nat) (N : Nat) (L Λ : (Nat → R) → Nat → R) (hL : Lin1 K L)
    (hLw : ∀ e (v : Nat → R), HomR K wt e v → HomR K wt (e + 2) (L v))
    (hc : ∀ e (v : Nat → R), HomR K wt e v → ∀ i,
      K.add (L (Λ v) i) (K.neg (Λ (L v) i)) = K.mul (K.add (ofN K e) (K.neg (ofN K N))) (v i))
    (m : Nat) (v : Nat → R) (hv : HomR K wt m v) :
    ∀ j i, Λ (itR L (j + 1) v) i = K.add (itR L (j + 1) (Λ v) i) (K.neg (K.mul (ccs K m N j) (itR L j v i)))
  | 0, i => solve K _ _ _ (hc m v hv i)
  | j + 1, i => by
    have w := itR_hom K wt L hLw m v hv (j + 1)
    have h1 := solve K _ _ _ (hc (wr m (j + 1)) (itR L (j + 1) v) w i)
    have h2 : L (Λ (itR L (j + 1) v)) i
        = K.add (itR L (j + 1 + 1) (Λ v) i) (K.neg (K.mul (ccs K m N j) (itR L (j + 1) v i))) :=
      (hL.2.2 _ _ (comm wt N L Λ hL hLw hc m v hv j) i).trans
        (lin_sub K L hL (itR L (j + 1) (Λ v)) (itR L j v) (ccs K m N j) i)
    refine h1.trans ?_
    rw [h2]
    show K.add (K.add (itR L (j + 1 + 1) (Λ v) i) (K.neg (K.mul (ccs K m N j) (itR L (j + 1) v i))))
        (K.neg (K.mul (K.add (ofN K (wr m (j + 1))) (K.neg (ofN K N))) (itR L (j + 1) v i)))
      = K.add (itR L (j + 1 + 1) (Λ v) i)
        (K.neg (K.mul (K.add (ccs K m N j) (K.add (ofN K (wr m (j + 1))) (K.neg (ofN K N)))) (itR L (j + 1) v i)))
    lib_ring

/-- **for m + (k + 1) = N: Λ L^(k+1) v = L^(k+1) Λ v + (k + 1) L^k v.** -/
theorem eqA (wt : Nat → Nat) (N : Nat) (L Λ : (Nat → R) → Nat → R) (hL : Lin1 K L)
    (hLw : ∀ e (v : Nat → R), HomR K wt e v → HomR K wt (e + 2) (L v))
    (hc : ∀ e (v : Nat → R), HomR K wt e v → ∀ i,
      K.add (L (Λ v) i) (K.neg (Λ (L v) i)) = K.mul (K.add (ofN K e) (K.neg (ofN K N))) (v i))
    (m k : Nat) (hN : m + (k + 1) = N) (v : Nat → R) (hv : HomR K wt m v) (i : Nat) :
    Λ (itR L (k + 1) v) i = K.add (itR L (k + 1) (Λ v) i) (K.mul (ofN K (k + 1)) (itR L k v i)) := by
  rw [comm K wt N L Λ hL hLw hc m v hv k i, ccs_val K m N k, ← hN, ofN_add K m (k + 1)]
  have e : ofN K (k + 1) = K.add (ofN K k) K.one := rfl
  rw [e]
  lib_ring

/-- **L^(k+1) v = 0 forces L^(k+3) Λ v = 0.** -/
theorem lift_zero (wt : Nat → Nat) (N : Nat) (L Λ : (Nat → R) → Nat → R) (hL : Lin1 K L) (hΛ : Lin1 K Λ)
    (hLw : ∀ e (v : Nat → R), HomR K wt e v → HomR K wt (e + 2) (L v))
    (hc : ∀ e (v : Nat → R), HomR K wt e v → ∀ i,
      K.add (L (Λ v) i) (K.neg (Λ (L v) i)) = K.mul (K.add (ofN K e) (K.neg (ofN K N))) (v i))
    (m k : Nat) (hN : m + (k + 1) = N) (v : Nat → R) (hv : HomR K wt m v)
    (hz : ∀ i, itR L (k + 1) v i = K.zero) : ∀ j, itR L (k + 1 + 1 + 1) (Λ v) j = K.zero := by
  have hA : ∀ j, itR L (k + 1) (Λ v) j = K.mul (K.neg (ofN K (k + 1))) (itR L k v j) := fun j => by
    have e := eqA K wt N L Λ hL hLw hc m k hN v hv j
    rw [zero_map K Λ hΛ _ hz j] at e
    have e2 : itR L (k + 1) (Λ v) j
        = K.add (K.add (itR L (k + 1) (Λ v) j) (K.mul (ofN K (k + 1)) (itR L k v j)))
            (K.mul (K.neg (ofN K (k + 1))) (itR L k v j)) := by lib_ring
    rw [e2, ← e]
    lib_ring
  have hB : ∀ j, itR L (k + 1 + 1) (Λ v) j = K.zero := fun j =>
    (hL.2.2 _ (fun x => K.mul (K.neg (ofN K (k + 1))) (itR L k v x)) hA j).trans
      ((hL.2.1 _ _ j).trans ((congrArg (K.mul (K.neg (ofN K (k + 1)))) (hz j)).trans (by lib_ring)))
  exact fun j => zero_map K L hL _ hB j

/-- **if Λ v = 0 and L^(k+1) v = 0 for m + (k + 1) = N, then v = 0.** -/
theorem finish (wt : Nat → Nat) (N : Nat) (L Λ : (Nat → R) → Nat → R) (hL : Lin1 K L) (hΛ : Lin1 K Λ)
    (hLw : ∀ e (v : Nat → R), HomR K wt e v → HomR K wt (e + 2) (L v))
    (hc : ∀ e (v : Nat → R), HomR K wt e v → ∀ i,
      K.add (L (Λ v) i) (K.neg (Λ (L v) i)) = K.mul (K.add (ofN K e) (K.neg (ofN K N))) (v i))
    (inv : Nat → R) (hinv : ∀ n, K.mul (inv n) (ofN K (n + 1)) = K.one)
    (m k : Nat) (hN : m + (k + 1) = N) (v : Nat → R) (hv : HomR K wt m v)
    (hz : ∀ i, itR L (k + 1) v i = K.zero) (hΛv : ∀ j, Λ v j = K.zero) : ∀ i, v i = K.zero := by
  have hk : ∀ j, itR L k v j = K.zero := fun j => by
    have e := eqA K wt N L Λ hL hLw hc m k hN v hv j
    rw [zero_map K Λ hΛ _ hz j, SCBHstr.itR_zero K L hL (k + 1) _ hΛv j] at e
    have e3 : K.mul (ofN K (k + 1)) (itR L k v j) = K.zero := by
      have e4 : K.mul (ofN K (k + 1)) (itR L k v j) = K.add K.zero (K.mul (ofN K (k + 1)) (itR L k v j)) := by lib_ring
      rw [e4, ← e]
    have e5 : itR L k v j = K.mul (inv k) (K.mul (ofN K (k + 1)) (itR L k v j)) := by
      have e6 : K.mul (inv k) (K.mul (ofN K (k + 1)) (itR L k v j))
          = K.mul (K.mul (inv k) (ofN K (k + 1))) (itR L k v j) := by lib_ring
      rw [e6, hinv k]
      lib_ring
    rw [e5, e3]
    lib_ring
  have hc' : ∀ e (v : Nat → R), HomR K wt e v → ∀ i,
      K.add (L (Λ v) i) (K.neg (Λ (L v) i)) = K.mul (K.add (ofN K e) (K.neg (ofN K (m + (k + 1))))) (v i) := by
    rw [hN]
    exact hc
  have hI : InvNat K := fun n => ⟨inv n, hinv n⟩
  intro i
  have hp := lam_powR K wt m (k + 1) L Λ hL hΛ hLw hc' v hv hΛv k i
  rw [SCBHstr.lamPow_zero K Λ hΛ k _ hk i] at hp
  obtain ⟨u, hu⟩ := prod_inv K hI (k + 1) k (Nat.le_succ k)
  have e7 : v i = K.mul (K.mul u (prodR K (k + 1) k)) (v i) := by
    rw [hu]
    lib_ring
  have e8 : K.mul (K.mul u (prodR K (k + 1) k)) (v i) = K.mul u (K.mul (prodR K (k + 1) k) (v i)) := by lib_ring
  rw [e7, e8, ← hp]
  lib_ring

/-- **injectivity of L^k from weight m to weight m + 2k (m + k = N), from the sl2 relations.** -/
theorem inj_sl2 (wt : Nat → Nat) (N : Nat) (L Λ : (Nat → R) → Nat → R) (hL : Lin1 K L) (hΛ : Lin1 K Λ)
    (hLw : ∀ e (v : Nat → R), HomR K wt e v → HomR K wt (e + 2) (L v))
    (hΛw : ∀ e (v : Nat → R), HomR K wt (e + 2) v → HomR K wt e (Λ v))
    (hc : ∀ e (v : Nat → R), HomR K wt e v → ∀ i,
      K.add (L (Λ v) i) (K.neg (Λ (L v) i)) = K.mul (K.add (ofN K e) (K.neg (ofN K N))) (v i))
    (hΛ0 : ∀ v : Nat → R, HomR K wt 0 v → ∀ i, Λ v i = K.zero)
    (hΛ1 : ∀ v : Nat → R, HomR K wt 1 v → ∀ i, Λ v i = K.zero)
    (inv : Nat → R) (hinv : ∀ n, K.mul (inv n) (ofN K (n + 1)) = K.one) :
    ∀ m k, m + k = N → ∀ v : Nat → R, HomR K wt m v → (∀ i, itR L k v i = K.zero) → ∀ i, v i = K.zero
  | 0, 0, _, _, _, hz => hz
  | 0, k + 1, hN, v, hv, hz => finish K wt N L Λ hL hΛ hLw hc inv hinv 0 k hN v hv hz (hΛ0 v hv)
  | 1, 0, _, _, _, hz => hz
  | 1, k + 1, hN, v, hv, hz => finish K wt N L Λ hL hΛ hLw hc inv hinv 1 k hN v hv hz (hΛ1 v hv)
  | m' + 2, 0, _, _, _, hz => hz
  | m' + 2, k + 1, hN, v, hv, hz =>
    finish K wt N L Λ hL hΛ hLw hc inv hinv (m' + 2) k hN v hv hz
      (inj_sl2 wt N L Λ hL hΛ hLw hΛw hc hΛ0 hΛ1 inv hinv m' (k + 1 + 1 + 1)
        ((show m' + (k + 1 + 1 + 1) = m' + 2 + (k + 1) by lib_nat).trans hN) (Λ v) (hΛw m' v hv)
        (lift_zero K wt N L Λ hL hΛ hLw hc (m' + 2) k hN v hv hz))

/-- **B(X) from the sl2 data, Λ algebraic and the surjectivity half of hard Lefschetz.** -/
theorem lefB_lef3 (C : CorrData R) (hC : AlgClosed (toSemi K) C) (hS : AlgScal (toSemi K) C)
    (hD : DiagAx (toSemi K) C) (hLA : LAx (toSemi K) C)
    (G : (Nat → R) → Nat → R) (hG : AlgOp (toSemi K) C G)
    (wt : Nat → Nat) (hbd : ∀ j, wt j ≤ C.d + C.d) (hL : Lin1 K C.L) (hΛ : Lin1 K G)
    (hLw : ∀ e (v : Nat → R), HomR K wt e v → HomR K wt (e + 2) (C.L v))
    (hΛw : ∀ e (v : Nat → R), HomR K wt (e + 2) v → HomR K wt e (G v))
    (hc : ∀ e (v : Nat → R), HomR K wt e v → ∀ i,
      K.add (C.L (G v) i) (K.neg (G (C.L v) i)) = K.mul (K.add (ofN K e) (K.neg (ofN K C.d))) (v i))
    (surj : ∀ m k, m + k = C.d → ∀ y : Nat → R, HomR K wt (m + k + k) y →
      Exists fun u : Nat → R => HomR K wt m u ∧ ∀ i, itR C.L k u i = y i)
    (hΛ0 : ∀ v : Nat → R, HomR K wt 0 v → ∀ i, G v i = K.zero)
    (hΛ1 : ∀ v : Nat → R, HomR K wt 1 v → ∀ i, G v i = K.zero)
    (hDeg : ∀ i v, C.Deg i v → HomR K wt i v)
    (inv : Nat → R) (hinv : ∀ n, K.mul (inv n) (ofN K (n + 1)) = K.one) :
    LefB (toSemi K) C :=
  SCBCasAlg.lefB_lef2 K C hC hS hD hLA G hG wt hbd hL hΛ hLw hΛw hc surj
    (inj_sl2 K wt C.d C.L G hL hΛ hLw hΛw hc hΛ0 hΛ1 inv hinv) hΛ0 hΛ1 hDeg inv hinv

end

end SCBInjSl2

#print axioms SCBInjSl2.solve
#print axioms SCBInjSl2.ccs
#print axioms SCBInjSl2.ccs_val
#print axioms SCBInjSl2.lin_sub
#print axioms SCBInjSl2.comm
#print axioms SCBInjSl2.eqA
#print axioms SCBInjSl2.lift_zero
#print axioms SCBInjSl2.finish
#print axioms SCBInjSl2.inj_sl2
#print axioms SCBInjSl2.lefB_lef3
