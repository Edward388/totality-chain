/-
  lang/SCBSurjSl2 — SC_MAP step S11-B6b (attack on hard Lefschetz, S4g): surjectivity of L^k from the sl2 data.
  Same setting as lang/SCBInjSl2, with weights at most 2N. For z of weight m + 2k (m + k = N) with L z = 0,
      L Λ^(r+1) z = (r + 1)(k − r) Λ^r z,   L^s Λ^s z = (c_0 ⋯ c_(s−1)) z   (s ≤ k)        (mstr, mpow)
  the mirror of SCBStringR.lam_stringR / lam_powR. So such z is L^k of (c_0 ⋯ c_(k−1))^(−1) Λ^k z (close). For a
  general y of weight m + 2k, L y has weight (m − 2) + 2(k + 2); by induction on m (the top weights 2N + 1, 2N + 2 are
  empty, top_zero) L y = L^(k+2) u_0, so z = y − L^(k+1) u_0 has L z = 0 and y = L^k (L u_0 + u_z)      (surj_sl2).
  With lang/SCBInjSl2 both halves of hard Lefschetz follow from the sl2 relations, and B(X) follows from an algebraic
  Λ satisfying them (lefB_sl2).
    wr_eq, hom_add, hom_scal, hom_sub, top_zero, itR_add, itR_scal, lin_minus, lamw, mstr, mpow, close, surj_sl2,
    lefB_sl2
  Lean 4 core plus lang/SCBInjSl2; proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.SCBInjSl2

namespace SCBSurjSl2

open DetChain LibRing LibSum SCBDef SCBInv SCBLag SCBStringR SCBMuInv
open SCBEig (ofN ofN_add Inv1 InvNat)

theorem wr_eq (m : Nat) : ∀ k, wr m k = m + k + k
  | 0 => rfl
  | k + 1 => by
    show wr m k + 2 = m + (k + 1) + (k + 1)
    rw [wr_eq m k]
    lib_nat

theorem top_zero {R : Type} (K : CRing R) (wt : Nat → Nat) (M : Nat) (hbd : ∀ i, wt i ≤ M) (e : Nat) (he : M < e)
    (v : Nat → R) (hv : HomR K wt e v) : ∀ i, v i = K.zero := fun i =>
  hv i (fun h => Nat.lt_irrefl M (Nat.lt_of_lt_of_le he (by rw [← h]; exact hbd i)))

section
variable {R : Type} (K : CRing R)

theorem hom_add (wt : Nat → Nat) (e : Nat) (u v : Nat → R) (hu : HomR K wt e u) (hv : HomR K wt e v) :
    HomR K wt e (fun x => K.add (u x) (v x)) := fun i h => by
  show K.add (u i) (v i) = K.zero
  rw [hu i h, hv i h]
  lib_ring

theorem hom_scal (wt : Nat → Nat) (e : Nat) (c : R) (v : Nat → R) (hv : HomR K wt e v) :
    HomR K wt e (fun x => K.mul c (v x)) := fun i h => by
  show K.mul c (v i) = K.zero
  rw [hv i h]
  lib_ring

theorem hom_sub (wt : Nat → Nat) (e : Nat) (u v : Nat → R) (hu : HomR K wt e u) (hv : HomR K wt e v) :
    HomR K wt e (fun x => K.add (u x) (K.neg (v x))) := fun i h => by
  show K.add (u i) (K.neg (v i)) = K.zero
  rw [hu i h, hv i h]
  lib_ring

theorem itR_add (L : (Nat → R) → Nat → R) (hL : Lin1 K L) :
    ∀ s (a b : Nat → R) i, itR L s (fun x => K.add (a x) (b x)) i = K.add (itR L s a i) (itR L s b i)
  | 0, _, _, _ => rfl
  | s + 1, a, b, i =>
    (hL.2.2 _ (fun x => K.add (itR L s a x) (itR L s b x)) (fun x => itR_add L hL s a b x) i).trans (hL.1 _ _ i)

theorem itR_scal (L : (Nat → R) → Nat → R) (hL : Lin1 K L) (c : R) :
    ∀ s (v : Nat → R) i, itR L s (fun x => K.mul c (v x)) i = K.mul c (itR L s v i)
  | 0, _, _ => rfl
  | s + 1, v, i =>
    (hL.2.2 _ (fun x => K.mul c (itR L s v x)) (fun x => itR_scal L hL c s v x) i).trans (hL.2.1 _ _ i)

theorem lin_minus (L : (Nat → R) → Nat → R) (hL : Lin1 K L) (A B : Nat → R) (i : Nat) :
    L (fun x => K.add (A x) (K.neg (B x))) i = K.add (L A i) (K.neg (L B i)) := by
  have e1 : L (fun x => K.add (A x) (K.neg (B x))) i = L (fun x => K.add (A x) (K.neg (K.mul K.one (B x)))) i :=
    hL.2.2 _ _ (fun x => by lib_ring) i
  rw [e1, SCBInjSl2.lin_sub K L hL A B K.one i]
  lib_ring

/-- the weight of Λ^r z. -/
theorem lamw (wt : Nat → Nat) (Λ : (Nat → R) → Nat → R)
    (hΛw : ∀ e (v : Nat → R), HomR K wt (e + 2) v → HomR K wt e (Λ v)) (m : Nat) (z : Nat → R) :
    ∀ r t, HomR K wt (wr m (t + r)) z → HomR K wt (wr m t) (lamPow Λ r z)
  | 0, _, h => h
  | r + 1, t, h => hΛw (wr m t) _ (lamw wt Λ hΛw m z r (t + 1) (by
      have e : t + 1 + r = t + (r + 1) := by lib_nat
      rw [e]
      exact h))

/-- **L Λ^(r+1) z = (r + 1)(k − r) Λ^r z for z of weight m + 2k with L z = 0.** -/
theorem mstr (wt : Nat → Nat) (N : Nat) (L Λ : (Nat → R) → Nat → R) (hΛ : Lin1 K Λ)
    (hΛw : ∀ e (v : Nat → R), HomR K wt (e + 2) v → HomR K wt e (Λ v))
    (hc : ∀ e (v : Nat → R), HomR K wt e v → ∀ i,
      K.add (L (Λ v) i) (K.neg (Λ (L v) i)) = K.mul (K.add (ofN K e) (K.neg (ofN K N))) (v i))
    (m k : Nat) (hN : m + k = N) (z : Nat → R) (hz : HomR K wt (wr m k) z) (hLz : ∀ i, L z i = K.zero) :
    ∀ r t, t + (r + 1) = k → ∀ i,
      L (lamPow Λ (r + 1) z) i = K.mul (K.mul (K.add (ofN K r) K.one) (K.add (ofN K k) (K.neg (ofN K r)))) (lamPow Λ r z i)
  | 0, _, _, i => by
    have e1 := hc (wr m k) z hz i
    rw [zero_map K Λ hΛ (L z) hLz i, ← hN, ofW K m k, ofN_add K m k] at e1
    show L (Λ z) i = K.mul (K.mul (K.add K.zero K.one) (K.add (ofN K k) (K.neg K.zero))) (z i)
    have e2 : L (Λ z) i = K.add (L (Λ z) i) (K.neg K.zero) := by lib_ring
    rw [e2, e1]
    lib_ring
  | r + 1, t, ht, i => by
    have hk : (t + 1) + (r + 1) = k := by
      rw [← ht]
      lib_nat
    have hw : HomR K wt (wr m (t + 1)) (lamPow Λ (r + 1) z) :=
      lamw K wt Λ hΛw m z (r + 1) (t + 1) (by rw [hk]; exact hz)
    have e1 := hc (wr m (t + 1)) (lamPow Λ (r + 1) z) hw i
    have ih := mstr wt N L Λ hΛ hΛw hc m k hN z hz hLz r (t + 1) hk
    have e2 : Λ (L (lamPow Λ (r + 1) z)) i
        = K.mul (K.mul (K.add (ofN K r) K.one) (K.add (ofN K k) (K.neg (ofN K r)))) (lamPow Λ (r + 1) z i) :=
      (hΛ.2.2 _ _ ih i).trans (hΛ.2.1 _ _ i)
    rw [e2] at e1
    show L (Λ (lamPow Λ (r + 1) z)) i
      = K.mul (K.mul (K.add (ofN K (r + 1)) K.one) (K.add (ofN K k) (K.neg (ofN K (r + 1))))) (lamPow Λ (r + 1) z i)
    have e4 : L (Λ (lamPow Λ (r + 1) z)) i
        = K.add (K.add (L (Λ (lamPow Λ (r + 1) z)) i)
            (K.neg (K.mul (K.mul (K.add (ofN K r) K.one) (K.add (ofN K k) (K.neg (ofN K r)))) (lamPow Λ (r + 1) z i))))
          (K.mul (K.mul (K.add (ofN K r) K.one) (K.add (ofN K k) (K.neg (ofN K r)))) (lamPow Λ (r + 1) z i)) := by lib_ring
    rw [e4, e1, ← hN, ofW K m (t + 1), ofN_add K m k, ← ht, ofN_add K t (r + 1 + 1)]
    have f2 : ofN K (r + 1 + 1) = K.add (K.add (ofN K r) K.one) K.one := rfl
    have f3 : ofN K (r + 1) = K.add (ofN K r) K.one := rfl
    have f1 : ofN K (t + 1) = K.add (ofN K t) K.one := rfl
    rw [f2, f3, f1]
    lib_ring

/-- **L^s Λ^s z = (c_0 ⋯ c_(s−1)) z for s ≤ k.** -/
theorem mpow (wt : Nat → Nat) (N : Nat) (L Λ : (Nat → R) → Nat → R) (hL : Lin1 K L) (hΛ : Lin1 K Λ)
    (hΛw : ∀ e (v : Nat → R), HomR K wt (e + 2) v → HomR K wt e (Λ v))
    (hc : ∀ e (v : Nat → R), HomR K wt e v → ∀ i,
      K.add (L (Λ v) i) (K.neg (Λ (L v) i)) = K.mul (K.add (ofN K e) (K.neg (ofN K N))) (v i))
    (m k : Nat) (hN : m + k = N) (z : Nat → R) (hz : HomR K wt (wr m k) z) (hLz : ∀ i, L z i = K.zero) :
    ∀ s, s ≤ k → ∀ i, itR L s (lamPow Λ s z) i = K.mul (prodR K k s) (z i)
  | 0, _, i => by
    show z i = K.mul K.one (z i)
    lib_ring
  | s + 1, h, i => by
    obtain ⟨t, ht⟩ := le_split h
    have ht' : t + (s + 1) = k := by
      rw [ht]
      lib_nat
    have hm := mstr K wt N L Λ hΛ hΛw hc m k hN z hz hLz s t ht'
    have e0 : itR L (s + 1) (lamPow Λ (s + 1) z) i = itR L s (itR L 1 (lamPow Λ (s + 1) z)) i := by
      rw [SCBMuHi.it_add K L hL (lamPow Λ (s + 1) z) 1 s i]
      have e : 1 + s = s + 1 := by lib_nat
      rw [e]
    rw [e0, SCBHstr.itR_ext K L hL s (itR L 1 (lamPow Λ (s + 1) z))
        (fun x => K.mul (K.mul (K.add (ofN K s) K.one) (K.add (ofN K k) (K.neg (ofN K s)))) (lamPow Λ s z x)) hm i, itR_scal K L hL _ s (lamPow Λ s z) i,
      mpow wt N L Λ hL hΛ hΛw hc m k hN z hz hLz s (Nat.le_of_succ_le h) i]
    show K.mul (K.mul (K.add (ofN K s) K.one) (K.add (ofN K k) (K.neg (ofN K s)))) (K.mul (prodR K k s) (z i))
      = K.mul (K.mul (K.mul (K.add (ofN K s) K.one) (K.add (ofN K k) (K.neg (ofN K s)))) (prodR K k s)) (z i)
    lib_ring

/-- **z of weight m + 2k with L z = 0 is L^k of a vector of weight m.** -/
theorem close (wt : Nat → Nat) (N : Nat) (L Λ : (Nat → R) → Nat → R) (hL : Lin1 K L) (hΛ : Lin1 K Λ)
    (hΛw : ∀ e (v : Nat → R), HomR K wt (e + 2) v → HomR K wt e (Λ v))
    (hc : ∀ e (v : Nat → R), HomR K wt e v → ∀ i,
      K.add (L (Λ v) i) (K.neg (Λ (L v) i)) = K.mul (K.add (ofN K e) (K.neg (ofN K N))) (v i))
    (inv : Nat → R) (hinv : ∀ n, K.mul (inv n) (ofN K (n + 1)) = K.one)
    (m k : Nat) (hN : m + k = N) (z : Nat → R) (hz : HomR K wt (wr m k) z) (hLz : ∀ i, L z i = K.zero) :
    Exists fun u : Nat → R => HomR K wt m u ∧ ∀ i, itR L k u i = z i := by
  have hI : InvNat K := fun n => ⟨inv n, hinv n⟩
  obtain ⟨c, hc0⟩ := prod_inv K hI k k (Nat.le_refl k)
  have hz0 : HomR K wt (wr m (0 + k)) z := by
    have e : 0 + k = k := by lib_nat
    rw [e]
    exact hz
  refine ⟨fun x => K.mul c (lamPow Λ k z x), hom_scal K wt m c _ (lamw K wt Λ hΛw m z k 0 hz0), fun i => ?_⟩
  rw [itR_scal K L hL c k (lamPow Λ k z) i, mpow K wt N L Λ hL hΛ hΛw hc m k hN z hz hLz k (Nat.le_refl k) i]
  have e : K.mul c (K.mul (prodR K k k) (z i)) = K.mul (K.mul c (prodR K k k)) (z i) := by lib_ring
  rw [e, hc0]
  lib_ring

/-- **surjectivity of L^k from weight m onto weight m + 2k (m + k = N), from the sl2 relations.** -/
theorem surj_sl2 (wt : Nat → Nat) (N : Nat) (L Λ : (Nat → R) → Nat → R) (hL : Lin1 K L) (hΛ : Lin1 K Λ)
    (hLw : ∀ e (v : Nat → R), HomR K wt e v → HomR K wt (e + 2) (L v))
    (hΛw : ∀ e (v : Nat → R), HomR K wt (e + 2) v → HomR K wt e (Λ v))
    (hc : ∀ e (v : Nat → R), HomR K wt e v → ∀ i,
      K.add (L (Λ v) i) (K.neg (Λ (L v) i)) = K.mul (K.add (ofN K e) (K.neg (ofN K N))) (v i))
    (hbd : ∀ i, wt i ≤ N + N) (inv : Nat → R) (hinv : ∀ n, K.mul (inv n) (ofN K (n + 1)) = K.one) :
    ∀ m k, m + k = N → ∀ y : Nat → R, HomR K wt (m + k + k) y →
      Exists fun u : Nat → R => HomR K wt m u ∧ ∀ i, itR L k u i = y i
  | 0, k, hN, y, hy => by
    have he : N + N < 0 + k + k + 2 := by
      have e : 0 + k + k + 2 = N + N + 1 + 1 := by
        rw [← hN]
        lib_nat
      rw [e]
      exact Nat.lt_succ_of_lt (Nat.lt_succ_self _)
    have hLz := top_zero K wt (N + N) hbd (0 + k + k + 2) he (L y) (hLw _ y hy)
    have hz : HomR K wt (wr 0 k) y := by
      rw [wr_eq 0 k]
      exact hy
    exact close K wt N L Λ hL hΛ hΛw hc inv hinv 0 k hN y hz hLz
  | 1, k, hN, y, hy => by
    have he : N + N < 1 + k + k + 2 := by
      have e : 1 + k + k + 2 = N + N + 1 := by
        rw [← hN]
        lib_nat
      rw [e]
      exact Nat.lt_succ_self _
    have hLz := top_zero K wt (N + N) hbd (1 + k + k + 2) he (L y) (hLw _ y hy)
    have hz : HomR K wt (wr 1 k) y := by
      rw [wr_eq 1 k]
      exact hy
    exact close K wt N L Λ hL hΛ hΛw hc inv hinv 1 k hN y hz hLz
  | m' + 2, k, hN, y, hy => by
    have hN' : m' + (k + 2) = N := (show m' + (k + 2) = m' + 2 + k by lib_nat).trans hN
    have hLy : HomR K wt (m' + (k + 2) + (k + 2)) (L y) := by
      have e : m' + (k + 2) + (k + 2) = m' + 2 + k + k + 2 := by lib_nat
      rw [e]
      exact hLw _ y hy
    obtain ⟨u0, hu0, hLu0⟩ := surj_sl2 wt N L Λ hL hΛ hLw hΛw hc hbd inv hinv m' (k + 2) hN' (L y) hLy
    have hw1 : HomR K wt (m' + 2 + k + k) (itR L (k + 1) u0) := by
      have e : m' + 2 + k + k = wr m' (k + 1) := by
        rw [wr_eq m' (k + 1)]
        lib_nat
      rw [e]
      exact itR_hom K wt L hLw m' u0 hu0 (k + 1)
    have hz : HomR K wt (wr (m' + 2) k) (fun x => K.add (y x) (K.neg (itR L (k + 1) u0 x))) := by
      rw [wr_eq (m' + 2) k]
      exact hom_sub K wt _ y _ hy hw1
    have hLz : ∀ i, L (fun x => K.add (y x) (K.neg (itR L (k + 1) u0 x))) i = K.zero := fun i => by
      rw [lin_minus K L hL y (itR L (k + 1) u0) i]
      have e : L (itR L (k + 1) u0) i = L y i := hLu0 i
      rw [e]
      lib_ring
    obtain ⟨u1, hu1, hLu1⟩ := close K wt N L Λ hL hΛ hΛw hc inv hinv (m' + 2) k hN _ hz hLz
    refine ⟨fun x => K.add (L u0 x) (u1 x), hom_add K wt (m' + 2) _ _ (hLw m' u0 hu0) hu1, fun i => ?_⟩
    rw [itR_add K L hL k (L u0) u1 i, hLu1 i]
    have e1 : itR L k (L u0) i = itR L (k + 1) u0 i := by
      have e2 := SCBMuHi.it_add K L hL u0 1 k i
      have e3 : 1 + k = k + 1 := by lib_nat
      rw [e3] at e2
      exact e2
    rw [e1]
    lib_ring

end

/-- **B(X) from an algebraic Λ satisfying the sl2 relations** (both halves of hard Lefschetz are consequences). -/
theorem lefB_sl2 {R : Type} (K : CRing R) (C : CorrData R) (hC : AlgClosed (toSemi K) C) (hS : AlgScal (toSemi K) C)
    (hD : DiagAx (toSemi K) C) (hLA : LAx (toSemi K) C)
    (G : (Nat → R) → Nat → R) (hG : AlgOp (toSemi K) C G)
    (wt : Nat → Nat) (hbd : ∀ j, wt j ≤ C.d + C.d) (hL : Lin1 K C.L) (hΛ : Lin1 K G)
    (hLw : ∀ e (v : Nat → R), HomR K wt e v → HomR K wt (e + 2) (C.L v))
    (hΛw : ∀ e (v : Nat → R), HomR K wt (e + 2) v → HomR K wt e (G v))
    (hc : ∀ e (v : Nat → R), HomR K wt e v → ∀ i,
      K.add (C.L (G v) i) (K.neg (G (C.L v) i)) = K.mul (K.add (ofN K e) (K.neg (ofN K C.d))) (v i))
    (hΛ0 : ∀ v : Nat → R, HomR K wt 0 v → ∀ i, G v i = K.zero)
    (hΛ1 : ∀ v : Nat → R, HomR K wt 1 v → ∀ i, G v i = K.zero)
    (hDeg : ∀ i v, C.Deg i v → HomR K wt i v)
    (inv : Nat → R) (hinv : ∀ n, K.mul (inv n) (ofN K (n + 1)) = K.one) :
    LefB (toSemi K) C :=
  SCBInjSl2.lefB_lef3 K C hC hS hD hLA G hG wt hbd hL hΛ hLw hΛw hc
    (surj_sl2 K wt C.d C.L G hL hΛ hLw hΛw hc hbd inv hinv) hΛ0 hΛ1 hDeg inv hinv

end SCBSurjSl2

#print axioms SCBSurjSl2.wr_eq
#print axioms SCBSurjSl2.top_zero
#print axioms SCBSurjSl2.hom_add
#print axioms SCBSurjSl2.hom_scal
#print axioms SCBSurjSl2.hom_sub
#print axioms SCBSurjSl2.itR_add
#print axioms SCBSurjSl2.itR_scal
#print axioms SCBSurjSl2.lin_minus
#print axioms SCBSurjSl2.lamw
#print axioms SCBSurjSl2.mstr
#print axioms SCBSurjSl2.mpow
#print axioms SCBSurjSl2.close
#print axioms SCBSurjSl2.surj_sl2
#print axioms SCBSurjSl2.lefB_sl2
