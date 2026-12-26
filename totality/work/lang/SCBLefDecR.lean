/-
  lang/SCBLefDecR — SC_MAP step S11-B5p: the Lefschetz decomposition of lang/SCBLefDec over an arbitrary commutative
  ring R, on vectors Nat → R (the CorrData model of lang/SCBDef used by lang/SCBSepGen.lefB_of_eig). Hard Lefschetz
  is the surjectivity hypothesis surj (no sorry): L^k maps weight m onto weight m + 2k when m + k = N. A homogeneous
  v of weight m + 2 with m + k + 2 = N splits as v = p + L u with p primitive, L^(k+1) p = 0 (prim_stepR), and
  iterating, every homogeneous v of weight m with m + k = N is the Horner sum
      v = p_0 + L (p_1 + L (p_2 + …))                                         (lsumR, GoodR, lef_decR, lef_dec_allR)
  with p_t homogeneous of weight m − 2t and L^(k+2t+1) p_t = 0.
    it_subR, it_LR, hom_subR, hom_trR, itR_homK, top_zeroR, prim_stepR, lsumR, GoodR, lef_decR, lef_dec_allR
  Lean 4 core plus lang/SCBStringR; proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.SCBStringR
import lang.SCBLefDec
import lib.RingTac
import lib.Semi

namespace SCBLefDecR

open DetChain LibRing SCBLag SCBStringR
open SCBLefDec (lt1 lt2)

section
variable {R : Type} (K : CRing R)

/-- **L^k (a − b) = L^k a − L^k b.** -/
theorem it_subR (L : (Nat → R) → Nat → R) (hL : Lin1 K L) (a b : Nat → R) :
    ∀ k i, itR L k (fun j => K.add (a j) (K.neg (b j))) i = K.add (itR L k a i) (K.neg (itR L k b i))
  | 0, _ => rfl
  | k + 1, i => by
    have e1 : ∀ j, itR L k (fun j => K.add (a j) (K.neg (b j))) j
        = K.add (itR L k a j) (K.mul (K.neg K.one) (itR L k b j)) := fun j => by
      rw [it_subR L hL a b k j]
      lib_ring
    show L (itR L k (fun j => K.add (a j) (K.neg (b j)))) i = K.add (L (itR L k a) i) (K.neg (L (itR L k b) i))
    calc L (itR L k (fun j => K.add (a j) (K.neg (b j)))) i
        = L (fun j => K.add (itR L k a j) (K.mul (K.neg K.one) (itR L k b j))) i := hL.2.2 _ _ e1 i
      _ = K.add (L (itR L k a) i) (L (fun j => K.mul (K.neg K.one) (itR L k b j)) i) := hL.1 _ _ i
      _ = K.add (L (itR L k a) i) (K.mul (K.neg K.one) (L (itR L k b) i)) := by
        rw [hL.2.1 (K.neg K.one) (itR L k b) i]
      _ = K.add (L (itR L k a) i) (K.neg (L (itR L k b) i)) := by lib_ring

/-- **L^k (L x) = L^(k+1) x.** -/
theorem it_LR (L : (Nat → R) → Nat → R) (hL : Lin1 K L) : ∀ k (x : Nat → R) i, itR L k (L x) i = itR L (k + 1) x i
  | 0, _, _ => rfl
  | k + 1, x, i => hL.2.2 _ _ (fun j => it_LR L hL k x j) i

theorem hom_subR (wt : Nat → Nat) (e : Nat) (a b : Nat → R) (ha : HomR K wt e a) (hb : HomR K wt e b) :
    HomR K wt e (fun j => K.add (a j) (K.neg (b j))) := fun i h => by
  show K.add (a i) (K.neg (b i)) = K.zero
  rw [ha i h, hb i h]
  lib_ring

theorem hom_trR (wt : Nat → Nat) (e e' : Nat) (v : Nat → R) (h : e = e') (hv : HomR K wt e v) : HomR K wt e' v :=
  h ▸ hv

theorem itR_homK (wt : Nat → Nat) (L : (Nat → R) → Nat → R)
    (hLw : ∀ e (v : Nat → R), HomR K wt e v → HomR K wt (e + 2) (L v)) :
    ∀ k e (v : Nat → R), HomR K wt e v → HomR K wt (e + k + k) (itR L k v)
  | 0, _, _, h => h
  | k + 1, e, v, h => hom_trR K wt _ _ _ (by lib_nat : e + k + k + 2 = e + (k + 1) + (k + 1))
      (hLw _ _ (itR_homK wt L hLw k e v h))

/-- a homogeneous vector of weight above 2N is zero. -/
theorem top_zeroR (wt : Nat → Nat) (N : Nat) (hbd : ∀ i, wt i ≤ N + N) (e : Nat) (v : Nat → R)
    (hv : HomR K wt e v) (he : N + N < e) : ∀ i, v i = K.zero :=
  fun i => hv i (fun h => Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (show e ≤ N + N from h ▸ hbd i) he))

/-- **one Lefschetz step over R: v = (v − L u) + L u with v − L u primitive.** -/
theorem prim_stepR (wt : Nat → Nat) (N : Nat) (L : (Nat → R) → Nat → R) (hL : Lin1 K L)
    (hLw : ∀ e (v : Nat → R), HomR K wt e v → HomR K wt (e + 2) (L v))
    (surj : ∀ m k, m + k = N → ∀ y : Nat → R, HomR K wt (m + k + k) y →
      Exists fun u : Nat → R => HomR K wt m u ∧ ∀ i, itR L k u i = y i)
    (m k : Nat) (hN : m + (k + 1 + 1) = N) (v : Nat → R) (hv : HomR K wt (m + 1 + 1) v) :
    Exists fun u : Nat → R => HomR K wt m u ∧
      ∀ i, itR L (k + 1) (fun j => K.add (v j) (K.neg (L u j))) i = K.zero := by
  obtain ⟨u, hu, hpu⟩ := surj m (k + 1 + 1) hN (itR L (k + 1) v)
    (hom_trR K wt _ _ _ (by lib_nat : m + 1 + 1 + (k + 1) + (k + 1) = m + (k + 1 + 1) + (k + 1 + 1))
      (itR_homK K wt L hLw (k + 1) (m + 1 + 1) v hv))
  refine ⟨u, hu, fun i => ?_⟩
  rw [it_subR K L hL v (L u) (k + 1) i, it_LR K L hL (k + 1) u i, hpu i]
  lib_ring

/-- p_0 + L (p_1 + L (p_2 + …)). -/
def lsumR (L : (Nat → R) → Nat → R) : List (Nat → R) → Nat → R
  | [] => fun _ => K.zero
  | p :: ps => fun i => K.add (p i) (L (lsumR L ps) i)

/-- p_t homogeneous of weight m − 2t and primitive (L^(k+2t+1) p_t = 0). -/
def GoodR (wt : Nat → Nat) (L : (Nat → R) → Nat → R) : Nat → Nat → List (Nat → R) → Prop
  | _, _, [] => True
  | m, k, p :: ps => HomR K wt m p ∧ (∀ i, itR L (k + 1) p i = K.zero) ∧
      ∀ m', m' + 2 = m → GoodR wt L m' (k + 2) ps

/-- **the Lefschetz decomposition below the middle, over R.** -/
theorem lef_decR (wt : Nat → Nat) (N : Nat) (hbd : ∀ i, wt i ≤ N + N) (L : (Nat → R) → Nat → R)
    (hL : Lin1 K L) (hLw : ∀ e (v : Nat → R), HomR K wt e v → HomR K wt (e + 2) (L v))
    (surj : ∀ m k, m + k = N → ∀ y : Nat → R, HomR K wt (m + k + k) y →
      Exists fun u : Nat → R => HomR K wt m u ∧ ∀ i, itR L k u i = y i) :
    ∀ n m k, m < n → m + k = N → ∀ v : Nat → R, HomR K wt m v →
      Exists fun ps : List (Nat → R) => GoodR K wt L m k ps ∧ ∀ i, v i = lsumR K L ps i
  | 0, _, _, hm, _, _, _ => absurd hm (Nat.not_lt_zero _)
  | n + 1, m, k, hm, hN, v, hv => by
    cases m with
    | zero =>
      refine ⟨[v], ⟨hv, top_zeroR K wt N hbd _ _ (itR_homK K wt L hLw (k + 1) 0 v hv) ?_,
        fun m' e => Nat.noConfusion e⟩, fun i => ?_⟩
      · rw [← hN]
        exact lt2 _ _ (by lib_nat)
      · show v i = K.add (v i) (L (lsumR K L []) i)
        rw [zero_map K L hL (lsumR K L []) (fun _ => rfl) i]
        lib_ring
    | succ m1 =>
      cases m1 with
      | zero =>
        refine ⟨[v], ⟨hv, top_zeroR K wt N hbd _ _ (itR_homK K wt L hLw (k + 1) (0 + 1) v hv) ?_,
          fun m' e => Nat.noConfusion (Nat.succ.inj e)⟩, fun i => ?_⟩
        · rw [← hN]
          exact lt1 _ _ (by lib_nat)
        · show v i = K.add (v i) (L (lsumR K L []) i)
          rw [zero_map K L hL (lsumR K L []) (fun _ => rfl) i]
          lib_ring
      | succ m2 =>
        obtain ⟨u, hu, hp⟩ := prim_stepR K wt N L hL hLw surj m2 k (by rw [← hN]; lib_nat) v hv
        obtain ⟨ps, hps, hpe⟩ := lef_decR wt N hbd L hL hLw surj n m2 (k + 1 + 1)
          (Nat.lt_trans (Nat.lt_succ_self m2) (Nat.lt_of_succ_lt_succ hm)) (by rw [← hN]; lib_nat) u hu
        refine ⟨(fun j => K.add (v j) (K.neg (L u j))) :: ps,
          ⟨hom_subR K wt _ v (L u) hv (hLw m2 u hu), hp, fun m' e => ?_⟩, fun i => ?_⟩
        · have hm' : m' = m2 := Nat.succ.inj (Nat.succ.inj e)
          rw [hm']
          exact hps
        · show v i = K.add (K.add (v i) (K.neg (L u i))) (L (lsumR K L ps) i)
          rw [hL.2.2 _ _ (fun j => (hpe j).symm) i]
          lib_ring

/-- **every homogeneous vector of weight m ≤ N is a Horner sum of primitive vectors, over R.** -/
theorem lef_dec_allR (wt : Nat → Nat) (N : Nat) (hbd : ∀ i, wt i ≤ N + N) (L : (Nat → R) → Nat → R)
    (hL : Lin1 K L) (hLw : ∀ e (v : Nat → R), HomR K wt e v → HomR K wt (e + 2) (L v))
    (surj : ∀ m k, m + k = N → ∀ y : Nat → R, HomR K wt (m + k + k) y →
      Exists fun u : Nat → R => HomR K wt m u ∧ ∀ i, itR L k u i = y i)
    (m k : Nat) (hN : m + k = N) (v : Nat → R) (hv : HomR K wt m v) :
    Exists fun ps : List (Nat → R) => GoodR K wt L m k ps ∧ ∀ i, v i = lsumR K L ps i :=
  lef_decR K wt N hbd L hL hLw surj (m + 1) m k (Nat.lt_succ_self m) hN v hv

end

end SCBLefDecR

#print axioms SCBLefDecR.it_subR
#print axioms SCBLefDecR.it_LR
#print axioms SCBLefDecR.hom_subR
#print axioms SCBLefDecR.hom_trR
#print axioms SCBLefDecR.itR_homK
#print axioms SCBLefDecR.top_zeroR
#print axioms SCBLefDecR.prim_stepR
#print axioms SCBLefDecR.lsumR
#print axioms SCBLefDecR.GoodR
#print axioms SCBLefDecR.lef_decR
#print axioms SCBLefDecR.lef_dec_allR
