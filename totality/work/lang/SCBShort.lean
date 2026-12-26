/-
  lang/SCBShort — SC_MAP step S11-B5u: the Lefschetz decomposition is short. The decomposition of
  lang/SCBLefDecR.lef_decR has one primitive vector per weight m, m − 2, …, down to 0 or 1; recording this as
  Short m ps (the tail is empty or continues at weight m − 2), the decomposition exists with Short (lef_dec_short,
  the same induction as lef_decR), and every index t < length ps of a short list has 2t ≤ m (short_le), which is
  the range hypothesis of lang/SCBStrEig and lang/SCBMuInv. So in hstr of lang/SCBSepGen.lefB_of_eig one takes
  T = length ps and every string L^t p_t, t < T, is an eigenvector with the inverse clause.
    Short, succ_add2', short_le, lef_dec_short
  Lean 4 core plus lang/SCBMuInv; proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.SCBMuInv
import lib.Semi

namespace SCBShort

open DetChain LibRing SCBLag SCBStringR SCBLefDecR
open SCBLefDec (lt1 lt2)

/-- the tail of a decomposition is empty or continues at weight m − 2. -/
def Short {α : Type} : Nat → List α → Prop
  | _, [] => True
  | m, _ :: ps => ps = [] ∨ Exists fun m' : Nat => m' + 2 = m ∧ Short m' ps

theorem succ_add2' (a : Nat) : ∀ b, (a + 1) + b = (a + b) + 1
  | 0 => rfl
  | b + 1 => congrArg Nat.succ (succ_add2' a b)

/-- **every index t of a short list has 2t ≤ m.** -/
theorem short_le {α : Type} : ∀ (ps : List α) m t, Short m ps → t < ps.length → t + t ≤ m
  | [], _, _, _, ht => absurd ht (Nat.not_lt_zero _)
  | _ :: _, _, 0, _, _ => Nat.zero_le _
  | _ :: rest, m, t + 1, hs, ht => by
    have ht' : t < rest.length := Nat.lt_of_succ_lt_succ ht
    cases hs with
    | inl h0 =>
      rw [h0] at ht'
      exact absurd ht' (Nat.not_lt_zero _)
    | inr h =>
      obtain ⟨m', hm, hs'⟩ := h
      have ih := short_le rest m' t hs' ht'
      rw [← hm]
      have e : (t + 1) + (t + 1) = (t + t) + 2 := congrArg Nat.succ (succ_add2' t t)
      rw [e]
      exact Nat.succ_le_succ (Nat.succ_le_succ ih)

section
variable {R : Type} (K : CRing R)

/-- **the Lefschetz decomposition over R exists with a short list.** -/
theorem lef_dec_short (wt : Nat → Nat) (N : Nat) (hbd : ∀ i, wt i ≤ N + N) (L : (Nat → R) → Nat → R)
    (hL : Lin1 K L) (hLw : ∀ e (v : Nat → R), HomR K wt e v → HomR K wt (e + 2) (L v))
    (surj : ∀ m k, m + k = N → ∀ y : Nat → R, HomR K wt (m + k + k) y →
      Exists fun u : Nat → R => HomR K wt m u ∧ ∀ i, itR L k u i = y i) :
    ∀ n m k, m < n → m + k = N → ∀ v : Nat → R, HomR K wt m v →
      Exists fun ps : List (Nat → R) => GoodR K wt L m k ps ∧ Short m ps ∧ ∀ i, v i = lsumR K L ps i
  | 0, _, _, hm, _, _, _ => absurd hm (Nat.not_lt_zero _)
  | n + 1, m, k, hm, hN, v, hv => by
    cases m with
    | zero =>
      refine ⟨[v], ⟨hv, top_zeroR K wt N hbd _ _ (itR_homK K wt L hLw (k + 1) 0 v hv) ?_,
        fun m' e => Nat.noConfusion e⟩, Or.inl rfl, fun i => ?_⟩
      · rw [← hN]
        exact lt2 _ _ (by lib_nat)
      · show v i = K.add (v i) (L (lsumR K L []) i)
        rw [zero_map K L hL (lsumR K L []) (fun _ => rfl) i]
        lib_ring
    | succ m1 =>
      cases m1 with
      | zero =>
        refine ⟨[v], ⟨hv, top_zeroR K wt N hbd _ _ (itR_homK K wt L hLw (k + 1) (0 + 1) v hv) ?_,
          fun m' e => Nat.noConfusion (Nat.succ.inj e)⟩, Or.inl rfl, fun i => ?_⟩
        · rw [← hN]
          exact lt1 _ _ (by lib_nat)
        · show v i = K.add (v i) (L (lsumR K L []) i)
          rw [zero_map K L hL (lsumR K L []) (fun _ => rfl) i]
          lib_ring
      | succ m2 =>
        obtain ⟨u, hu, hp⟩ := prim_stepR K wt N L hL hLw surj m2 k (by rw [← hN]; lib_nat) v hv
        obtain ⟨ps, hps, hsh, hpe⟩ := lef_dec_short wt N hbd L hL hLw surj n m2 (k + 1 + 1)
          (Nat.lt_trans (Nat.lt_succ_self m2) (Nat.lt_of_succ_lt_succ hm)) (by rw [← hN]; lib_nat) u hu
        refine ⟨(fun j => K.add (v j) (K.neg (L u j))) :: ps,
          ⟨hom_subR K wt _ v (L u) hv (hLw m2 u hu), hp, fun m' e => ?_⟩, Or.inr ⟨m2, rfl, hsh⟩, fun i => ?_⟩
        · have hm' : m' = m2 := Nat.succ.inj (Nat.succ.inj e)
          rw [hm']
          exact hps
        · show v i = K.add (K.add (v i) (K.neg (L u i))) (L (lsumR K L ps) i)
          rw [hL.2.2 _ _ (fun j => (hpe j).symm) i]
          lib_ring

end

end SCBShort

#print axioms SCBShort.Short
#print axioms SCBShort.succ_add2'
#print axioms SCBShort.short_le
#print axioms SCBShort.lef_dec_short
